"""Stage a test-only, two-profile A12 residency and proof-byte gate."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_next_cpu_followup import write_record
from check_oracle_seeded import FRAME_PROBE, LINE as ORACLE_LINE, ORACLE, stage_seed_fixture
from check_unseeded_batch import sha, stage as logged
from prepare_a12_residency import ARGUMENT, METAL, PROTOCOL, apply_a12
from prepare_batch_round import HERE, INTEGRATED_V1_BASE, edit
from prepare_seeded_gate import source_digest
from rehearse_revision2_speed import NATIVE_REL, composed, extract_reviewed_speed, git, inventory, record_hash, require
from run_seeded_gate import run

EXAMPLE = "d84_first_block_fixture"
SAMPLE = re.compile(rb"^D84-A12\|(\[[0-9, ]+\])$", re.M)
STATS = ("device_builds", "device_tables", "host_tables_alongside", "mapped_data_views", "data_copies",
         "resident_data_hits", "deferred_builds", "host_declines")
FEATURE = '#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]'
PREFLIGHT_PIN = "a13b23355f2cbdee5410fb302120ded67978ff64857ecc4f3f32e4e77cc4c689"
INPUTS = "A12_GATE_INPUTS.json"
RESULT = "A12_GATE_RESULT.json"
LEASE_TEST = "a12_compact_upload_registration_drops_with_the_lease"
CLASSIFY_CLI = Path("hashline/src/private_block/token_io/classify_cli.rs")
PERSIST_BLOCK = "        SegmentSink::accept(&mut disk, k, bytes)?;\n        event"
DISCARD_BLOCK = '''        // The sole input stage must not be persisted in this fixture binary.
        if k != 0 { return Err("D84 fixture must stop before writing a block".into()); }
        drop(bytes);
        event'''


def seed_profile(source, profile):
    if profile == "1":
        stage_seed_fixture(source)
        return
    # /2 adds a profile selector to this otherwise unchanged fixture site.
    # Derive the same non-persistence edit through the tagged template, then
    # transplant only that edit into the already pinned /2 file.
    path = source / CLASSIFY_CLI
    saved = path.read_bytes()
    tagged = git("show", f"{INTEGRATED_V1_BASE}:{NATIVE_REL / CLASSIFY_CLI}")
    require(tagged.count(PERSIST_BLOCK.encode()) == 1, "unique tagged non-persistence anchor")
    path.write_bytes(tagged)
    stage_seed_fixture(source)
    require(path.read_bytes() == tagged.replace(PERSIST_BLOCK.encode(), DISCARD_BLOCK.encode()),
            "shared fixture introduces only the expected non-persistence edit")
    path.write_bytes(saved)
    edit(path, [(PERSIST_BLOCK, DISCARD_BLOCK)])


def probe(source, profile):
    seed_profile(source, profile)
    # Scratch example only. W2's profile selection is explicit and the fixed
    # input and pre-receipt stop remain exactly those of the shared fixture.
    edits = [('    assert_eq!(std::env::var("HL_GPU").as_deref(), Ok("0"));',
              '    assert!(matches!(std::env::var("HL_GPU").as_deref(), Ok("0" | "1")));')]
    if profile == "2":
        edits.append(('"--dev-w16b6b-public-content-only".into()', '"--dev-w16b6b-v2-public-content-only".into()'))
    edit(source / f"hashline/examples/{EXAMPLE}.rs", edits)
    edit(source / ORACLE, [("        let tree = MerkleTree::build_keyed(leaves, tag.node_key());", FRAME_PROBE)])
    start = "    let acc = {\n        // [A12] the device slots' table kernels"
    stop = "    let slots = match side {\n        Side::Prove { out, .. } => out,"
    edit(source / PROTOCOL, [(start, f"    {FEATURE}\n    let d84_a12_before = crate::gpu::MetalTables::build_stats();\n" + start),
                             (stop, f'''    {FEATURE}
    {{
        let after = crate::gpu::MetalTables::build_stats();
        let delta: [u64; 8] = std::array::from_fn(|i| after[i] - d84_a12_before[i]);
        eprintln!("D84-A12|{{delta:?}}");
    }}
''' + stop)])


def prepare(work, commit, profile):
    os.umask(0o077)
    work.mkdir(mode=0o700)
    pin = HERE / "A12_RESIDENCY_PREFLIGHT.json"
    require(sha(pin) == PREFLIGHT_PIN, "reviewed A12 source and profile pins")
    expected = json.loads(pin.read_bytes())["profiles"][profile]
    control, candidate = (work / name for name in ("control-source", "candidate-source"))
    with TemporaryDirectory(prefix="a12-fixture-base-", dir=work) as scratch:
        base, speed_digest = extract_reviewed_speed(Path(scratch), commit)
        if profile == "2":
            composed(control, base, speed_digest)
        else:
            shutil.copytree(base, control)
    before = inventory(control)
    require(record_hash(before) == expected["preflight_base_inventory_sha256"], "profile's independently pinned A12-free base")
    shutil.copytree(control, candidate)
    apply_a12(candidate)
    after = inventory(candidate)
    delta = {p: after[p] for p in sorted(after) if after[p] != before.get(p)}
    require(set(before) == set(after) and set(delta) == {METAL, ARGUMENT, PROTOCOL} and delta == expected["changed_sources"]
            and record_hash(after) == expected["preflight_residency_inventory_sha256"], "exact independently reviewed A12 patch")
    for tree in (control, candidate):
        probe(tree, profile)
    one, two = inventory(control), inventory(candidate)
    require(set(one) == set(two) and {p for p in two if two[p] != one[p]} == set(delta), "fixture adds no control/candidate differences")
    result = {"profile_revision": profile, "speed_commit": commit, "clean_reference_sha256": record_hash(before),
              "clean_candidate_sha256": record_hash(after), "changed_sources": delta, "test_only": True,
              "control_seeded_sha256": source_digest(control), "candidate_seeded_sha256": source_digest(candidate)}
    write_record(work / INPUTS, result)
    return result


def extract_probe(raw):
    matches = SAMPLE.findall(raw)
    require(len(matches) == 1, "one first trained block's slot table measurement")
    values = json.loads(matches[0])
    require(len(values) == len(STATS) and all(type(v) is int and v >= 0 for v in values), "slot counter shape")
    commitments = [[v.decode() for v in row] for row in ORACLE_LINE.findall(raw)]
    require({"A", "H", "W2", "W3", "W4", "BaseMask"} <= {row[0] for row in commitments}, "all installed Oracle roles")
    return dict(zip(STATS, values)), commitments


def check(work, fixture, target):
    require(not work.stat().st_mode & 0o077, "A12 fixture must stay owner-only")
    pin = json.loads((work / INPUTS).read_bytes())
    require(pin["test_only"] is True and pin["profile_revision"] in ("1", "2"), "staged A12 test profile")
    binaries = {}
    env = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_"))}
    for role in ("control", "candidate"):
        tree = work / f"{role}-source"
        require(source_digest(tree) == pin[f"{role}_seeded_sha256"], f"unchanged {role} A12 fixture tree")
        cargo = ["--offline", "--locked", "--release", "-j", "3", "--target-dir", target,
                 "--manifest-path", tree / "hashline/Cargo.toml", "--features", "gpu-metal"]
        logged(work, role + "-build", ["cargo", "build", *cargo, "--example", EXAMPLE], env)
        dest = work / (role + "-fixture")
        shutil.copyfile(target / "release/examples" / EXAMPLE, dest)
        dest.chmod(0o700)
        binaries[role] = dest
    lease_env = {**env, "HL_GPU": "1", "HL_GPU_REQUIRED": "1", "RAYON_NUM_THREADS": "1"}
    lease = logged(work, "lease-lifetime", ["cargo", "test", *cargo, "--lib", LEASE_TEST, "--", "--ignored", "--test-threads=1"], lease_env)
    require(b"test result: ok. 1 passed; 0 failed" in lease and LEASE_TEST.encode() + b" ... ok" in lease,
            "the actual Metal lease lifetime test must execute")

    runs = {}
    def sample(name, role, workers, tables):
        actual, process = run(work, name, binaries[role], fixture, workers, a12_device_tables=tables)
        raw = (work / name / "fixture.log").read_bytes()
        stats, commitments = extract_probe(raw)
        require(b"[ZK60-METAL A12] compact slot sources" not in raw, "no A12 upload failure in the matched gate")
        runs[name] = {"process": process, "metal_slot_table_counters": stats}
        return actual, commitments, stats

    ref, ordered, cpu = sample("control-cpu-1", "control", 1, None)
    if pin["profile_revision"] == "1":
        frozen = json.loads((HERE / "BATCH_NEXT_GATE.json").read_bytes())["parity"]["comparison"]
        require(ref == frozen, "known /1 trained block and transcript")
    require(not any(cpu.values()), "GPU-disabled control performs no device table activity")
    got, rows, base = sample("control-metal-8", "control", 8, "1")
    require(got == ref and rows == ordered, "unchanged Metal control matches the CPU reference")
    for workers in (1, 3, 8):
        got, rows, stats = sample(f"candidate-metal-{workers}", "candidate", workers, "1")
        require(got == ref and rows == ordered, f"A12 Metal output at {workers} workers")
        require(stats["resident_data_hits"] > base["resident_data_hits"] and stats["device_builds"] > base["device_builds"],
                f"A12 residency must actually be used at {workers} workers")
    got, rows, host = sample("candidate-host-tables-8", "candidate", 8, "0")
    require(got == ref and rows == ordered and not any(host.values()), "host table fallback is byte-identical and performs no device builds")
    result = {"inputs": pin, "comparison": ref, "matched_ordered_commitments": len(ordered),
              "actual_metal_lease_lifetime_test_passed": True, "samples": runs}
    write_record(work / RESULT, result)
    return result


if __name__ == "__main__":
    os.umask(0o077)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    modes = p.add_mutually_exclusive_group(required=True)
    modes.add_argument("--stage-commit")
    modes.add_argument("--run", action="store_true", help="execute only under the shared Metal resource guard")
    p.add_argument("--profile", choices=("1", "2"))
    p.add_argument("--fixture", type=Path)
    p.add_argument("--target", type=Path)
    args = p.parse_args()
    if args.stage_commit:
        if not args.profile:
            p.error("--stage-commit requires --profile")
        result = prepare(args.work.resolve(), args.stage_commit, args.profile)
    else:
        if not (args.fixture and args.target) or args.profile:
            p.error("--run requires --fixture and --target and uses the staged profile")
        result = check(args.work.resolve(strict=True), args.fixture.resolve(strict=True), args.target.resolve())
    print(json.dumps(result, indent=2))
