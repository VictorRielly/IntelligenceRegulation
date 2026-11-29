"""Check the exact D84 speed commit against the reviewed changes and frozen /1 and W16R2 receipts."""
import argparse
from collections import defaultdict
from decimal import Decimal
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from check_integration import NATIVE, SOL, TESTS, extract_sources, git
from qualify_trained import run_guard
from speed_selector_check import exercise, reviewed_selector
from trained_receipt import inspect_receipt

TAG = "a9b7709603193dc90e29f856cf9ffd23d8ff9435"
CRATES = ("hashline", "zkp-core", "wide", "multiproof", "private-block-kernel", "private-block-kernel-shaped")
R13_FIXTURE_DIGEST = "c329d96a09d7104d3e17b5c94643e1040eb377c0dbd29f58e3364c1ffe209b5d"
OLD_RECEIPTS = {
    "zk60_attention_integration_20260919/block_public": "77186742500cbd6eea41d28868919fbad92b58e4ca83d2a9630dcdd2ed19fdf7",
    "zk60_private_block_evidence/owner_run1": "190064a8faa314213817f0ebae444a3067ef7a49dbd0f339fa09d83055d3f857",
    "zk60_rowfold_20260919/integration/native-block-0": "d97f1a36f749d926d5c48dea473e0fbc5ae7249bf63b3184945d38d2b2a398d5",
    "zk60_rowfold_20260919/integration/native-block-1": "d786b24b2f7270e2cc778850c65eeb7382f9a40d5f7e060103b64223fa35f2d7",
}


def stage_suite_fixtures(native, work):
    installed = REPO / "results/zk60_sol_20261031/r14-security-tier/loader-fixtures"
    local = work / "loader-fixtures"
    shutil.copytree(installed, local)
    inventory = {p.relative_to(local).as_posix(): sha(p) for p in local.rglob("*") if p.is_file()}
    require(len(inventory) == 128 and
            sha256(json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()).hexdigest() == R13_FIXTURE_DIGEST,
            "complete recovered R13 loader inputs including the three independent integer traces")
    for name, expected in OLD_RECEIPTS.items():
        record = Path("results") / name
        archive = REPO / record
        dest = native / record
        require(sha(archive / "block_receipt.bin") == expected and
                sha(archive / "block_expected.bin") == sha(dest / "block_expected.bin"),
                "pre-F12 toy receipt matches the archive and its committed statement: " + name)
        shutil.copyfile(archive / "block_receipt.bin", dest / "block_receipt.bin")
    return local


def check_sources(commit, changes, include_bat):
    require(re.fullmatch(r"[0-9a-f]{40}", commit) and
            git("rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit,
            "exact speed commit")
    git("merge-base", "--is-ancestor", TAG, commit)
    changed = set(git("diff", "--no-renames", "--name-only", "-z", TAG, commit, "--", NATIVE)
                  .decode().split("\0")) - {""}
    require(changed and changed == set(changes), "reviewed native path set equals the entire Git diff from /1")
    for path, expected in changes.items():
        require(re.fullmatch(r"[0-9a-f]{64}", expected) and
                sha256(git("show", f"{commit}:{path}")).hexdigest() == expected,
                f"reviewed contents of {path}")
    previous = json.loads(git("show", f"{TAG}:{SOL}/classifier/W16B6B_V1_INTEGRATION.json"))
    original = previous["patched_source_digests"]
    for path in original.keys() - changed:
        require(sha256(git("show", f"{commit}:{path}")).hexdigest() == original[path],
                f"unmodified /1 source {path}")
    combined = json.loads((HERE / "D84_COMBINED_RESULT.json").read_bytes())["source"]
    bat = json.loads((REPO / SOL / "classifier/d84/BATCH_NEXT_COMPOSITION_PREFLIGHT.json").read_bytes())
    require(bat["before"] == combined["combined_tree_sha256"] and
            bat["unchanged_metal_encoder_sha256"] == combined["metal_encoder_sha256"],
            "BAT composition matches the qualified round and encoder")
    encoder = "hashline/src/gpu/metal_wide.rs"
    measured_encoder = git("show", "beb2594b5d2a8f8fdae4628d7041110090848b70:results/zk60_agy_b6b_speed_20261129/metal_wide.rs")
    require(sha256(measured_encoder).hexdigest() == combined["metal_encoder_sha256"], "previously measured encoder")
    actual = git("show", f"{commit}:{NATIVE / encoder}")
    if actual != measured_encoder:
        reviewed_selector(measured_encoder.decode(), actual.decode())
    required = combined["gated_round_sources"] | {encoder: sha256(actual).hexdigest()}
    if include_bat:
        required.update(bat["bat_sources"])
    else:
        require(not any(str(NATIVE / name) in changes for name in bat["bat_sources"]), "BAT deferred in full")
    hooks = {"hashline/src/gpu/mod.rs", "hashline/src/private_block/block_compact.rs",
             "wide/row_fold/native.rs", "wide/row_fold/native/tower.rs"}
    require(changed == {str(NATIVE / name) for name in required.keys() | hooks}, "only reviewed native speed paths")
    require(all(changes.get(str(NATIVE / name)) == digest for name, digest in required.items()),
            "qualified component sources match the selected batch")
    return {"commit": commit, "base_commit": TAG, "reviewed_native_changes": changes,
            "unchanged_original_manifest_files": len(original.keys() - changed),
            "component_files_matched": required, "metal_capability_selector_changed": actual != measured_encoder}


def suite_counts(raw):
    totals = {"passed": 0, "failed": 0, "ignored": 0, "test_binaries_or_doctest_groups": 0}
    for counts in re.findall(rb"^test result: ok\. (\d+) passed; (\d+) failed; (\d+) ignored;", raw, re.M):
        for key, value in zip(("passed", "failed", "ignored"), counts):
            totals[key] += int(value)
        totals["test_binaries_or_doctest_groups"] += 1
    require(totals["test_binaries_or_doctest_groups"] and not totals["failed"], "completed Cargo test suite")
    return totals


def block_timings(path, side):
    samples = defaultdict(list)
    for line in path.read_text().splitlines():
        cells = [cell.strip() for cell in line.split("|")]
        if len(cells) > 4 and cells[0] == "PB-TIMING " + side and re.fullmatch(r"-?\d+\.\d+", cells[3]):
            samples[cells[1]].append(Decimal(cells[3]))
    require(len(samples["WALL CLOCK OF THE CALL"]) == 26 and
            sum(len(values) for name, values in samples.items() if name.startswith("slot ")) == 598,
            "all 26 trained block timings and 23 slots per block on " + side)
    return {name: {"count": len(values), "seconds": float(sum(values))} for name, values in samples.items()}


def check(commit, manifest_path, work, fixture, prepare_only, include_bat, reuse=None):
    os.umask(0o077)
    manifest = json.loads(manifest_path.read_bytes())
    changes = manifest["changed_sources"]
    evidence = check_sources(commit, changes, include_bat)
    base = manifest["base_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", base) and
            git("rev-parse", f"{base}:{NATIVE}").decode().strip() ==
            manifest["base_native_git_tree"] == git("rev-parse", f"{TAG}:{NATIVE}").decode().strip(),
            "source manifest is rooted at the unchanged tagged native tree")
    git("merge-base", "--is-ancestor", base, commit)
    require(bool(manifest["bat_gate"]) == include_bat, "manifest matches the selected BAT scope")
    work.mkdir(mode=0o700)
    work = work.resolve()
    metal, cpu = extract_sources(commit, work)
    native = metal.parent.parent
    seeded = work / "seeded"
    seeded.mkdir(mode=0o700)
    inventory = {p.relative_to(native).as_posix(): sha(p) for name in CRATES
                 for p in (native / name).rglob("*") if p.is_file()}
    digest = sha256(json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(len(inventory) == manifest["native_file_count"] and digest == manifest["post_patch_native_sha256"],
            "entire extracted six-crate tree matches the author manifest")
    prior_tests = git("ls-tree", "-r", "--name-only", TAG, "--", NATIVE / "hashline/tests").decode().splitlines()
    require(len(prior_tests) == manifest["tagged_hashline_integration_files_retained"] and
            all(path not in changes for path in prior_tests), "every tagged integration test is present unchanged")
    evidence.update(post_patch_native_sha256=digest, native_file_count=len(inventory),
                    original_integration_tests_retained=len(prior_tests), author_manifest_base=base)
    for name in CRATES:
        shutil.copytree(native / name, seeded / "source" / name)
    if reuse:
        record = json.loads((reuse / "SPEED_SOURCE_CHECK.json").read_bytes())
        require(record["commit"] == commit and record["reviewed_changes_sha256"] == sha(manifest_path),
                "existing build belongs to the same exact commit and manifest")
        prior_native = (reuse / "prover-source" / NATIVE).resolve(strict=True)
        cached = {p.relative_to(prior_native).as_posix(): sha(p) for name in CRATES
                  for p in (prior_native / name).rglob("*") if p.is_file() and "target" not in p.relative_to(prior_native).parts}
        require(cached == inventory, "every file in the existing build's source matches the fresh Git extraction")
        native = prior_native
        metal = native / "hashline/Cargo.toml"
    phases = {}
    binaries = {}
    replays = {}
    build = ["--release", "--offline", "--locked", "-j", "3"]
    env = ["env", "HL_GPU=0", "HL_GPU_REQUIRED=0", "HL_PB_ORACLE=0", "RAYON_NUM_THREADS=8"]
    frozen = json.loads((HERE / "TRAINED_RESULT.json").read_bytes())
    audit = json.loads(git("show", f"{TAG}:{SOL}/classifier/COMPATIBILITY_AUDIT.json"))

    def run(name, cmd, kind, need=12, cap=22, timeout=1200):
        phases[name] = run_guard(work, name, [*env, *cmd], kind=kind, need=need, cap=cap, timeout=timeout)
        return (work / (name + ".log")).read_bytes()

    evidence["reviewed_changes_sha256"] = sha(manifest_path)
    (work / "SPEED_SOURCE_CHECK.json").write_text(json.dumps(evidence, indent=2) + "\n")
    if prepare_only:
        return evidence
    loader_fixtures = stage_suite_fixtures(native, work)
    env.append("HL_R13_LOADER_FIXTURES=" + str(loader_fixtures))
    suite_temp = work / "suite-tmp"
    suite_temp.mkdir(mode=0o700)
    # The CLI permission test deliberately creates a 0644 prompt. Keep the directory private
    # and use the usual shell mask in the suite so the operating system preserves that mode.
    suite_env = ["env", "-u", "HL_GPU", "-u", "HL_GPU_REQUIRED", "-u", "HL_PB_ORACLE",
                 "-u", "HL_FOLD", "-u", "HL_NO_FOLD", "TMPDIR=" + str(suite_temp),
                 "/bin/sh", "-c", 'umask 022 && exec "$@"', "suite"]
    evidence["suite_fixtures"] = {"loader_files": 128, "loader_inventory_sha256": R13_FIXTURE_DIGEST,
                                  "original_pre_f12_receipts": OLD_RECEIPTS}
    require(evidence["metal_capability_selector_changed"], "approved CUDA/Metal selector correction")
    evidence["selector_matrix"] = exercise((native / "hashline/src/gpu/metal_wide.rs").read_text(), work)
    require(fixture is not None, "pinned public 52-token fixture directory")
    fixture = fixture.resolve(strict=True)
    build_flags = ["--target-dir", metal.parent / "target", "--manifest-path"]
    suites = {}
    for crate, features in (("hashline", ["--features", "gpu-metal"]), ("wide/native", []),
                            ("zkp-core", []), ("multiproof", ["--features", "wide-rung"]),
                            ("private-block-kernel", []), ("private-block-kernel-shaped", [])):
        manifest = native / crate / "Cargo.toml"
        # The dependency-free private-block-kernel has no standalone lockfile in the tag.
        flags = build if manifest.with_name("Cargo.lock").exists() else ["--release", "--offline", "-j", "3"]
        command = [*suite_env, "cargo", "test", "--no-fail-fast", *flags, *build_flags, manifest, *features]
        if crate == "hashline":
            # The two journal cases create same-PID, timestamp-named scratch directories.
            # Serialize outer integration cases; each case still starts the competing clients itself.
            tests = [arg for path in prior_tests for arg in ("--test", Path(path).stem)]
            groups = [("integration", tests, "1"), ("docs", ["--doc"], "1"), ("lib-bins", ["--lib", "--bins"], "8")]
            output = b"\n".join(run("speed-suite-hashline-" + group, [*command, *targets, "--", "--test-threads=" + count],
                                    "gpu", need=32, cap=64, timeout=3600) for group, targets, count in groups)
        else:
            output = run("speed-suite-" + crate.replace("/", "-"), [*command, "--", "--test-threads=1"],
                         "build", need=12, cap=64, timeout=3600)
        suites[crate] = suite_counts(output)
        if crate == "hashline":
            binaries_run = {name.decode() for name in re.findall(rb"Running (?:[^\s]+/)?tests/([^\s]+\.rs) \(", output)}
            require({Path(path).name for path in prior_tests} <= binaries_run,
                    "Cargo executed every tagged integration test binary")
            suites[crate]["integration_test_files_executed"] = sorted(binaries_run)
    output = run("speed-tests", ["cargo", "test", *build, *build_flags, metal, "--features", "gpu-metal",
                 "--lib", "--", "--test-threads=1", "--show-output", "--exact", *TESTS], "build").decode().splitlines()
    require(all(f"test {case} ... ok" in output for case in TESTS), "registry, layout and seeded legacy tests")
    golden = [line.split()[-1] for line in output if line.startswith("W16R2-GOLDEN W16R2_RUNG_H24 cpu ")]
    require(golden == [audit["legacy_seeded_digest"]], "complete pre-speed W16R2 golden digest")
    run("speed-seeded", [sys.executable, "-IB", HERE / "speed_seed_gate.py", seeded / "source", seeded,
                         fixture], "cpu", need=24, cap=44, timeout=1800)
    parity = json.loads((seeded / "SPEED_SEEDED_RESULT.json").read_bytes())
    for role, crate, features in (("cpu", cpu, []), ("metal", metal, ["--features", "gpu-metal"])):
        target = crate.parent / "target"
        run("speed-build-" + role, ["cargo", "build", *build, "--manifest-path", crate, "--target-dir",
            target, "--example", "zk60_classify", *features], "build")
        binary = target / "release/examples/zk60_classify"
        linked = subprocess.check_output(["otool", "-L", binary]).decode().splitlines()[1:]
        require(linked and any("Metal.framework" in lib for lib in linked) == (role == "metal"),
                "linked frameworks for " + role)
        binaries[role] = sha(binary)
        compact = json.loads(run("speed-compact-" + role, [sys.executable, "-IB", HERE / "replay_frozen.py",
                                 binary, work], "cpu"))
        with tempfile.TemporaryDirectory(dir=work) as temp:
            legacy = json.loads(run("speed-legacy-" + role, [sys.executable, "-IB",
                REPO / SOL / "classifier/verify_legacy.py", Path(temp) / "receipt", binary], "cpu"))
        require(compact["accepted"] and compact["archive_sha256"] == frozen["archive_sha256"] and
                compact["expected_identity"] == frozen["trained_identity"] and
                compact["proof_bytes"] == frozen["proof_bytes"] and
                legacy["verified"] and legacy["proof_bytes"] == 669_561_472 and legacy["whole_run_floor_bits"] == 97 and
                compact["frames"] == legacy["legacy_frames_rehashed"] == 28 and
                compact["guest_binary_sha256"] == legacy["verifier_sha256"] == binaries[role],
                "both frozen receipts verified by " + role)
        replays[role] = {"compact": compact, "legacy": legacy}
    require(binaries["cpu"] != binaries["metal"], "independent executables")
    fresh = work / "trained"
    fresh.mkdir(mode=0o700)
    driver = [sys.executable, "-IB", HERE / "phase_benchmark.py"]
    prove = json.loads(run("speed-prove", ["env", "HL_B6B_WIDE_NTT=metal", *driver, "prove", "b6b", fresh,
                       metal.parent / "target/release/examples/zk60_classify", fixture], "gpu", need=64, cap=100))
    verify = json.loads(run("speed-verify", [*driver, "verify", "b6b", fresh,
                        cpu.parent / "target/release/examples/zk60_classify", fixture], "cpu"))
    census, _ = inspect_receipt(fresh / "public/receipt")
    timings = {side: block_timings(fresh / (side + ".native.log"), side) for side in ("prove", "verify")}
    require(prove["binary_sha256"] == binaries["metal"] and verify["binary_sha256"] == binaries["cpu"] and
            prove["receipt_bytes"] == census["proof_bytes"] and len(census["segment_sha256"]) == 28 and
            census["trained_identity"] == verify["trained_statement_identity"] == frozen["trained_identity"] and
            verify["whole_run_floor_bits"] == census["floor_bits"] == 97 and
            verify["verdict"] == census["verdict"] == "not-flagged", "trained proof and independently built verifier")
    evidence.update(tests=TESTS, legacy_seeded_digest=golden[0], guarded_phases=phases,
                    rebuilt_binary_sha256=binaries, frozen_receipts=replays, existing_suites=suites,
                    trained_first_block_determinism=parity, fresh_trained=dict(prove=prove, verify=verify, census=census,
                        block_timings=timings, wide_encoder_setting="metal"))
    (work / "SPEED_INTEGRATION_GATE.json").write_text(json.dumps(evidence, indent=2) + "\n")
    return evidence


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("commit")
    cli.add_argument("reviewed_changes", type=Path, help="SPEED_D84_1_MANIFEST.json from the authors' release assembly")
    cli.add_argument("work", type=Path, help="new working directory")
    cli.add_argument("--fixture", type=Path, help="installed 52-token trained fixture (required for a full run)")
    cli.add_argument("--reuse-test-build-from", type=Path,
                     help="reuse an earlier build after comparing its full native inventory with a fresh exact-commit archive")
    cli.add_argument("--without-bat", action="store_true", help="use only if the coordinator defers the BAT kernel")
    cli.add_argument("--prepare-only", action="store_true", help="validate sources and isolated offline Cargo metadata")
    args = cli.parse_args()
    result = check(args.commit, args.reviewed_changes, args.work, args.fixture, args.prepare_only,
                   not args.without_bat, args.reuse_test_build_from)
    print(json.dumps({"commit": result["commit"], "native_changes": len(result["reviewed_native_changes"]),
                      "replays_completed": "frozen_receipts" in result}))
