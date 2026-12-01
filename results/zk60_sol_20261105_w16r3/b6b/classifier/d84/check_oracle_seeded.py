"""Stage or run the Oracle byte gate on detached copies of the D84 commit."""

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
from prepare_batch_round import HERE, edit
from prepare_oracle import apply_oracle
from prepare_seeded_gate import source_digest
from rehearse_revision2_speed import extract_reviewed_speed, inventory, record_hash, require
from run_seeded_gate import run

ASTRA = next(p for p in HERE.parents if (p / "ops/zkp-mvp").is_dir()) / "results/zk60_astra_20261026/app_small_receipt_20261129"
sys.path.insert(0, str(ASTRA))
from speed_seed_gate import stage as stage_seed_fixture

ORACLE = "wide/row_fold/native.rs"
CHANGES = {ORACLE, "zkp-core/src/kernel.rs", "zkp-core/src/pcs.rs"}
FRAME_PROBE = r'''        let codewords_digest = {
            // Hash canonical bytes without creating an installed-size byte copy.
            let mut h = hasher(None);
            let mut packed = [0u8; 4096];
            for words in encoded.chunks(packed.len() / 8) {
                for (dst, word) in packed.chunks_exact_mut(8).zip(words) {
                    dst.copy_from_slice(&word.0.to_le_bytes());
                }
                h.update(&packed[..8 * words.len()]);
            }
            *h.finalize().as_bytes()
        };
        let digest32 = |items: &[[u8; 32]]| {
            let mut h = hasher(None);
            for item in items { h.update(item); }
            *h.finalize().as_bytes()
        };
        let salts_digest = digest32(&salts);
        let leaves_digest = digest32(&leaves);
        let tree = MerkleTree::build_keyed(leaves, tag.node_key());
        let hex = |value: Digest| value.iter().map(|b| format!("{b:02x}")).collect::<String>();
        eprintln!("D84-ORACLE|{:?}|{}|{}|{}|{}|{}|{}", shape.role, rows, size,
                  hex(codewords_digest), hex(salts_digest), hex(leaves_digest), hex(tree.root()));'''
LINE = re.compile(rb"^D84-ORACLE\|([A-Za-z0-9]+)\|(\d+)\|(\d+)" + rb"\|([0-9a-f]{64})" * 4 + rb"$", re.M)


def stage(work, commit, *, apply=apply_oracle, scope=CHANGES, variant="oracle"):
    os.umask(0o077)
    work.mkdir(mode=0o700)
    with TemporaryDirectory(prefix="oracle-reference-", dir=work) as t:
        source, expected = extract_reviewed_speed(Path(t), commit)
        frozen, tiled = (work / f"{role}-source" for role in ("frozen", "tiled"))
        shutil.copytree(source, frozen)
        shutil.copytree(source, tiled)
    baseline = inventory(frozen)
    require(record_hash(baseline) == expected, "pinned unmodified exact-commit control")
    apply(tiled)
    changed = inventory(tiled)
    delta = {p: changed[p] for p in sorted(changed) if changed[p] != baseline.get(p)}
    require(set(baseline) == set(changed) and set(delta) == scope, "only the selected native paths are changed")
    for source in (frozen, tiled):
        stage_seed_fixture(source)
        edit(source / ORACLE, [("        let tree = MerkleTree::build_keyed(leaves, tag.node_key());", FRAME_PROBE)])
    old_test, new_test = inventory(frozen), inventory(tiled)
    require(set(old_test) == set(new_test) and {p for p, sha in new_test.items() if sha != old_test[p]} == scope,
            "the test-only overlays must add no source differences")
    prior = json.loads((HERE / "BATCH_NEXT_GATE.json").read_bytes())["parity"]["comparison"]
    data = {"base_commit": commit, "unseeded_base_sha256": expected,
            f"unseeded_{variant}_candidate_sha256": record_hash(changed), "unseeded_changed_sources": delta,
            "frozen_seeded_tree_sha256": source_digest(frozen), "tiled_seeded_tree_sha256": source_digest(tiled),
            "prior_full_frame_and_transcript": prior, "test_only": True}
    (work / "ORACLE_GATE_INPUTS.json").write_text(json.dumps(data, indent=2) + "\n")
    return data


def check(work, fixture, target):
    require(not work.stat().st_mode & 0o077, "Oracle gate requires owner-only scratch")
    pin = json.loads((work / "ORACLE_GATE_INPUTS.json").read_bytes())
    profile = pin.get("profile_revision", "1")
    prior = pin.get("prior_full_frame_and_transcript")
    require((profile == "1" and isinstance(prior, dict)) or (profile == "2" and prior is None),
            "a /1 prior is never used for independently seeded /2")
    paths = {}
    for role in ("frozen", "tiled"):
        tree = work / f"{role}-source"
        require(source_digest(tree) == pin[f"{role}_seeded_tree_sha256"], f"pinned {role} seeded tree")
        subprocess.run(["cargo", "build", "--offline", "--locked", "--release", "-j", "3", "--target-dir", target,
                        "--manifest-path", tree / "hashline/Cargo.toml", "--example", "d84_first_block_fixture"], check=True)
        paths[role] = work / f"{role}-fixture"
        shutil.copyfile(target / "release/examples/d84_first_block_fixture", paths[role])
        paths[role].chmod(0o700)

    def sample(role, workers):
        name = f"{role}-{workers}"
        result, information = run(work, name, paths[role], fixture, workers)
        matches = LINE.findall((work / name / "fixture.log").read_bytes())
        roles = {m[0].decode() for m in matches}
        require({"A", "H", "W2", "W3", "W4", "BaseMask"} <= roles, f"all installed Oracle trees: {name}")
        return result, information, [[col.decode() for col in row] for row in matches]

    expected, reference, digests = sample("frozen", 1)
    if prior is not None:
        require(expected == prior, "frozen /1 still reproduces its previously qualified fixed-seed frame")
    variants = {}
    for workers in (1, 3, 8):
        actual, before, observed = sample("tiled", workers)
        require(actual == expected, f"fixed-seed full frame and transcript at {workers} workers")
        require(observed == digests, f"ordered Oracle codewords, salts, leaves and roots at {workers} workers")
        variants[str(workers)] = before
    result = {"inputs": pin, "comparison": expected, "reference": reference,
              "tiled": variants, "ordered_commitment_digests": digests}
    (work / "ORACLE_GATE_RESULT.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path)
    modes = cli.add_mutually_exclusive_group(required=True)
    modes.add_argument("--stage-commit")
    modes.add_argument("--run", action="store_true")
    cli.add_argument("--fixture", type=Path)
    cli.add_argument("--target", type=Path)
    args = cli.parse_args()
    if args.stage_commit:
        result = stage(args.work.resolve(), args.stage_commit)
        print(json.dumps(result, indent=2))
    else:
        require(args.fixture and args.target, "pass both the retained fixture and Cargo target under the shared guard")
        check(args.work.resolve(strict=True), args.fixture.resolve(strict=True), args.target.resolve())
