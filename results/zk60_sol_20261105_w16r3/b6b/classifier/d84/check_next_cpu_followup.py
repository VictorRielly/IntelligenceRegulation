"""Prepare independent Oracle and W3 CPU gates. Run natively under the shared guard."""

import argparse
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_oracle_seeded as seeded
from check_unseeded_batch import check_prepared, sha
from prepare_oracle import apply_oracle
from prepare_w3_cpu import NATIVE, TOWER, apply_w3_cpu
from rehearse_revision2_speed import extract_reviewed_speed, inventory, record_hash, require


VARIANTS = {
    "oracle": (apply_oracle, seeded.CHANGES,
               "e380d93f4ea9ff32d3a006dda4e08127a8476fb3ff26f4404965eabd631a3fd8"),
    "w3": (apply_w3_cpu, {NATIVE, TOWER},
           "a5f05125d355e8af9897185b2060a1c7a309924cc683a8aba42bb2f992b33004"),
}
SEED_INPUTS = "ORACLE_GATE_INPUTS.json"
SEED_RESULT = "ORACLE_GATE_RESULT.json"
CLEAN_INPUTS = "UNSEEDED_SOURCE.json"
CLEAN_RESULT = "UNSEEDED_RECEIPTS.json"
INPUTS = "FOLLOWUP_GATE_INPUTS.json"
RESULT = "FOLLOWUP_GATE_RESULT.json"


def write_record(path, record):
    with path.open("x") as out:
        json.dump(record, out, indent=2)
        out.write("\n")


def check_clean_pin(tree, expected, files=None):
    if files is None:
        files = inventory(tree)
    require(record_hash(files) == expected, "clean candidate must match the independently reviewed pin")
    for path in files:
        require("d84_first_block_fixture" not in path, "clean candidate has no fixture source")
        if path.endswith(".rs"):
            raw = (tree / path).read_bytes()
            require(not any(marker in raw for marker in (b"D84-ORACLE|", b"D84-FIXTURE-", b"d84_scratch_fixture")),
                    f"clean candidate has no test instrumentation: {path}")


def prepare(work, commit, variant):
    os.umask(0o077)
    work.mkdir(mode=0o700)
    apply, scope, expected = VARIANTS[variant]
    seed_work, clean_work = work / "seeded", work / "clean"
    seed_control = seeded.stage(seed_work, commit, apply=apply, scope=scope, variant=variant)
    require(seed_control[f"unseeded_{variant}_candidate_sha256"] == expected, "seeded overlay anchored to reviewed clean source")

    clean_work.mkdir(mode=0o700)
    tree = clean_work / "source"
    # Extract independently from Git; never copy either of the seeded trees.
    with TemporaryDirectory(prefix="followup-clean-base-", dir=work) as scratch:
        base, base_digest = extract_reviewed_speed(Path(scratch), commit)
        old = inventory(base)
        shutil.copytree(base, tree)
    require(seed_control["unseeded_base_sha256"] == base_digest, "same exact base for the two independent stages")
    apply(tree)
    files = inventory(tree)
    check_clean_pin(tree, expected, files)
    delta = {name: files[name] for name in sorted(files) if files[name] != old.get(name)}
    require(set(files) == set(old) and set(delta) == scope
            and delta == seed_control["unseeded_changed_sources"], "same reviewed runtime-only patch in both stages")
    write_record(clean_work / CLEAN_INPUTS, {"variant": variant, "base_commit": commit,
                 "candidate_tree_sha256": expected, "changed_sources": delta, "receipt_replays_are_unseeded": True})
    inputs = {"variant": variant, "speed_base_commit": commit, "speed_base_inventory_sha256": base_digest,
              "candidate_inventory_sha256": expected, "changed_sources": delta,
              "seeded_inputs_sha256": sha(seed_work / SEED_INPUTS),
              "clean_inputs_sha256": sha(clean_work / CLEAN_INPUTS), "native_checks_executed": False}
    write_record(work / INPUTS, inputs)
    return inputs


def check(work, fixture, targets):
    require(not work.stat().st_mode & 0o077, "follow-up gate requires owner-only scratch")
    pin = json.loads((work / INPUTS).read_bytes())
    variant = pin["variant"]
    _, scope, expected = VARIANTS[variant]
    seed_work, clean_work = work / "seeded", work / "clean"
    tree = clean_work / "source"
    require(pin["candidate_inventory_sha256"] == expected and set(pin["changed_sources"]) == scope,
            "reviewed candidate and scope")
    require(sha(seed_work / SEED_INPUTS) == pin["seeded_inputs_sha256"]
            and sha(clean_work / CLEAN_INPUTS) == pin["clean_inputs_sha256"], "both prepared input manifests unchanged")
    check_clean_pin(tree, expected)

    seeded.check(seed_work, fixture, targets / "seeded")
    parity = json.loads((seed_work / SEED_RESULT).read_bytes())
    replay = check_prepared(clean_work, targets / "clean", tree / "hashline")
    result = {"variant": variant, "speed_base_commit": pin["speed_base_commit"],
              "candidate_inventory_sha256": expected, "native_checks_executed": True,
              "seeded_record_sha256": sha(seed_work / SEED_RESULT),
              "clean_replay_record_sha256": sha(clean_work / CLEAN_RESULT),
              "matched_worker_counts": [parity["tiled"][str(w)]["workers"] for w in (1, 3, 8)],
              "matched_frame_and_transcript": parity["comparison"],
              "ordered_matched_commitments": len(parity["ordered_commitment_digests"]),
              "frozen_compact": replay["frozen_compact"], "frozen_legacy": replay["frozen_legacy"]}
    write_record(work / RESULT, result)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    modes = p.add_mutually_exclusive_group(required=True)
    modes.add_argument("--stage-commit")
    modes.add_argument("--run", action="store_true")
    p.add_argument("--variant", choices=tuple(VARIANTS))
    p.add_argument("--fixture", type=Path)
    p.add_argument("--targets", type=Path)
    args = p.parse_args()
    os.umask(0o077)
    if args.stage_commit:
        if not args.variant:
            p.error("--stage-commit requires --variant")
        result = prepare(args.work.resolve(), args.stage_commit, args.variant)
    else:
        if not (args.fixture and args.targets) or args.variant:
            p.error("--run requires --fixture and --targets and uses the staged variant")
        result = check(args.work.resolve(strict=True), args.fixture.resolve(strict=True), args.targets.resolve())
    print(json.dumps(result, indent=2))
