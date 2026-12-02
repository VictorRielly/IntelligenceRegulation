"""Replay the two frozen receipts with an unseeded D84 candidate.

Run this entry under the shared guard. It tests a separate source tree from
the fixed-seed parity harness and does not generate a new proof.
"""

import argparse
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from prepare_batch_round import HERE, INTEGRATED_V1_BASE, materialize, prepare as prepare_round
from prepare_seeded_gate import BAT_DIFF, ROUND_DIFF

REPO = next(p for p in HERE.parents if (p / "ops/zkp-mvp").is_dir())
ASTRA = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
sys.path.insert(0, str(ASTRA))
from check_integration import TESTS

PINNED_CANDIDATES = {
    "round": "07f93701a796d498e148e5d5cb06edf507592198f4225b10d6e1224867920787",
    "batch-next": "1221d2aacab869a23226506eb7b7a3e4c32151089f3b73449fc6f8c963da83b0",
}


def sha(path):
    with path.open("rb") as handle:
        return file_digest(handle, "sha256").hexdigest()


def source_file_hashes(root):
    return {path.relative_to(root).as_posix(): sha(path)
            for path in root.rglob("*") if path.is_file()}


def stage_source(work, variant="round"):
    work.mkdir(mode=0o700)
    if variant == "round":
        prepare, expected_diff = prepare_round, ROUND_DIFF
    elif variant == "batch-next":
        from prepare_batch_next import prepare as prepare_batch_next
        prepare, expected_diff = prepare_batch_next, ROUND_DIFF | BAT_DIFF
    else:
        raise ValueError(f"unknown native replay variant {variant!r}")
    candidate = prepare(work / "candidate-source")
    with TemporaryDirectory(prefix="tag-control-", dir=work) as tmp:
        reference = materialize(Path(tmp) / "reference", INTEGRATED_V1_BASE)
        old, new = (source_file_hashes(tree.parent) for tree in (reference, candidate))
    changed = {p for p in old.keys() | new.keys() if old.get(p) != new.get(p)}
    if changed != expected_diff:
        raise ValueError(f"unexpected D84 {variant} replay source diff: {sorted(changed)}")
    if any("d84_first_block_fixture" in p for p in new):
        raise ValueError("fixed-seed test-only sources cannot enter receipt replay")
    for path in changed:
        raw = (candidate.parent / path).read_bytes()
        if b"d84_scratch_fixture" in raw or b"D84-FIXTURE-" in raw:
            raise ValueError("unexpected seed fixture hook in unseeded candidate")
    pin = {p: new[p] for p in sorted(changed)}
    bundle = json.dumps(new, sort_keys=True, separators=(",", ":")).encode()
    digest = sha256(bundle).hexdigest()
    if digest != PINNED_CANDIDATES[variant]:
        raise ValueError(f"unseeded {variant} source no longer matches Astra's independent tree: {digest}")
    record = {"variant": variant, "base_commit": INTEGRATED_V1_BASE, "candidate_tree_sha256": digest,
              "changed_sources": pin, "receipt_replays_are_unseeded": True}
    (work / "UNSEEDED_SOURCE.json").write_text(json.dumps(record, indent=2) + "\n")
    return candidate


def stage(work, name, command, env):
    log = work / (name + ".log")
    with log.open("xb") as out:
        result = subprocess.run(command, env=env, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{name} exited {result.returncode}, see {log}")
    return log.read_bytes()


def check(work, target, variant="round"):
    return check_prepared(work, target, stage_source(work, variant))


def check_prepared(work, target, source):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_"))}
    env.update(HL_GPU="0", HL_GPU_REQUIRED="0", HL_PB_ORACLE="0", RAYON_NUM_THREADS="8")
    cargo = ["--offline", "--locked", "--release", "-j", "3", "--target-dir", target,
             "--manifest-path", source / "Cargo.toml"]
    tests = ["cargo", "test", *cargo, "--lib", "--", "--test-threads=1", "--show-output", "--exact", *TESTS]
    lines = stage(work, "registry-layout-seed", tests, env).decode().splitlines()
    if any("test " + name + " ... ok" not in lines for name in TESTS):
        raise ValueError("registry, layout and seeded W16R2 tests must all execute")
    digest = [m[1] for line in lines if (m := re.fullmatch(r"W16R2-GOLDEN W16R2_RUNG_H24 cpu ([0-9a-f]{64})", line))]
    expected = json.loads((HERE.parent / "COMPATIBILITY_AUDIT.json").read_bytes())["legacy_seeded_digest"]
    if digest != [expected]:
        raise ValueError("legacy core seed changed")

    stage(work, "unseeded-guest-build", ["cargo", "build", *cargo, "--example", "zk60_classify"], env)
    binary = target / "release/examples/zk60_classify"
    binary_digest = sha(binary)
    linked = subprocess.check_output(["otool", "-L", binary], text=True).splitlines()[1:]
    if not linked or any("Metal.framework" in path for path in linked):
        raise ValueError("the CPU guest must not link Metal")
    compact = json.loads(stage(work, "frozen-compact", [sys.executable, "-IB", ASTRA / "replay_frozen.py", binary, work], env))
    with TemporaryDirectory(dir=work) as tmp:
        legacy = json.loads(stage(work, "frozen-legacy", [sys.executable, "-IB", HERE.parent / "verify_legacy.py", Path(tmp) / "receipt", binary], env))
    if not (compact["accepted"] and legacy["verified"] and compact["frames"] == legacy["legacy_frames_rehashed"] == 28
            and compact["proof_bytes"] == 45_808_552 and legacy["proof_bytes"] == 669_561_472
            and legacy["whole_run_floor_bits"] == 97
            and compact["guest_binary_sha256"] == legacy["verifier_sha256"] == binary_digest):
        raise ValueError("both pinned native receipts must replay using the candidate CPU guest")
    result = {"source": json.loads((work / "UNSEEDED_SOURCE.json").read_bytes()),
              "cpu_guest_sha256": binary_digest, "tests": list(TESTS), "seeded_w16r2_digest": expected,
              "frozen_compact": compact, "frozen_legacy": legacy}
    (work / "UNSEEDED_RECEIPTS.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("--target", type=Path)
    p.add_argument("--variant", choices=tuple(PINNED_CANDIDATES), default="round")
    p.add_argument("--prepare-only", action="store_true")
    args = p.parse_args()
    os.umask(0o077)
    work = args.work.resolve()
    if args.prepare_only:
        stage_source(work, args.variant)
    elif args.target:
        check(work, args.target.resolve(), args.variant)
    else:
        p.error("--target is required when running native checks")
