"""Measure first-fold replay and W2 batching on the same trained request as the D84 release gate."""
import argparse
from decimal import Decimal
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import require, sha
from check_integration import NATIVE
from check_speed_integration import CRATES
from qualify_trained import run_guard
from run_compact_profile import candidate_digest
from trained_receipt import inspect_receipt


def stage(work, gate):
    published = json.loads((gate / "SPEED_SOURCE_CHECK.json").read_bytes())
    source = work / "source"
    for crate in CRATES:
        shutil.copytree(gate / "guest-source" / NATIVE / crate, source / crate,
                        ignore=shutil.ignore_patterns("target"))
    require(candidate_digest(source) == published["post_patch_native_sha256"], "exact unmodified speed release")
    path = source / "wide/row_fold/native/tower.rs"
    content = path.read_text()
    for side, args in (("prove", "batch, parent, a.root(), h.root(), &first"),
                       ("verify", "batch, parent, a_root, h_root, &proof.first")):
        call = f"self.first.replay_first({args})?"
        original = ("let b2 = self\n            .first\n            .replay_first(" + args +
                    ")?\n            .batch_next(ntt)?;")
        replacement = f"""let b2 = {{
            let w2_start = std::time::Instant::now();
            let first_replay = {call};
            let w2_batch_start = std::time::Instant::now();
            let batch = first_replay.batch_next(ntt)?;
            drop(first_replay);
            let w2_end = std::time::Instant::now();
            eprintln!("D84-W2|{side}|{{}}|{{}}", (w2_batch_start - w2_start).as_nanos(),
                      (w2_end - w2_batch_start).as_nanos());
            batch
        }};"""
        require(content.count(original) == 1, "exact first replay and batching call on " + side)
        content = content.replace(original, replacement)
    path.write_text(content)
    evidence = {"commit": published["commit"], "unmodified_source_sha256": published["post_patch_native_sha256"],
                "timed_source_sha256": candidate_digest(source), "only_timed_file": str(path.relative_to(source)),
                "timed_file_sha256": sha(path)}
    (work / "W2_MEASUREMENT_INPUTS.json").write_text(json.dumps(evidence, indent=2) + "\n")
    return source, evidence


def read_times(log, side):
    rows = re.findall(rb"^D84-W2\|" + side.encode() + rb"\|(\d+)\|(\d+)$", log.read_bytes(), re.M)
    require(len(rows) == 26, "one complete W2 interval for every trained block on " + side)
    rows = [(int(a), int(b)) for a, b in rows]
    replay, batch = (sum(values) for values in zip(*rows))
    def seconds(ns):
        return float(Decimal(ns) / 1_000_000_000)
    return {"intervals": len(rows), "first_fold_replay_seconds": seconds(replay), "w2_batch_only_seconds": seconds(batch),
            "w2_replay_and_batch_seconds": seconds(replay + batch), "block_intervals_ns": rows}


def run(work, fixture):
    evidence = json.loads((work / "W2_MEASUREMENT_INPUTS.json").read_bytes())
    source = work / "source"
    require(candidate_digest(source) == evidence["timed_source_sha256"], "untouched measurement source")
    flags = ["--release", "--offline", "--locked", "-j", "3", "--manifest-path", source / "hashline/Cargo.toml"]
    guards = {}
    bins = {}
    for side, features in (("prove", ["--features", "gpu-metal"]), ("verify", [])):
        target = work / (side + "-target")
        name = "w2-build-" + side
        guards[name] = run_guard(work, name, ["cargo", "build", *flags, "--target-dir", target, "--example",
                                 "zk60_classify", *features], kind="build", need=8, cap=16, timeout=750)
        bins[side] = target / "release/examples/zk60_classify"
        libs = subprocess.check_output(["otool", "-L", bins[side]]).decode().splitlines()[1:]
        require(libs and any("Metal.framework" in line for line in libs) == (side == "prove"), "independent builds")
    fresh = work / "request"
    fresh.mkdir(mode=0o700)
    events = {}
    times = {}
    for side in ("prove", "verify"):
        name = "w2-" + side
        command = ["env", "HL_B6B_WIDE_NTT=metal", sys.executable, "-IB", HERE / "phase_benchmark.py",
                   side, "b6b", fresh, bins[side], fixture]
        gpu = side == "prove"
        guards[name] = run_guard(work, name, command, kind="gpu" if gpu else "cpu", need=64 if gpu else 12,
                                 cap=100 if gpu else 22, timeout=900)
        events[side] = json.loads((work / (name + ".log")).read_bytes())
        require(events[side]["binary_sha256"] == sha(bins[side]), "actual measured binary")
        times[side] = read_times(fresh / (side + ".native.log"), side)
    census, _ = inspect_receipt(fresh / "public/receipt")
    require(events["prove"]["receipt_bytes"] == census["proof_bytes"] and len(census["segment_bytes"]) == 28 and
            census["trained_identity"] == events["verify"]["trained_statement_identity"] and
            events["verify"]["whole_run_floor_bits"] == census["floor_bits"] == 97, "complete verified receipt")
    result = dict(evidence, times=times, events=events, guards=guards, census=census)
    (work / "W2_MEASUREMENT.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({side: sample["w2_replay_and_batch_seconds"] for side, sample in times.items()}))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path)
    action = cli.add_mutually_exclusive_group(required=True)
    action.add_argument("--stage-from-gate", type=Path)
    action.add_argument("--run-on-fixture", type=Path)
    args = cli.parse_args()
    os.umask(0o077)
    work = args.work.resolve()
    if args.stage_from_gate:
        work.mkdir(mode=0o700)
        stage(work, args.stage_from_gate.resolve(strict=True))
    else:
        run(work, args.run_on_fixture.resolve(strict=True))
