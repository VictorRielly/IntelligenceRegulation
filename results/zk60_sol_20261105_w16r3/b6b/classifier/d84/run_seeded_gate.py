"""Compare the canonical first-block frame and transcript in four processes."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "ops/zkp-mvp").is_dir())
ASTRA = ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129"
sys.path.insert(0, str(ASTRA))
from boundary_run import local_export, require, sha

FRAME = re.compile(rb"^D84-FIXTURE-FRAME\|(\d+)\|([a-f0-9]{64})$", re.M)
TRANSCRIPT = re.compile(rb"^D84-FIXTURE-TRANSCRIPT\|([a-f0-9]{64})\|(\d+)$", re.M)
FINISHED = b"D84 fixture completed the first block without writing a receipt"
FIXTURE = "cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136"


def run(work, name, binary, fixture, workers, *, a12_device_tables=None):
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS

    require(sha(fixture / "content.ids") == FIXTURE, "only the pinned public input may enter this test")
    export = local_export("prove")
    here = work / name
    here.mkdir(mode=0o700)
    (here / "public").mkdir(mode=0o700)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_"))}
    env.update(ZK60_MODELS=str(NATIVE_MODELS), HL_GPU="0", HL_GPU_REQUIRED="0", HL_PB_ORACLE="0",
               HL_CLASSIFY_HOST_FAST="0", RAYON_NUM_THREADS=str(workers),
               HL_OWNER_PRIVATE_DIR=str(here / "diagnostics"))
    if a12_device_tables is not None:
        require(a12_device_tables in ("0", "1"), "A12 fixture selects host or device tables")
        env.update(HL_GPU="1", HL_METAL_DEVICE_TABLES=a12_device_tables, HL_B6B_WIDE_NTT="cpu")
    log = here / "fixture.log"
    cmd = [binary, export, fixture, here, CONTEXT]
    started = time.monotonic()
    with log.open("xb") as out:
        child = subprocess.run(cmd, env=env, stdout=out, stderr=subprocess.STDOUT)
    elapsed = time.monotonic() - started
    raw = log.read_bytes()
    diagnostic = here / "diagnostics/refusals.log"
    stopped = FINISHED in raw or diagnostic.is_file() and FINISHED in diagnostic.read_bytes()
    if child.returncode != 1 or not stopped:
        raise RuntimeError(f"{name} did not reach the first-block stop. See {log}")
    (length, digest), = FRAME.findall(raw)
    (state, draws), = TRANSCRIPT.findall(raw)
    require(int(length) > 1_000_000 and int(draws) > 0, "native trained first-block frame")
    require(not any(p.suffix in {".bin", ".dec"} for p in here.rglob("*"))
            and not (here / "public/receipt").exists(), "no seeded segments, receipt or decommitments on disk")
    return dict(frame_bytes=int(length), frame_sha256=digest.decode(), transcript_state=state.decode(),
                transcript_draws=int(draws)), dict(workers=workers, elapsed_seconds=elapsed, binary_sha256=sha(binary))


def main(args):
    os.umask(0o077)
    work = args.work.resolve(strict=True)
    require(not work.stat().st_mode & 0o077, "owner-only seed gate")
    require(args.workers == 8, "installed D84 comparison requires 1, 3 and 8 workers")
    manifest = json.loads((work / "SEED_GATE_INPUTS.json").read_bytes())
    variant = manifest.get("variant", "round")
    prior = manifest.get("previous_round_gate")
    require(manifest.get("test_only") is True and variant in ("round", "batch-next")
            and (variant == "batch-next") == (prior is not None), "prepared detached seed gate")
    fixture = args.fixture.resolve(strict=True)
    ref, ref_run = run(work, "frozen-w1", args.reference.resolve(strict=True), fixture, 1)
    if prior is not None:
        require(ref == prior["comparison"], "BAT control must still reproduce the qualified round frame and transcript")
    variants = {}
    for workers in (1, 3, args.workers):
        name = f"tiled-w{workers}"
        got, info = run(work, name, args.candidate.resolve(strict=True), fixture, workers)
        require(got == ref, f"{name} differs from the frozen {variant} control")
        variants[name] = info
    result = dict(scope="first full native trained block frame only, without publishing seeded proof material",
                  variant=variant, reference_commit=manifest["reference_commit"],
                  control=manifest.get("control", "tagged round"), comparison=ref,
                  reference=ref_run, candidate=variants)
    if prior is not None:
        result["previous_round_gate_sha256"] = prior["sha256"]
    with (work / "SEED_GATE_RESULT.json").open("x") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
    print(json.dumps(result))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("fixture", type=Path)
    p.add_argument("reference", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--workers", type=int, default=8)
    main(p.parse_args())
