"""Replay the full native compact receipt and export public-only evidence."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from candidate_spec import read_candidate
from boundary_run import HERE, REPO, require, sha
from trained_receipt import inspect_receipt, package


def load(path):
    return json.loads(path.read_bytes())


def native_event(work, phase, event):
    prefix = ('{"event":"' + event + '"').encode()
    matches = [json.loads(line) for line in (work / (phase + ".native.log")).read_bytes().splitlines()
               if line.startswith(prefix)]
    require(len(matches) == 1, "one native " + event + " event for " + phase)
    return matches[0]


def run_guard(work, name, command, kind="cpu", need=12, cap=18, timeout=360):
    info, log = work / f"{name}.guard.json", work / f"{name}.log"
    args = [sys.executable, str(REPO / "scripts/zk60_resource_guard.py"), "run", "--class", kind,
            "--label", "astra-b6b-" + name, "--need-gib", str(need), "--cap-gib", str(cap),
            "--max-secs", str(timeout), "--wait-secs", "2400", "--result-json", str(info),
            "--log", str(log), "--", *map(str, command)]
    subprocess.run(args, check=True, cwd=REPO)
    result = load(info)
    require(result["exit"] == 0 and result["guard_killed"] is None, "guarded stage")
    return {k: result[k] for k in ("run_id", "ts_end", "child_wall_seconds", "peak_rss_gib")}


def guarded(work, name, command):
    return run_guard(work, name, [sys.executable, "-IB", *command])


def qualify(work, prover, verifier, spec_path=None):
    candidate = read_candidate(spec_path)
    flags = ["--candidate-spec", spec_path] if spec_path else []
    os.umask(0o077)
    require(load(work / "prove.guard.json")["exit"] == 0, "completed native proving run")
    phases = {}
    runner = HERE / "boundary_run.py"
    phases["verify"] = guarded(work, "verify", [runner, "verify", work, prover, "--profile", "b6b", *flags])
    root = work / "public/receipt"
    census, paths = inspect_receipt(root, candidate)
    pin = (work / "model-pin").read_text().strip()
    require(census["trained_identity"] == pin, "expected model identity")
    archive = work / "classifier-receipt.tar"
    if not archive.exists():
        package(root, archive, paths)
    guest = work / "guest-receipt"
    if not guest.exists():
        guest.mkdir(mode=0o700)
        with tarfile.open(archive, "r:") as tar:
            require(tar.getnames() == paths and all(m.isreg() for m in tar.getmembers()),
                    "guest packet inventory")
            tar.extractall(guest, filter="data")
    require(inspect_receipt(guest, candidate)[0] == census, "guest packet byte identity")
    build = work / "guest-build.guard.json"
    deadline = time.monotonic() + 2400
    while not build.exists() and time.monotonic() < deadline:
        time.sleep(5)
    require(build.is_file() and load(build)["exit"] == 0 and verifier.is_file(), "separate CPU verifier build")
    phases["guest"] = guarded(work, "guest", [runner, "verify", work, verifier, "--profile", "b6b",
                                              "--guest-receipt", guest, *flags])
    phases["owner"] = guarded(work, "owner", [runner, "owner", work, verifier, "--profile", "b6b", *flags])
    controls = {}
    for name in ("base-path", "boundary-path", "tower-length"):
        phases[name] = guarded(work, name, [HERE / "guest_controls.py", work, verifier, name, *flags])
        controls[name] = load(work / f"{name}.log")
    legacy = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/verify_legacy.py"
    with tempfile.TemporaryDirectory(dir=work) as stage:
        phases["baseline"] = guarded(work, "baseline", [legacy, Path(stage) / "frozen", verifier])
        controls["baseline"] = load(work / "baseline.log")
    if spec_path:
        name = "v2-under-v1"
        phases[name] = guarded(work, name, [HERE / "guest_controls.py", work, verifier, name, *flags])
        controls[name] = load(work / f"{name}.log")
        frozen = [HERE / "replay_frozen.py", verifier, work]
        for name, extra in (("frozen-v1", []), ("v1-under-v2",
                            ["--other-flag=" + candidate.flag, "--other-pin", work / "model-pin"])):
            phases[name] = guarded(work, name, frozen + extra)
            controls[name] = load(work / f"{name}.log")
    owner = native_event(work, "owner", "content-checked")
    require(owner["content_total"] == 52 and owner["range"] == [0, 52] and owner["verdict"] == census["verdict"],
            "owner binding to all 52 tokens")
    prerequisites = ["build", "pin", "prove", "guest-build"]
    if spec_path:
        prerequisites.append("revision-words")
    for name in prerequisites:
        record = load(work / (name + ".guard.json"))
        require(record["exit"] == 0 and record["guard_killed"] is None, "prerequisite guard")
        phases[name] = {k: record[k] for k in ("run_id", "ts_end", "child_wall_seconds", "peak_rss_gib")}
    proved = native_event(work, "prove", "proved")
    require(proved["receipt_bytes"] == census["proof_bytes"] and proved["segments"] == 28,
            "native proved event matches the measured receipt")
    timing = dict(proof_seconds=proved["prove_seconds"], prover_command_seconds=proved["total_seconds"],
                  cpu_guest_verify_seconds=native_event(work, "guest-verify", "classified")["verify_seconds"])
    result = dict(census, archive_bytes=archive.stat().st_size, archive_sha256=sha(archive),
                  prover_binary_sha256=sha(prover), guest_binary_sha256=sha(verifier), input_owner=owner,
                  guard_phases=phases, native_controls=controls, native_timing=timing, old_receipt_bytes=669_561_472)
    (work / "TRAINED_RESULT.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path)
    cli.add_argument("prover", type=Path)
    cli.add_argument("guest", type=Path)
    cli.add_argument("--candidate-spec", type=Path)
    args = cli.parse_args()
    result = qualify(args.work.resolve(), args.prover.resolve(strict=True), args.guest.resolve(), args.candidate_spec.resolve() if args.candidate_spec else None)
    print(json.dumps({k: result[k] for k in ("profile", "proof_bytes", "archive_bytes", "floor_bits", "verdict")}))
