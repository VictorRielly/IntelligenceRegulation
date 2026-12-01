#!/usr/bin/env python3
"""Fixed complete compact-token build, metadata, two producers/fresh verifiers and audit.

This entry accepts no command, source, limit or payload arguments. Every stage
uses the unchanged common guard, common heavy/build locks and ten-second gap.
Source306 has three reviewed test-only deltas: exact test profile registration,
token-kind allowance and appended fixture helpers. Production profile arrays
stay unchanged. Candidate/inputs are immutable after preparation. No installation,
adoption, network fetch or external weights.
"""
import argparse
import ast
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from d78_public_transcript186 import require
from guard_launch_policy328 import guard_environment

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUT = HERE / "d78-compact-token329"
SPEC = HERE / "D78_COMPACT_TOKEN_BATCH_329_SPEC.json"
SOURCE = HERE / "SOURCE-d78-306.json"
GUARD_SHA = "ed8b5b38660c88f723be8c0293f48b6a38f54099d143f37ea2fcf9be4b410f17"
GAP_SHA = "7beb5dc71ac87b44b884fd560213c4069e4e3019dbf0cb160f8fda80ec06352c"


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def write_new(path, value):
    with path.open("x") as f:
        json.dump(value, f, indent=2)
        f.write("\n")


def verify(spec):
    for name, expected in spec["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "compact fixed input: " + name)
    source = json.loads(SOURCE.read_text())
    parent = json.loads((HERE / "SOURCE-d78-188.json").read_text())
    require(set(source["files"]) == set(parent["files"]) and source["changed_files"] == ["hashline/src/private_block/run.rs", "hashline/src/private_block/token_io/run.rs", "hashline/src/private_block/token_io/tests.rs"], "compact candidate file scope")
    for name, expected in source["files"].items():
        path = HERE / source["source_root"] / name
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected["bytes"] and sha(path) == expected["sha256"], "compact candidate source: " + name)
        if name not in source["changed_files"]:
            require(expected == parent["files"][name], "compact source outside reviewed test deltas changed")
    audit = json.loads((HERE / "D78_COMPACT_TOKEN_PREPARATION_307.json").read_text())
    for name, expected in audit["pins"].items():
        require(sha(HERE / name) == expected, "compact exact-delta audit pin")


def commands():
    cargo = ["cargo", "test", "--release", "--locked", "--offline", "--lib", "--no-run", "--message-format=json",
             "--manifest-path", str(HERE / "source-d78-306/hashline/Cargo.toml"), "--target-dir", str(OUT / "target")]
    rows = [("build", "build", 5.6, 9.0, 1200, cargo)]
    for case, need, cap, maximum in (("metadata", 0.8, 1.5, 120), ("outer-produce", 2.0, 4.0, 600),
                                    ("outer-fresh", 1.5, 3.0, 600), ("scaled-produce", 2.0, 4.0, 600),
                                    ("scaled-fresh", 1.5, 3.0, 600), ("audit", 1.0, 2.0, 240)):
        rows.append((case, "cpu", need, cap, maximum, [sys.executable, "-B", "-O", str(HERE / "run_compact_leaf330.py"), "--case", case]))
    return rows


def prepare():
    require(not OUT.exists() and not SPEC.exists(), "new compact batch paths exist")
    OUT.mkdir()
    pins = {}

    def pin(path, expected=None):
        require(path.is_file() and not path.is_symlink(), "compact regular input")
        actual = sha(path)
        require(expected is None or expected == actual, "compact expected input pin")
        pins[str(path.relative_to(HERE) if path.is_relative_to(HERE) else path)] = actual

    pin(SOURCE)
    source = json.loads(SOURCE.read_text())
    pin(HERE / "SOURCE-d78-188.json", source["parent_sha256"])
    pin(ROOT / "scripts/zk60_resource_guard.py", GUARD_SHA)
    pin(HERE / "guard_gap_exec.py", GAP_SHA)
    for name in ("D78_INDEPENDENT_INTEGRATION_REVIEW_295.json", "D78_COMPACT_TOKEN_PREPARATION_307.json", "D78_COMPACT_PUBLIC_RECIPE_PREPARATION_311.json", "D78_COMPACT_SCHEDULE_PREPARATION_312.json", "D78_COMPACT_PREPARATION_PACKAGE_315.json"):
        pin(HERE / name)
    for name in ("D78_BLAKE3_PRIMITIVE_183.json", "d78-blake3-probe183/worker"):
        pin(HERE / name)
    for path in sorted((HERE / "d78-compact-token-initial316-1").iterdir()):
        require(path.is_file(), "initial compact preparation must contain only preserved files")
        pin(path)
    pending = [Path(__file__).resolve(), HERE / "run_compact_leaf330.py", HERE / "prepare_compact_token306.py"]
    visited = set()
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        pin(path)
        for node in ast.walk(ast.parse(path.read_text())):
            names = ([node.module] if isinstance(node, ast.ImportFrom) and node.module else
                     [alias.name for alias in node.names] if isinstance(node, ast.Import) else [])
            for name in names:
                local = HERE / (name.split(".")[0] + ".py")
                if local.is_file():
                    pending.append(local)
    spec = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": "FIXED_COMPLETE_COMPACT_TOKEN_BATCH_PREPARED_UNLAUNCHED",
            "source_manifest": SOURCE.name, "commands": commands(), "pins": pins,
            "stages": [row[0] for row in commands()], "quiet_gap_seconds_inside_heavy_lock": 10,
            "guard_wait_seconds": 7200, "disk_floor_gib": 4,
            "scope": "Seven fixed guarded leaves:full306CPU-onlybuild,exactmetadataunit,outerproducer/freshverifier,scaledproducer/freshverifier,publicartifact/sourcepreimageaudit. Test-onlyRaggedT32/d384/F3584,3groups/G19,2blocks;not production registration. No private/owner/witness/matrix file retention. Fresh owned public receipt roots under fixed316directory. Build5.6/9GiB from previousfullnativebuild declaration;producer2/4GiB,fresh1.5/3GiB,metadata0.8/1.5GiB,audit1/2GiB. Runtime caps include margin over historical190raggedblock0.47GiB but new complete capture peak remains unmeasured. Commonguard/locks/10sgaps,oneCargojob/Rayon/OMP/OpenBLASthread,328coordinator launch-time poll policy,offline/locked. Prepared only while original297/303wait;run refuses until both original controllers are terminal. Independent full CFS/M/PCS/wire replay and S25/formal/privacy remain open."}
    verify(spec)
    write_new(SPEC, spec)
    print(json.dumps({"status": spec["status"], "pins": len(pins), "stages": spec["stages"], "host_requests": 0}))


def run():
    # Preparation is allowed while prior work waits. Execution is not:the
    # coordinator asked us to retain those two original launches and avoid
    # another queued worker until the current validation window closes.
    for folder in ("d78-native-private297", "d78-native-admission303"):
        attempts = sorted((HERE / folder).glob("attempt-*"))
        require(attempts and (attempts[-1] / "terminal.json").is_file(), "prior native controller is still pending;observe its original handle")
    require(shutil.disk_usage(HERE).free >= 4 * 1024**3, "compact batch disk floor4GiB")
    raw = SPEC.read_bytes()
    spec = json.loads(raw)
    verify(spec)
    require(spec["commands"] == [list(row) for row in commands()], "fixed compact commands changed")
    attempts = sorted(OUT.glob("attempt-*"))
    if attempts:
        require((attempts[-1] / "terminal.json").is_file(), "prior compact batch still live;observe original handle")
    attempt = OUT / ("attempt-" + str(len(attempts)).zfill(3))
    attempt.mkdir()
    write_new(attempt / "launch.json", {"pid": os.getpid(), "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "spec_sha256": hashlib.sha256(raw).hexdigest()})
    env = {key: value for key, value in os.environ.items() if not key.startswith("HL_") and key not in ("RUSTFLAGS", "CARGO_TARGET_DIR", "PYTHONOPTIMIZE")}
    env.pop("ZK60_GUARD_POLL_SECS", None)
    env.update(RAYON_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", CARGO_BUILD_JOBS="1", HL_GPU="0")
    exit_code = 1
    try:
        for label, cls, need, cap, maximum, command in commands():
            verify(spec)
            require(SPEC.read_bytes() == raw, "compact spec changed")
            success = OUT / (label + ".guard.json")
            if success.exists():
                row = json.loads(success.read_text())
                require(row["exit"] == row["child_rc"] == 0 and not row["guard_killed"], "prior compact stage not successful")
                if label == "build":
                    require(sha(OUT / "hashline") == json.loads((OUT / "binary.json").read_text())["sha256"], "prior compact build changed")
                continue
            result_path = attempt / (label + ".guard.json")
            guard = [sys.executable, str(ROOT / "scripts/zk60_resource_guard.py"), "run", "--class", cls,
                     "--label", "sol-d78-compact-token329-" + label, "--need-gib", str(need), "--cap-gib", str(cap),
                     "--wait-secs", "7200", "--max-secs", str(maximum), "--log", str(attempt / (label + ".log")),
                     "--done", str(attempt / (label + ".done")), "--result-json", str(result_path), "--",
                     sys.executable, str(HERE / "guard_gap_exec.py"), *command]
            with (attempt / (label + ".guard.out")).open("x") as stream:
                leaf_env, policy = guard_environment(env)
                write_new(attempt / (label + ".poll-policy.json"), policy)
                child = subprocess.Popen(guard, cwd=ROOT, env=leaf_env, stdout=stream, stderr=subprocess.STDOUT)
                write_new(attempt / (label + ".live.json"), {"guard_pid": child.pid, "stage": label})
                rc = child.wait()
            row = json.loads(result_path.read_text())
            require(rc == row["exit"] == row["child_rc"] == 0 and not row["guard_killed"] and not row.get("stragglers_killed"), "compact guarded stage failed: " + label + ": " + json.dumps(row))
            if label == "build":
                executables = []
                for line in (attempt / "build.log").read_text().splitlines():
                    try:
                        item = json.loads(line)
                    except json.JSONDecodeError:
                        continue
                    if item.get("reason") == "compiler-artifact" and item.get("target", {}).get("name") == "hashline" and item.get("profile", {}).get("test") is True and item.get("executable"):
                        executables.append(Path(item["executable"]))
                require(len(executables) == 1 and executables[0].is_relative_to(OUT / "target"), "compact test binary artifact")
                with executables[0].open("rb") as src, (OUT / "hashline").open("xb") as dst:
                    shutil.copyfileobj(src, dst)
                (OUT / "hashline").chmod(0o755)
                write_new(OUT / "binary.json", {"sha256": sha(OUT / "hashline"), "source_sha256": sha(SOURCE), "guard_run_id": row["run_id"], "artifact": str(executables[0])})
            write_new(success, row)
            print(json.dumps({"stage": label, "terminal": 0, "guard_run_id": row["run_id"]}), flush=True)
        exit_code = 0
    finally:
        write_new(attempt / "terminal.json", {"exit": exit_code, "utc": datetime.datetime.now(datetime.timezone.utc).isoformat()})
    print(json.dumps({"status": "FIXED_COMPLETE_COMPACT_TOKEN_BATCH_TERMINAL_PASS", "attempt": attempt.name}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--prepare", action="store_true")
    modes.add_argument("--run", action="store_true")
    args = parser.parse_args()
    prepare() if args.prepare else run()
