#!/usr/bin/env python3
"""One fixed guarded identity recovery;reuse actual qualified356worker.

Only376's native synthetic tied-Shield model fields differ. No compilation,
admission, full-suite or proof rerun. Preserve359/368/373 failed terminals.
"""
import argparse
import ast
import datetime
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from d78_public_transcript186 import require
from guard_launch_policy328 import guard_environment
from run_compact_batch329 import HERE, ROOT, GUARD_SHA, GAP_SHA, sha, write_new

OUT = HERE / "d78-large-identity-recovery383"
SPEC = HERE / "D78_LARGE_IDENTITY_RECOVERY_383_SPEC.json"


def command():
    return [sys.executable, "-B", "-O", str(HERE / "check_large_identity382.py")]


def prerequisites():
    for folder, expected in (("d78-correction-bundle368", 1), ("d78-large-identity359", 1), ("d78-census-validation365", 0), ("d78-native-admission346", 0)):
        require(json.loads((HERE / folder / "attempt-000/terminal.json").read_text())["exit"] == expected, "actual original controller prerequisite: " + folder)
    require(json.loads((HERE / "d78-postrun-seal373/terminal.json").read_text())["exit"] == 1, "preserve withheld370 seal")
    require(json.loads((HERE / "d78-large-identity-recovery378/attempt-000/terminal.json").read_text())["exit"] == 1, "preserve original378 packaging failure")
    require(json.loads((HERE / "d78-identity-finisher381/terminal.json").read_text())["exit"] == 1, "preserve withheld380seal")
    require(not (HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_380.json").exists(), "old378combined seal remains withheld")
    require(not (HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_370.json").exists(), "old17leafsuccess must remain withheld")
    for label in ("build", "primitive"):
        row = json.loads((HERE / "d78-large-identity359" / (label + ".guard.json")).read_text())
        require(row["exit"] == row["child_rc"] == 0 and not row["guard_killed"] and not row.get("stragglers_killed"), "qualified reused worker prerequisite")
    failure = json.loads((HERE / "d78-large-identity359/attempt-000/identities.guard.json").read_text())
    require(failure["exit"] == failure["child_rc"] == 1 and not failure["guard_killed"] and not failure.get("stragglers_killed"), "preserve actual identity semantic failure")


def verify(spec):
    prerequisites()
    for name, expected in spec["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "fixed identity recovery input changed: " + name)
    require(spec["command"] == command() and spec["limits"] == {"class": "cpu", "need_gib": 0.5, "cap_gib": 1.5, "max_seconds": 240}, "fixed one-leaf command and limits")
    require(sha(ROOT / "scripts/zk60_resource_guard.py") == GUARD_SHA and sha(HERE / "guard_gap_exec.py") == GAP_SHA, "unchanged common guard/gap")


def prepare():
    require(not OUT.exists() and not SPEC.exists(), "new identity recovery paths exist")
    prerequisites()
    pins = {}

    def pin(path, expected=None):
        require(path.is_file() and not path.is_symlink(), "regular recovery input")
        actual = sha(path)
        require(expected is None or expected == actual, "recovery preparation pin changed")
        name = str(path.relative_to(HERE) if path.is_relative_to(HERE) else path)
        require(name not in pins or pins[name] == actual, "conflicting recovery pin")
        pins[name] = actual

    for filename in ("D78_IDENTITY_PACKAGING_DIAGNOSTIC_384.json", "D78_SYNTHETIC_TIED_IDENTITY_PREPARATION_377.json", "D78_COMPACT_CRITICAL_INTEGRATION_375.json", "D78_ACTUAL_COMPACT_M_RANK_374.json", "d78-large-identity359/build.qualification.json", "d78-large-identity359/primitive.qualification.json"):
        path = HERE / filename
        pin(path)
        for name, expected in json.loads(path.read_text())["pins"].items():
            pin(Path(name) if Path(name).is_absolute() else HERE / name, expected)
    require(json.loads((HERE / "D78_SYNTHETIC_TIED_IDENTITY_PREPARATION_377.json").read_text())["status"] == "EXACT_NATIVE_SYNTHETIC_SHIELD_TIED_RECORD_PREPARATION_PASS", "source-derived tied correction preparation required")
    pending, modules = [Path(__file__).resolve(), HERE / "check_large_identity382.py"], set()
    while pending:
        path = pending.pop()
        if path in modules:
            continue
        modules.add(path)
        pin(path)
        tree = ast.parse(path.read_text())
        if path.name in (Path(__file__).name, "check_large_identity382.py"):
            require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "optimized recovery checks cannot use assert")
        for node in ast.walk(tree):
            names = [node.module] if isinstance(node, ast.ImportFrom) and node.module else [a.name for a in node.names] if isinstance(node, ast.Import) else []
            for name in names:
                local = HERE / (name.split('.')[0] + '.py')
                if local.is_file():
                    pending.append(local)
    spec = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "status": "FIXED_SINGLE_LEAF_SYNTHETIC_TIED_SHIELD_IDENTITY_RECOVERY_PREPARED_UNLAUNCHED",
            "command": command(), "limits": {"class": "cpu", "need_gib": 0.5, "cap_gib": 1.5, "max_seconds": 240},
            "guarded_leaves": 1, "local_python_modules_pinned": len(modules),
            "scope": "One corrected guardedCPU identity leaf only after original378packaging failure:382references original359primitive report/guard explicitly and checkpoints public model/blockdigests before packaging. Arithmetic/nativecomparison gates unchanged. reuse byte-exact356worker already built/qualified by359,retain all354row-streamed block preimages/355word-tableSHA256predictions/12actual346casecomparisons.376adds only native fallback constructor's5fixed synthetic Shield tied fields in canonical position;Rung/Llama encodings unchanged.377checks source/frames/8refusals. Reconstruct all3blockBLAKE3/modelIDs and compare all12actualcases. No compiler,Cargo,fullsuite,admission,proof orprimitivequalification rerun. Preserve failed359/368/373andwithheld370;375critical14leafseal and374actualM-rank remain distinct. Commonunchangedguard/locks/HOLD/10sgap/fresh328defaultpolicy;CPU0.5/1.5GiB240s;one thread,8GiBdiskfloor,oneattempt/noarbitrarypayload. Synthetic tied hash bytes are test-constructor metadata,not externalembedding/checkpoint authentication. P1privacy/formal/trained8B/adoption/freeze stayopen.",
            "pins": pins}
    verify(spec)
    OUT.mkdir()
    write_new(SPEC, spec)
    print(json.dumps({"status": spec["status"], "pins": len(pins), "guarded_leaves": 1, "new_native_work_started": False}))


def run():
    raw = SPEC.read_bytes()
    spec = json.loads(raw)
    verify(spec)
    require(not list(OUT.glob("attempt-*")), "recovery already launched; observe original handle")
    require(shutil.disk_usage(HERE).free >= 8 * 1024**3, "recovery disk floor8GiB")
    attempt = OUT / "attempt-000"
    attempt.mkdir()
    write_new(attempt / "launch.json", {"pid": os.getpid(), "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "spec_sha256": sha(SPEC)})
    env = {key: value for key, value in os.environ.items() if not key.startswith("HL_") and key not in ("RUSTFLAGS", "CARGO_TARGET_DIR", "PYTHONOPTIMIZE", "ZK60_GUARD_POLL_SECS")}
    env.update(HL_GPU="0", HL_GPU_REQUIRED="0", RAYON_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", CARGO_BUILD_JOBS="1")
    exit_code = 1
    try:
        leaf_env, policy = guard_environment(env)
        write_new(attempt / "identities.poll-policy.json", policy)
        argv = [sys.executable, str(ROOT / "scripts/zk60_resource_guard.py"), "run", "--class", "cpu", "--label", "sol-d78-tied-identity383",
                "--need-gib", "0.5", "--cap-gib", "1.5", "--wait-secs", "7200", "--max-secs", "240", "--log", str(attempt / "identities.log"),
                "--done", str(attempt / "identities.done"), "--result-json", str(attempt / "identities.guard.json"), "--", sys.executable, str(HERE / "guard_gap_exec.py"), *command()]
        with (attempt / "identities.guard.out").open("x") as stream:
            child = subprocess.Popen(argv, cwd=ROOT, env=leaf_env, stdout=stream, stderr=subprocess.STDOUT)
            write_new(attempt / "identities.live.json", {"guard_pid": child.pid})
            rc = child.wait()
        row = json.loads((attempt / "identities.guard.json").read_text())
        require(rc == row["exit"] == row["child_rc"] == 0 and not row["guard_killed"] and not row.get("stragglers_killed"), "identity recovery failed; preserve original diagnostics")
        write_new(OUT / "identities.guard.json", row)
        result = json.loads((OUT / "identities.qualification.json").read_text())
        require(result["status"] == "ALL_THREE_EXACT_NATIVE301_IDENTITIES_PASS_WITH_SYNTHETIC_SHIELD_TIED_RECORD" and result["native_cases_compared"] == 12, "complete actual recovered identity coverage")
        require(SPEC.read_bytes() == raw, "fixed recovery scope changed")
        exit_code = 0
    finally:
        write_new(attempt / "terminal.json", {"exit": exit_code, "utc": datetime.datetime.now(datetime.timezone.utc).isoformat()})
    print(json.dumps({"status": "FIXED_NATIVE_SYNTHETIC_TIED_IDENTITY_RECOVERY_TERMINAL_PASS", "guard_run_id": row["run_id"]}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--prepare", action="store_true")
    modes.add_argument("--run", action="store_true")
    args = parser.parse_args()
    prepare() if args.prepare else run()
