#!/usr/bin/env python3
"""One fixed17-leaf scope:363full census/proofs,then large fixture identities.

Parent holds no resource lock. Children own all guarded leaves and stop on
the first failure. No arbitrary command/source/limit arguments are accepted.
"""
import argparse
import ast
import datetime
import json
import os
from pathlib import Path
import subprocess
import sys

import run_census_validation365 as census
import run_large_identity359 as identity
from d78_public_transcript186 import require
from run_compact_batch329 import HERE, ROOT, sha, write_new

OUT = HERE / "d78-correction-bundle368"
SPEC = HERE / "D78_CORRECTION_BUNDLE_368_SPEC.json"


def commands():
    return [("census-proof365", [sys.executable, "-B", "-O", str(HERE / "run_census_validation365.py"), "--run"]),
            ("large-identity359", [sys.executable, "-B", "-O", str(HERE / "run_large_identity359.py"), "--run"])]


def verify(spec):
    for name, expected in spec["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "fixed correction bundle input changed: " + name)
    require(spec["commands"] == [list(row) for row in commands()], "fixed correction child commands")
    census.verify(json.loads(census.SPEC.read_text()))
    identity.verify(json.loads(identity.SPEC.read_text()))


def prepare():
    require(not OUT.exists() and not SPEC.exists(), "new correction bundle paths exist")
    pins = {}

    def pin(path, expected=None):
        require(path.is_file() and not path.is_symlink(), "regular correction bundle input")
        actual = sha(path)
        require(expected is None or expected == actual, "correction bundle expected input hash")
        name = str(path.relative_to(HERE) if path.is_relative_to(HERE) else path)
        require(name not in pins or pins[name] == actual, "correction bundle conflicting input")
        pins[name] = actual

    for path in (census.SPEC, identity.SPEC, HERE / "D78_CENSUS_FAILURE_DIAGNOSTIC_364.json", HERE / "D78_LARGE_IDENTITY_PREPARATION_360.json"):
        pin(path)
        for name, expected in json.loads(path.read_text())["pins"].items():
            pin(Path(name) if Path(name).is_absolute() else HERE / name, expected)
    for folder, exit_code in (("d78-validation-bundle347", 1), ("d78-census-validation349", 1), ("d78-native-admission346", 0)):
        path = HERE / folder / "attempt-000/terminal.json"
        require(json.loads(path.read_text())["exit"] == exit_code, "original fixed pipeline terminal prerequisite")
        pin(path)
    pending, visited = [Path(__file__).resolve(), HERE / "run_compact_leaf366.py", HERE / "run_compact_replay_leaf367.py"], set()
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        pin(path)
        for node in ast.walk(ast.parse(path.read_text())):
            imports = [node.module] if isinstance(node, ast.ImportFrom) and node.module else [a.name for a in node.names] if isinstance(node, ast.Import) else []
            for name in imports:
                local = HERE / (name.split(".")[0] + ".py")
                if local.is_file():
                    pending.append(local)
    require(len(census.commands()) == 14 and len(identity.commands()) == 3, "complete corrected17-leaf scope")
    spec = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": "COMPLETE_FIXED_S33_CENSUS_PROOF_AND_LARGE_IDENTITY_CORRECTION_PREPARED_UNLAUNCHED",
            "commands": [list(row) for row in commands()], "guarded_leaves": 17,
            "scope": "One17-leaf host scope after original347/349terminal1and346terminal0. First365runs14guardedleaves on363:CPUfeaturecheck/Metalbuild/focusedS24H4,S25W2/W7,S33ASCIIpremise/fullregisterednonignoredsuite/4compactproducer-fresh/artifact/2independent319replays usingONEcopied363binary.363changesonlyS33testbuiltlist toinclude existingtypedexplicitcompactID;rawscanner/exactregistryequality/ASCII/lengthrulesandproductionregistriesunchanged.364preservesactual3491011pass/4fail/177ignored,onlynewS33enumerationfailure,and5successfulprefixguards;all3baselinepaniclocationsunchanged. Correctedfullsuite mustreturn1012/3samebaselinepanics/177,notgreen. Then359runs3fixedguardedleaves:cachedsame-libraryBLAKE3worker356only128to256MiBbound/primitiveKAT-XOF-large-stream-framingcontrols/354independentblock-modelhashesagainst12actual346cases. Existing183/184workerandalloldsource/evidenceunchanged. MaxRAMcap20GiBfullGPUclass;build9GiB;otherCPUcaps1-9GiB;8GiBdiskfloorfor365. Commonunchangedguard/locks/HOLD/10sgaps/fresh328defaultpolicy,offline-lockedCargo,oneCPUthreadexceptfullsuite8testthreads/Rayon2. Parentholdsnoguard. Stopfirstfailure,preserveoriginalhandles,noarbitrarypayload/no per-leafapproval. Publicreceipts/metadataonly,no rawmatrix/owner/witness persistence. No mainnative/formal/Git/security/app/profile/adoption/P1privacy/checkpoint/actualtrained8B/freezeacceptance.", "pins": pins}
    verify(spec)
    OUT.mkdir()
    write_new(SPEC, spec)
    print(json.dumps({"status": spec["status"], "pins": len(pins), "guarded_leaves": 17, "new_host_requests": 0}))


def run():
    raw = SPEC.read_bytes()
    spec = json.loads(raw)
    verify(spec)
    require(not list(OUT.glob("attempt-*")), "correction bundle already launched;observe original handle")
    attempt = OUT / "attempt-000"
    attempt.mkdir()
    write_new(attempt / "launch.json", {"pid": os.getpid(), "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "spec_sha256": sha(SPEC)})
    env = {key: value for key, value in os.environ.items() if not key.startswith("HL_") and key not in ("PYTHONOPTIMIZE", "CARGO_TARGET_DIR", "RUSTFLAGS")}
    exit_code = 1
    try:
        for label, command in commands():
            verify(spec)
            require(SPEC.read_bytes() == raw, "fixed correction spec changed")
            with (attempt / (label + ".controller.log")).open("x") as stream:
                child = subprocess.Popen(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
                write_new(attempt / (label + ".live.json"), {"controller_pid": child.pid, "stage": label})
                rc = child.wait()
            child_out = census.OUT if label == "census-proof365" else identity.OUT
            terminals = sorted(child_out.glob("attempt-*/terminal.json"))
            require(rc == 0 and terminals and json.loads(terminals[-1].read_text())["exit"] == 0, "correction child failed: " + label + ";preserve its original diagnostics")
            print(json.dumps({"stage": label, "terminal": 0}), flush=True)
        exit_code = 0
    finally:
        write_new(attempt / "terminal.json", {"exit": exit_code, "utc": datetime.datetime.now(datetime.timezone.utc).isoformat()})
    print(json.dumps({"status": "CORRECTED_CENSUS_PROOFS_AND_LARGE_IDENTITY_VALIDATION_TERMINAL_PASS", "guarded_leaves": 17}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--prepare", action="store_true")
    modes.add_argument("--run", action="store_true")
    args = parser.parse_args()
    prepare() if args.prepare else run()
