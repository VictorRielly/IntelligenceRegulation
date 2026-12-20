#!/usr/bin/env python3
"""Keep failed source-control diagnostics separate from positive proof reports."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

record, positive = map(Path, sys.argv[1:])
controls = [
    ("zero-refusal", "x.pow(P - 2)", "x.inv()", "MaskDirectField", "theorem inv_total_refines", "@[simp] theorem word_one"),
    ("reused-weight", "weights[i]", "weights[0]", "MaskDirectDot", "theorem dot_b_refines", "end SlotVerify.MaskDirect"),
]
for name, old, new, target, start, end in controls:
    work = positive / name
    (work / "rust").mkdir(parents=True)
    for file in ["Cargo.toml", "Cargo.lock"]:
        shutil.copy(positive / "rust" / file, work / "rust" / file)
    shutil.copytree(positive / "rust" / "src", work / "rust" / "src")
    (work / "extracted").mkdir()
    (work / "lean" / "SlotIrEval").mkdir(parents=True)
    source = work / "rust" / "src" / "mask_direct.rs"
    text = source.read_text()
    if text.count(old) != 1:
        raise SystemExit(f"{name}: expected exactly one mutation site")
    source.write_text(text.replace(old, new))
    env = dict(os.environ)
    env["LEAN_PATH"] = str(work / "lean") + ":" + env["LEAN_PATH"]
    with (work / "extract.log").open("w") as log:
        for command in [
            ["charon", "cargo", "--preset=aeneas", "--start-from", "crate::slot_step::step", "--start-from", "crate::routed_step::step", "--start-from", "crate::header", "--start-from", "crate::position", "--start-from", "crate::opening_indices", "--start-from", "crate::mask_weights", "--start-from", "crate::mask_prefix", "--start-from", "crate::mask_direct", "--start-from", "crate::mask_eval", "--dest-file", str(work / "extracted" / "SlotIrEval.llbc"), "--", "--lib", "--offline", "--locked"],
            ["aeneas", "-backend", "lean", "-split-files", "-no-progress-bar", "-dest", str(work / "extracted"), str(work / "extracted" / "SlotIrEval.llbc")],
        ]:
            subprocess.run(command, cwd=work / "rust", env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=60)
        for module in ["Types", "Funs"]:
            destination = work / "lean" / "SlotIrEval" / f"{module}.lean"
            shutil.copy(work / "extracted" / f"{module}.lean", destination)
            subprocess.run(["lean", "-o", str(destination.with_suffix(".olean")), str(destination)], cwd=work / "lean", env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=60)
        for module in (record / "proof-modules.txt").read_text().splitlines():
            if module == target:
                break
            destination = work / "lean" / (module + ".lean")
            shutil.copy(positive / "lean" / (module + ".lean"), destination)
            subprocess.run(["lean", "-o", str(destination.with_suffix(".olean")), str(destination)], cwd=work / "lean", env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=60)
    proof = record / "lean" / (target + ".lean")
    shutil.copy(proof, work / "lean" / proof.name)
    with (work / "proof.log").open("w") as log:
        run = subprocess.run(["lean", proof.name], cwd=work / "lean", env=env, stdout=log, stderr=subprocess.STDOUT, timeout=90)
    lines = proof.read_text().splitlines()
    lo = next(i for i, line in enumerate(lines, 1) if line.startswith(start))
    hi = next(i for i, line in enumerate(lines, 1) if line.startswith(end))
    output = (work / "proof.log").read_text()
    errors = [int(n) for n in re.findall(r"^" + target + r"\.lean:(\d+):\d+: error", output, re.M)]
    if run.returncode == 0 or not any(lo <= n < hi for n in errors):
        raise SystemExit(f"{name}: did not fail the intended direct-evaluation proof")
    if re.search(r"maximum recursion|maximum number of heartbeats|deterministic timeout|out of memory|interrupted|timed out", output, re.I):
        raise SystemExit(f"{name}: a resource failure is not a rejected proof")
    print(f"CONTROL {name}: intended direct-evaluation proof rejected")
