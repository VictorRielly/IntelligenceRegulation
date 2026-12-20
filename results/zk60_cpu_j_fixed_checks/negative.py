#!/usr/bin/env python3
"""Check that changed checking loops cannot reuse the positive refinement proof."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

record, positive = map(Path, sys.argv[1:])
controls = [
    ("path-comparison", "if paths[i] != depth", "if paths[i] == depth", "private theorem paths_from", "theorem paths_run"),
    ("digest-bound", "while i < 32 && equal", "while i < 31 && equal", "private theorem digest_from", "theorem digest_run"),
]
for name, old, new, start, end in controls:
    work = positive / name
    shutil.copytree(record / "rust", work / "rust")
    (work / "extracted").mkdir()
    (work / "lean" / "BlockFixedChecks").mkdir(parents=True)
    source = work / "rust" / "src" / "lib.rs"
    text = source.read_text()
    if text.count(old) != 1:
        raise SystemExit(f"{name}: expected exactly one mutation site")
    source.write_text(text.replace(old, new))
    env = dict(os.environ)
    env["LEAN_PATH"] = str(work / "lean") + ":" + env["LEAN_PATH"]
    with (work / "extract.log").open("w") as log:
        for command in [
            ["charon", "cargo", "--preset=aeneas", "--start-from", "crate::entry", "--start-from", "crate::finish", "--start-from", "crate::functional_count", "--dest-file", str(work / "extracted" / "BlockFixedChecks.llbc"), "--", "--lib", "--offline", "--locked"],
            ["aeneas", "-backend", "lean", "-split-files", "-no-progress-bar", "-dest", str(work / "extracted"), str(work / "extracted" / "BlockFixedChecks.llbc")],
        ]:
            subprocess.run(command, cwd=work / "rust", env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=60)
        for module in ["Types", "Funs"]:
            target = work / "lean" / "BlockFixedChecks" / f"{module}.lean"
            shutil.copy(work / "extracted" / f"{module}.lean", target)
            subprocess.run(["lean", "-o", str(target.with_suffix(".olean")), str(target)], cwd=work / "lean", env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=60)
    proof = record / "lean" / "FixedNative.lean"
    shutil.copy(proof, work / "lean" / proof.name)
    with (work / "proof.log").open("w") as log:
        run = subprocess.run(["lean", proof.name], cwd=work / "lean", env=env, stdout=log, stderr=subprocess.STDOUT, timeout=90)
    lines = proof.read_text().splitlines()
    lo = next(i for i, line in enumerate(lines, 1) if line.startswith(start))
    hi = next(i for i, line in enumerate(lines, 1) if line.startswith(end))
    output = (work / "proof.log").read_text()
    errors = [int(n) for n in re.findall(r"^FixedNative\.lean:(\d+):\d+: error", output, re.M)]
    if run.returncode == 0 or not any(lo <= n < hi for n in errors):
        raise SystemExit(f"{name}: did not fail the intended loop proof")
    if re.search(r"maximum recursion|maximum number of heartbeats|out of memory|interrupted", output, re.I):
        raise SystemExit(f"{name}: a resource failure is not a rejected proof")
    print(f"CONTROL {name}: intended loop proof rejected")
