#!/usr/bin/env python3
"""Check that each changed Rust slice fails its named Lean proof."""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

record, positive = map(Path, sys.argv[1:])
controls = (
    ("mask-attached-to-wrong-root",
     'b"b6b-source-fold-mask", &h_root',
     'b"b6b-source-fold-mask", &a_root', "TowerFoldStart", "theorem start_refines"),
    ("linear-term-subtracts-constant-once",
     "let linear = target.sub(constant.double()).sub(quadratic);",
     "let linear = target.sub(constant).sub(quadratic);", "TowerFoldRound", "theorem advance_refines"),
)
for name, original, changed, module, theorem in controls:
    work = positive / name
    rust = work / "rust"
    lean = work / "lean"
    generated = work / "extracted"
    shutil.copytree(positive / "rust", rust, ignore=shutil.ignore_patterns("target"))
    shutil.copytree(positive / "lean", lean)
    source = rust / "src/first_fold.rs"
    text = source.read_text()
    if text.count(original) != 1:
        raise SystemExit(f"{name}: expected one Rust source site")
    source.write_text(text.replace(original, changed))
    env = dict(os.environ, LEAN_PATH=str(lean) + ":" + os.environ["LEAN_PATH"])
    with (work / "extraction.log").open("w") as log:
        subprocess.run(["/bin/bash", str(record / "extract.sh"), str(rust), str(generated)],
                       stdout=log, stderr=subprocess.STDOUT, env=env, check=True, timeout=75)
        for helper in ("Types", "Funs"):
            module_path = Path("SlotIrEval") / f"{helper}.lean"
            shutil.copy2(generated / module_path.name, lean / module_path)
        for helper in ("Types", "FunsExternal", "Funs"):
            module_path = Path("SlotIrEval") / f"{helper}.lean"
            subprocess.run(["lean", "-o", str(module_path.with_suffix(".olean")), str(module_path)],
                           cwd=lean, stdout=log, stderr=subprocess.STDOUT, env=env, check=True, timeout=60)
    proof = lean / f"{module}.lean"
    lines = proof.read_text().splitlines()
    first = next(i for i, line in enumerate(lines, 1) if line.startswith(theorem + " "))
    last = next(i for i, line in enumerate(lines, 1) if i > first and
                line.startswith(("private theorem ", "theorem ", "end TowerFold")))
    with (work / "refusal.log").open("w") as log:
        run = subprocess.run(["lean", proof.name], cwd=lean, env=env, stdout=log,
                             stderr=subprocess.STDOUT, timeout=75)
    evidence = (work / "refusal.log").read_text()
    errors = [int(n) for n in re.findall(rf"^{module}\.lean:(\d+):\d+: error", evidence, re.M)]
    if run.returncode != 1 or not any(first <= n < last for n in errors):
        raise SystemExit(f"{name}: expected the named correspondence proof to fail")
    if re.search(r"maximum recursion|heartbeats|deterministic timeout|out of memory|interrupted", evidence, re.I):
        raise SystemExit(f"{name}: expected a proof failure with resources available")
    print(f"Rejected {name} in {theorem.split()[-1]}")
