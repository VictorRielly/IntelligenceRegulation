#!/usr/bin/env python3
"""Check the named theorem rejects each altered Rust source."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

record, positive = map(Path, sys.argv[1:])
controls = [
    ("repeat-root", "envelope.rs", "Ok((a_root, h_root, mask_root))", "Ok((a_root, h_root, h_root))",
     "FrameFront", "native_frame_roots"),
    ("wrong-expansion-root", "body.rs", "layout.mask_rows, &mask_root, expander)?",
     "layout.mask_rows, &h_root, expander)?", "FrameDecode", "native_decodes_frame"),
]
for name, file, original, changed, module, theorem in controls:
    work = positive / name
    rust = work / "rust"
    lean = work / "lean"
    shutil.copytree(positive / "rust", rust, ignore=shutil.ignore_patterns("target"))
    shutil.copytree(positive / "lean", lean)
    source = rust / "src" / file
    text = source.read_text()
    if text.count(original) != 1:
        raise SystemExit(f"{name}: expected one source site")
    source.write_text(text.replace(original, changed))
    env = dict(os.environ, LEAN_PATH=str(lean) + ":" + os.environ["LEAN_PATH"])
    generated = work / "extracted"
    with (work / "extraction.log").open("w") as log:
        subprocess.run(["/bin/bash", str(record / "extract.sh"), str(rust), str(generated)],
                       stdout=log, stderr=subprocess.STDOUT, env=env, check=True, timeout=75)
        for changed_module in ("Types", "Funs"):
            path = Path("WireFieldReader") / (changed_module + ".lean")
            shutil.copy2(generated / path.name, lean / path)
            subprocess.run(["lean", "-o", str(path.with_suffix(".olean")), str(path)], cwd=lean,
                           stdout=log, stderr=subprocess.STDOUT, env=env, check=True, timeout=60)

    target = lean / (module + ".lean")
    lines = target.read_text().splitlines()
    first = next(i for i, line in enumerate(lines, 1) if line.startswith(f"theorem {theorem} "))
    last = next(i for i, line in enumerate(lines, 1) if i > first and
                line.startswith(("theorem ", "def ", "end JointFrame")))
    with (work / "refusal.log").open("w") as log:
        run = subprocess.run(["lean", target.name], cwd=lean, env=env, stdout=log,
                             stderr=subprocess.STDOUT, timeout=75)
    evidence = (work / "refusal.log").read_text()
    errors = [int(n) for n in re.findall(rf"^{module}\.lean:(\d+):\d+: error:", evidence, re.M)]
    if run.returncode != 1 or not any(first <= n < last for n in errors):
        raise SystemExit(f"{name}: expected the named correspondence theorem to fail")
    if re.search(r"maximum recursion|heartbeats|out of memory|interrupted", evidence, re.I):
        raise SystemExit(f"{name}: expected a proof failure with resources available")
    print(f"Rejected {name} in {theorem}")
