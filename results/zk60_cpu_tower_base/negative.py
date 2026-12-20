#!/usr/bin/env python3
"""Re-extract two deliberately changed functions and require the intended proof failures."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

record, positive = map(Path, sys.argv[1:])
controls = [
    ("start-root-label", "base_check", 'tr.absorb(hash, b"b6b-base-data-root", root);',
     'tr.absorb(hash, b"b6b-base-independent-mask-root", root);',
     "TowerBaseStart", "theorem start_normalized", "end SlotVerify.TowerBase"),
    ("ending-transcript", "base_check", "    Ok(tr)\n}",
     "    Ok(Transcript { state: batch.transcript.state, counter: batch.transcript.counter, key: batch.transcript.key })\n}",
     "TowerBaseVerifyControl", "theorem verify_normalized", "end SlotVerify.TowerBase"),
]


def dependencies(target):
    seen, order = set(), []
    def visit(module):
        if module in seen:
            return
        source = positive / "lean" / (module.replace(".", "/") + ".lean")
        if not source.is_file():
            return
        seen.add(module)
        for line in source.read_text().splitlines():
            if line.startswith("import ") or line.startswith("public import "):
                for dependency in line.split("import ", 1)[1].split():
                    visit(dependency)
        order.append(module)
    visit(target)
    return order


for name, source_name, old, new, target, start, end in controls:
    work = positive / name
    (work / "rust").mkdir(parents=True)
    for file in ["Cargo.toml", "Cargo.lock"]:
        shutil.copyfile(positive / "rust" / file, work / "rust" / file)
    shutil.copytree(positive / "rust/src", work / "rust/src")
    source = work / "rust/src" / (source_name + ".rs")
    text = source.read_text()
    if text.count(old) != 1:
        raise SystemExit(name + ": mutation site is not unique")
    source.write_text(text.replace(old, new))
    env = dict(os.environ)
    env["LEAN_PATH"] = str(work / "lean") + ":" + env["LEAN_PATH"].split(":", 1)[1]
    modules = dependencies(target)
    for module in modules:
        relative = module.replace(".", "/") + ".lean"
        destination = work / "lean" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(positive / "lean" / relative, destination)
    with (work / "extract.log").open("w") as log:
        subprocess.run(["bash", str(record / "extract.sh"), str(work / "rust"), str(work / "extracted")],
                       env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=90)
        for kind in ["Types", "Funs"]:
            shutil.copyfile(work / "extracted" / (kind + ".lean"), work / "lean/SlotIrEval" / (kind + ".lean"))
        for module in modules[:-1]:
            relative = module.replace(".", "/")
            subprocess.run(["lean", "-o", relative + ".olean", relative + ".lean"],
                           cwd=work / "lean", env=env, stdout=log, stderr=subprocess.STDOUT,
                           check=True, timeout=90)
    proof = work / "lean" / (target + ".lean")
    with (work / "proof.log").open("w") as log:
        result = subprocess.run(["lean", proof.name], cwd=work / "lean", env=env,
                                stdout=log, stderr=subprocess.STDOUT, timeout=90)
    lines = proof.read_text().splitlines()
    lo = next(i for i, line in enumerate(lines, 1) if line.startswith(start))
    hi = next(i for i, line in enumerate(lines, 1) if line.startswith(end))
    output = (work / "proof.log").read_text()
    errors = [int(n) for n in re.findall(r"^" + target + r"\.lean:(\d+):\d+: error", output, re.M)]
    if result.returncode == 0 or not any(lo <= n < hi for n in errors):
        raise SystemExit(name + ": intended correspondence theorem did not fail")
    if re.search(r"maximum recursion|maximum number of heartbeats|deterministic timeout|out of memory|interrupted|timed out", output, re.I):
        raise SystemExit(name + ": resource failure is not proof rejection")
    print("CONTROL " + name + ": intended BASE correspondence proof rejected")
