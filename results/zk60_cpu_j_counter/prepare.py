#!/usr/bin/env python3
from pathlib import Path
import hashlib
import json
import shutil
import sys

here, scratch, model, *paths = map(Path, sys.argv[1:])
names = ["provider", "ordered", "instances", "routed", "tables"]
if len(paths) != len(names):
    raise SystemExit("expected five baseline folders")
roots = dict(zip(names, paths))
receipts = {"provider": "replay.json", "tables": "kernel.json"}
for name, root in roots.items():
    receipt = json.loads((root / receipts.get(name, "guard.json")).read_text())
    if receipt.get("exit") != 0 or receipt.get("guard_killed"):
        raise SystemExit("baseline did not complete successfully: " + name)
pins = json.loads((here / "PINS.json").read_text())
for relative, digest in pins["formal_sources"].items():
    if hashlib.sha256((model / relative).read_bytes()).hexdigest() != digest:
        raise SystemExit("formal source differs: " + relative)
for module, pin in pins["modules"].items():
    source = roots[pin["baseline"]] / "lean" / pin["path"]
    if hashlib.sha256(source.read_bytes()).hexdigest() != pin["sha256"]:
        raise SystemExit("baseline source differs: " + module)
    if not source.with_suffix(".olean").is_file():
        raise SystemExit("missing retained compiled module: " + module)
(scratch / "lean").mkdir()
for source in (here / "lean").glob("*.lean"):
    shutil.copy2(source, scratch / "lean" / source.name)
print(f"Pinned {len(pins['modules'])} baseline sources; retained compiled artifacts reused")
