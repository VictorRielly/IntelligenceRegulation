#!/usr/bin/env python3
"""Copy pinned prerequisites and the complete mask verifier into a fresh replay folder."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

record, repo, baseline, work = map(Path, sys.argv[1:])
receipt = json.loads((baseline / "replay.json").read_text())
if receipt.get("exit") != 0 or receipt.get("guard_killed"):
    raise SystemExit("baseline replay did not complete successfully")
pins = json.loads((record / "PINS.json").read_text())
for relative, expected in pins["rust_base"].items():
    data = (baseline / "rust" / relative).read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit("baseline source mismatch: " + relative)
    target = work / "rust" / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
lib = work / "rust" / "src" / "lib.rs"
lib.write_text(lib.read_text() + "\npub mod mask_path;\npub mod mask_columns;\n\npub mod mask_field;\n")
for name in ["mask_path", "mask_columns", "mask_field"]:
    shutil.copy(record / "rust" / (name + ".rs"), work / "rust" / "src" / (name + ".rs"))
(work / "rust" / "tests").mkdir()
for name in ["mask_columns", "mask_field"]:
    shutil.copy(record / "rust" / (name + "_test.rs"), work / "rust" / "tests" / (name + ".rs"))
(work / "lean" / "SlotIrEval").mkdir(parents=True)
for target, source in pins["proof_sources"].items():
    data = subprocess.check_output(["git", "show", source["revision"] + ":" + source["path"]], cwd=repo)
    if hashlib.sha256(data).hexdigest() != source["sha256"]:
        raise SystemExit("proof source mismatch: " + target)
    (work / "lean" / target).parent.mkdir(parents=True, exist_ok=True)
    (work / "lean" / target).write_bytes(data)
for source in (record / "lean").glob("*.lean"):
    shutil.copy(source, work / "lean" / source.name)
(work / "extracted").mkdir()
