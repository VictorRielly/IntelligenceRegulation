#!/usr/bin/env python3
"""Copy pinned prerequisites and the index slice into a fresh replay folder."""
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
lib.write_text(lib.read_text() + "\npub mod opening_indices;\n")
shutil.copy(record / "rust" / "opening_indices.rs", work / "rust" / "src" / "opening_indices.rs")
(work / "rust" / "tests").mkdir()
shutil.copy(record / "rust" / "opening_indices_test.rs", work / "rust" / "tests" / "opening_indices.rs")
(work / "lean" / "SlotIrEval").mkdir(parents=True)
for target, source in pins["proof_sources"].items():
    data = subprocess.check_output(["git", "show", source["revision"] + ":" + source["path"]], cwd=repo)
    if hashlib.sha256(data).hexdigest() != source["sha256"]:
        raise SystemExit("proof source mismatch: " + target)
    (work / "lean" / target).write_bytes(data)
for source in (record / "lean").glob("*.lean"):
    shutil.copy(source, work / "lean" / source.name)
(work / "extracted").mkdir()
