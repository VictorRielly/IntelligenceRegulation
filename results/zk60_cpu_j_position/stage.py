#!/usr/bin/env python3
"""Stage pinned header and final-check prerequisites in a fresh scratch directory."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

record, repo, header, fixed, work = map(Path, sys.argv[1:])
pins = json.loads((record / "PINS.json").read_text())
for prerequisite in [header, fixed]:
    if json.loads((prerequisite / "replay.json").read_text()).get("exit") != 0:
        raise SystemExit("prerequisite replay did not complete successfully")
(work / "rust").mkdir(parents=True)
for name in ["Cargo.toml", "Cargo.lock"]:
    shutil.copy(header / "rust" / name, work / "rust" / name)
shutil.copytree(header / "rust" / "src", work / "rust" / "src")
for path, digest in pins["rust_base"].items():
    if hashlib.sha256((work / "rust" / path).read_bytes()).hexdigest() != digest:
        raise SystemExit("header source mismatch: " + path)
lib = work / "rust" / "src" / "lib.rs"
lib.write_text(lib.read_text() + "\npub mod position;\n")
shutil.copy(record / "rust" / "position.rs", work / "rust" / "src" / "position.rs")
(work / "rust" / "tests").mkdir()
shutil.copy(record / "rust" / "position_test.rs", work / "rust" / "tests" / "position.rs")
(work / "lean" / "SlotIrEval").mkdir(parents=True)
(work / "lean" / "BlockFixedChecks").mkdir()
for name, digest in pins["fixed_extraction"].items():
    data = (fixed / "lean" / "BlockFixedChecks" / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit("fixed-check extraction mismatch: " + name)
    (work / "lean" / "BlockFixedChecks" / name).write_bytes(data)
for target, source in pins["proof_sources"].items():
    data = subprocess.check_output(["git", "show", source["revision"] + ":" + source["path"]], cwd=repo)
    if hashlib.sha256(data).hexdigest() != source["sha256"]:
        raise SystemExit("proof source mismatch: " + target)
    (work / "lean" / target).write_bytes(data)
for source in (record / "lean").glob("*.lean"):
    shutil.copy(source, work / "lean" / source.name)
(work / "extracted").mkdir()
