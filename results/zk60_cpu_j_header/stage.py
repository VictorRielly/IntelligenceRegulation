#!/usr/bin/env python3
"""Stage a pinned routed-step crate and the existing transcript proof sources."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

record, repo, routed, work = map(Path, sys.argv[1:])
pins = json.loads((record / "PINS.json").read_text())

def blob(revision, path):
    return subprocess.check_output(["git", "show", revision + ":" + path], cwd=repo)

if json.loads((routed / "guard.json").read_text()).get("exit") != 0:
    raise SystemExit("routed prerequisite did not complete successfully")
(work / "rust").mkdir(parents=True)
for name in ["Cargo.toml", "Cargo.lock"]:
    shutil.copy(routed / "rust" / name, work / "rust" / name)
shutil.copytree(routed / "rust" / "src", work / "rust" / "src")
# The earlier replay retains a deliberate duplicate-claim mutation at its end.
# Restore its published positive source before any extraction.
(work / "rust" / "src" / "routed_step.rs").write_bytes(blob(
    pins["routed_revision"], "results/zk60_cpu_j_slot_step/rust/src/routed_step.rs"))
for path, digest in pins["rust_base"].items():
    if hashlib.sha256((work / "rust" / path).read_bytes()).hexdigest() != digest:
        raise SystemExit("routed source mismatch: " + path)
lib = work / "rust" / "src" / "lib.rs"
lib.write_text(lib.read_text() + "\npub mod header;\n")
shutil.copy(record / "rust" / "header.rs", work / "rust" / "src" / "header.rs")
(work / "rust" / "tests").mkdir()
shutil.copy(record / "rust" / "header_test.rs", work / "rust" / "tests" / "header.rs")
(work / "lean" / "SlotIrEval").mkdir(parents=True)
for target, source in pins["proof_sources"].items():
    data = blob(source["revision"], source["path"])
    if hashlib.sha256(data).hexdigest() != source["sha256"]:
        raise SystemExit("proof source mismatch: " + target)
    (work / "lean" / target).write_bytes(data)
for source in (record / "lean").glob("*.lean"):
    shutil.copy(source, work / "lean" / source.name)
(work / "extracted").mkdir()
