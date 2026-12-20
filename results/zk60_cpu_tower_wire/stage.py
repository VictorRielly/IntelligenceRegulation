#!/usr/bin/env python3
"""Stage exact prerequisites, native sources, and proofs for a fresh replay."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

record, repo, baseline, work = map(Path, sys.argv[1:])
pins = json.loads((record / "PINS.json").read_text())
reference = json.loads((record / "reference-pins.json").read_text())
for relative, digest in reference["files"].items():
    data = subprocess.check_output(["git", "show", reference["revision"] + ":" + relative], cwd=repo)
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit("reference source pin mismatch: " + relative)
receipt = json.loads((baseline / "replay.json").read_text())
if receipt.get("exit") != 0 or receipt.get("guard_killed"):
    raise SystemExit("mask-column prerequisite replay did not pass")


def write_checked(target, data, expected):
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit("source pin mismatch: " + str(target))
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)


def git_source(entry):
    return subprocess.check_output(["git", "show", entry["revision"] + ":" + entry["path"]], cwd=repo)


for relative, digest in pins["rust_base"].items():
    write_checked(work / "rust" / relative, (baseline / "rust" / relative).read_bytes(), digest)
for source in (record / "rust").glob("*.rs"):
    if source.stem.endswith("_test"):
        target = work / "rust/tests" / (source.stem[:-5] + ".rs")
    else:
        target = work / "rust/src" / source.name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
with (work / "rust/src/lib.rs").open("ab") as out:
    out.write((record / "rust/lib-modules.txt").read_bytes())
for relative, digest in pins["assembled_rust"].items():
    if hashlib.sha256((work / "rust" / relative).read_bytes()).hexdigest() != digest:
        raise SystemExit("assembled Rust source differs: " + relative)

for relative, entry in pins["proof_sources"].items():
    write_checked(work / "lean" / relative, git_source(entry), entry["sha256"])
for source in (record / "lean").rglob("*.lean"):
    target = work / "lean" / source.relative_to(record / "lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)

for group in ["frame_rust_base", "frame_rust_overlay"]:
    for relative, entry in pins[group].items():
        write_checked(work / "frame-rust" / relative, git_source(entry), entry["sha256"])
with (work / "frame-rust/src/lib.rs").open("a") as out:
    out.write('\ninclude!("envelope.rs");\ninclude!("body.rs");\n\n#[cfg(test)]\nmod frame_tests;\n')

for relative in ["extracted", "frame-extracted", "lean/SlotIrEval", "lean/WireFieldReader"]:
    (work / relative).mkdir(parents=True, exist_ok=True)
