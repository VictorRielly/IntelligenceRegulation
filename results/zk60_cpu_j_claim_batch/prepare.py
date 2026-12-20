#!/usr/bin/env python3
"""Stage the recorded Rust and Lean inputs from their repository pins."""
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

record, repo, bundle, spike, scratch = map(Path, sys.argv[1:])
pins = json.loads((record / "PINS.json").read_text())


def git_bytes(revision, path):
    return subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=repo)


def check_digest(label, contents, digest):
    if hashlib.sha256(contents).hexdigest() != digest:
        raise SystemExit(f"source pin differs for {label}")


def write(relative, data):
    destination = scratch / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(data)


for path, digest in pins["native_sources"].items():
    check_digest(path, git_bytes(pins["native_revision"], path), digest)

tools_path = "results/zk60_agy_d102c_spike_20261203/PINS.json"
tools = json.loads(git_bytes(pins["tools_revision"], tools_path))["upstream_aeneas"]
for binary, key in (
    ("charon", "bundled_charon_bin_sha256"),
    ("charon-driver", "bundled_charon_driver_sha256"),
    ("aeneas", "aeneas_bin_sha256"),
):
    check_digest(binary, (bundle / "aeneas" / binary).read_bytes(), tools[key])
for name, entry in pins["built_bridge_sources"].items():
    if (spike / name).read_bytes() != git_bytes(*entry):
        raise SystemExit(f"built source differs for {name}")

for destination, entry in pins["dependencies"].items():
    revision, source, *trim = entry
    contents = git_bytes(revision, source)
    if trim:
        contents = b"".join(contents.splitlines(keepends=True)[trim[0]:])
    write(destination, contents)

subprocess.run([sys.executable, str(scratch / "adapt.py"), "expose", str(scratch / "rust/src")], check=True)
for source in (record / "rust").glob("*.rs"):
    shutil.copy2(source, scratch / "rust/src" / source.name)
with (scratch / "rust/src/lib.rs").open("a") as out:
    out.write("\npub mod accumulator;\n\npub mod slot_step;\n\npub mod routed_step;\n"
              "\npub mod batch_claims;\n\n#[cfg(test)]\nmod batch_tests;\n")
for source in (record / "lean").glob("*.lean"):
    target = "SlotIrEval/FunsExternal.lean" if source.stem == "ClaimFunsExternal" else source.name
    shutil.copy2(source, scratch / "lean" / target)
