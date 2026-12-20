#!/usr/bin/env python3
"""Check the native source and toolchain, then stage the extraction slice."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

here, repo, bundle, spike, scratch = map(Path, sys.argv[1:])
pins = json.loads((here / "PINS.json").read_text())


def require_digest(label, data, expected):
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit(f"source pin differs for {label}")


def read_git(revision, path):
    return subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=repo)


for path, digest in pins["native_sources"].items():
    require_digest(path, read_git(pins["native_revision"], path), digest)
for path, digest in pins["dependency_sources"].items():
    require_digest(path, (repo / path).read_bytes(), digest)
require_digest("built TranscriptBridge source", (spike / "TranscriptBridge.lean").read_bytes(),
               pins["dependency_sources"]["results/zk60_agy_d102c_transcript_20261203/lean/TranscriptBridge.lean"])
tools = json.loads(read_git(pins["tools_revision"], "results/zk60_agy_d102c_spike_20261203/PINS.json"))["upstream_aeneas"]
for binary, key in (
    ("charon", "bundled_charon_bin_sha256"),
    ("charon-driver", "bundled_charon_driver_sha256"),
    ("aeneas", "aeneas_bin_sha256"),
):
    require_digest(binary, (bundle / "aeneas" / binary).read_bytes(), tools[key])

prior = repo / "results/zk60_wire_field_reader"
rust = scratch / "rust"
lean = scratch / "lean"
shutil.copytree(prior / "rust", rust)
(lean / "WireFieldReader").mkdir(parents=True)
for source in (here / "rust").glob("*.rs"):
    shutil.copy2(source, rust / "src" / source.name)
with (rust / "src/lib.rs").open("a") as out:
    out.write('\ninclude!("envelope.rs");\ninclude!("body.rs");\n\n#[cfg(test)]\nmod frame_tests;\n')
for source in (here / "lean").glob("*.lean"):
    if source.stem != "FrameFunsExternal":
        shutil.copy2(source, lean / source.name)
shutil.copy2(here / "lean/FrameFunsExternal.lean", lean / "WireFieldReader/FunsExternal.lean")
shutil.copy2(prior / "WireFieldReaderBridge.lean", lean / "WireFieldReaderBridge.lean")
