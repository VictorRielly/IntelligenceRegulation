#!/usr/bin/env python3
"""Stage the serial source adapter and its pinned predecessors."""
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

record, repo, bundle, spike, scratch = map(Path, sys.argv[1:])
pins = json.loads((record / "PINS.json").read_text())
prior_path = "results/zk60_cpu_j_claim_batch"


def git_bytes(revision, path):
    return subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=repo)


def archive(revision, paths, destination):
    destination.mkdir(parents=True)
    data = subprocess.check_output(["git", "archive", revision, *paths], cwd=repo)
    subprocess.run(["tar", "-xf", "-", "-C", str(destination)], input=data, check=True)


production = pins["production_revision"]
for name, expected in pins["production_sources"].items():
    if hashlib.sha256(git_bytes(production, name)).hexdigest() != expected:
        raise SystemExit(f"Production pin differs for {name}")

prior = scratch / "prior"
archive(pins["claim_batch_revision"], [prior_path], prior)
prior_record = prior / prior_path
subprocess.run([sys.executable, str(prior_record / "prepare.py"), str(prior_record), str(repo),
                str(bundle), str(spike), str(scratch)], check=True)

for name, origin in pins["additional_lean_sources"].items():
    (scratch / "lean" / name).write_bytes(git_bytes(*origin))
for source in (record / "lean").glob("*.lean"):
    target = "SlotIrEval/FunsExternal.lean" if source.stem == "SourceFunsExternal" else source.name
    shutil.copy2(source, scratch / "lean" / target)
for name in ("source_prepare.rs", "source_prepare_tests.rs"):
    shutil.copy2(record / "rust" / name, scratch / "rust/src" / name)
with (scratch / "rust/src/lib.rs").open("a") as target:
    target.write("\npub mod source_prepare;\n\n#[cfg(test)]\nmod source_prepare_tests;\n")

native = scratch / "production"
archive(production, ["ops/zkp-mvp/gpu-metal/wide", "ops/zkp-mvp/gpu-metal/zkp-core"], native)
tests = native / "ops/zkp-mvp/gpu-metal/wide/row_fold/native/source/tests.rs"
with tests.open("ab") as target:
    target.write(b"\n" + (record / "rust/shipped_source_test.rs").read_bytes())
