#!/usr/bin/env python3
"""Stage the first scalar replay and the pinned source adapter it uses."""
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


for path, expected in pins["production_sources"].items():
    actual = hashlib.sha256(git_bytes(pins["production_revision"], path)).hexdigest()
    if actual != expected:
        raise SystemExit(f"Production source pin differs for {path}")

prior_path = "results/zk60_cpu_j_source_claims"
prior_dir = scratch / "scalar-prior"
prior_dir.mkdir()
archive = subprocess.check_output(
    ["git", "archive", pins["source_record_revision"], prior_path], cwd=repo
)
subprocess.run(["tar", "-xf", "-", "-C", str(prior_dir)], input=archive, check=True)
prior_record = prior_dir / prior_path
subprocess.run(
    [sys.executable, str(prior_record / "stage.py"), str(prior_record), str(repo),
     str(bundle), str(spike), str(scratch)],
    check=True,
)
for source in (record / "lean").glob("*.lean"):
    shutil.copy2(source, scratch / "lean" / source.name)
for source in (record / "rust").glob("*.rs"):
    shutil.copy2(source, scratch / "rust/src" / source.name)
with (scratch / "rust/src/lib.rs").open("a") as target:
    target.write("\npub mod first_fold;\n\n#[cfg(test)]\nmod first_fold_tests;\n")
