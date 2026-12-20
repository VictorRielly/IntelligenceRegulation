#!/usr/bin/env python3
"""Recreate the published first-rung inputs and stage the later-rung additions."""

import json
import shutil
import subprocess
import sys
from pathlib import Path

record, repo, bundle, spike, scratch, first_evidence = map(Path, sys.argv[1:])
first_path = "results/zk60_cpu_first_tower_replay"
first_revision = "b48f6a9c1228be5c8f7ecb37288bd087886aedcb"
first_archive = scratch / "first-record"
first_archive.mkdir()
tree = subprocess.check_output(
    ["git", "archive", first_revision, first_path], cwd=repo
)
subprocess.run(["tar", "-xf", "-", "-C", str(first_archive)], input=tree, check=True)
first = first_archive / first_path
if json.loads((first_evidence / "replay.json").read_text()).get("exit") != 0:
    raise SystemExit("The prerequisite first-rung replay did not succeed")
subprocess.run(
    [sys.executable, str(first / "check_evidence.py"), str(first_evidence / "positive.log")],
    check=True,
)
subprocess.run(
    ["shasum", "-a", "256", "-c", str(first / "extraction.sha256")],
    cwd=first_evidence / "extracted",
    check=True,
)
subprocess.run(
    [sys.executable, str(first / "stage.py"), str(first), str(repo),
     str(bundle), str(spike), str(scratch)],
    check=True,
)

lean = scratch / "lean"
previous = first_evidence / "lean"
generated = {"SlotIrEval/Types", "SlotIrEval/FunsExternal", "SlotIrEval/Funs"}
for module in (first / "proof-modules.txt").read_text().splitlines():
    if module in generated:
        continue
    rel = Path(module + ".lean")
    if (lean / rel).read_bytes() != (previous / rel).read_bytes():
        raise SystemExit(f"Prerequisite Lean source differs for {module}")
    prefix = previous / module
    for artifact in prefix.parent.glob(prefix.name + ".olean*"):
        shutil.copy2(artifact, lean / artifact.relative_to(previous))
    if not (lean / (module + ".olean")).is_file():
        raise SystemExit(f"Prerequisite compiled module missing for {module}")

for source in (record / "lean").glob("*.lean"):
    shutil.copy2(source, lean / source.name)
# The later rungs reuse three unchanged helpers at crate visibility.
first_fold = scratch / "rust/src/first_fold.rs"
text = first_fold.read_text()
for signature in ("fn canonical(", "fn absorb_shape<", "fn advance<"):
    original = "\n" + signature
    if text.count(original) != 1:
        raise SystemExit(f"Unexpected first-fold helper declaration for {signature}")
    text = text.replace(original, "\npub(crate) " + signature)
first_fold.write_text(text)
for source in (record / "rust").glob("*.rs"):
    shutil.copy2(source, scratch / "rust/src" / source.name)
with (scratch / "rust/src/lib.rs").open("a") as library:
    library.write("""
pub mod later_rung;
pub mod tower_context;
#[cfg(test)]
mod later_rung_tests;
""")
