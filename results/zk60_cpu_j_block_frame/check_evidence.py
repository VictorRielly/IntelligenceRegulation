#!/usr/bin/env python3
"""Keep positive proof evidence independent from intentionally broken runs."""
from pathlib import Path
import re
import sys

record, evidence = map(Path, sys.argv[1:])
log = (evidence / "positive.log").read_text()
matches = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M)
reports = dict(matches)
expected = set()
for file in record.glob("lean/*.lean"):
    expected.update(re.findall(r"^#print axioms (\S+)", file.read_text(), re.M))
prior = (evidence / "lean/WireFieldReaderBridge.lean").read_text()
expected.update("WireFieldReader." + name for name in re.findall(r"^#print axioms (\S+)", prior, re.M))
if len(matches) != len(reports) or reports.keys() != expected:
    raise SystemExit(f"unexpected axiom reports, missing {sorted(expected - reports.keys())}")
if "sorryAx" in log or re.search(r"\.lean:\d+:\d+: error", log):
    raise SystemExit("positive replay contains an incomplete proof")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in reports.items():
    if set(axioms.split(", ")) - allowed - {""}:
        raise SystemExit(f"unexpected axioms for {name}: {axioms}")
if "test result: ok. 5 passed" not in log:
    raise SystemExit("expected all five Rust fixtures to pass")
print(f"{len(reports)} standard-axiom reports and five passing Rust fixtures")
