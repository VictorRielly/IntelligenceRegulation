#!/usr/bin/env python3
from pathlib import Path
import re
import sys

record = Path(__file__).resolve().parent
log = Path(sys.argv[1]).read_text()
if re.search(r"\bsorryAx\b|^[^\n]*\.lean:\d+:\d+: error(?:\([^)]*\))?:", log, re.M):
    raise SystemExit("positive log contains an unproved report or Lean error")
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = set()
for file in (record / "lean").glob("*.lean"):
    expected.update(re.findall(r"^#print axioms (\S+)$", file.read_text(), re.M))
if expected - reports.keys():
    raise SystemExit("missing reports: " + str(sorted(expected - reports.keys())))
for name, axioms in reports.items():
    extra = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(name + ": unexpected axioms " + str(sorted(extra)))
if log.count("test result: ok. 2 passed") != 2:
    raise SystemExit("missing four native fixture completions")
for control in ["zero-refusal", "reused-weight"]:
    if f"CONTROL {control}: intended direct-evaluation proof rejected" not in log:
        raise SystemExit("missing control: " + control)
print(f"{len(reports)} positive standard-axiom reports, 4 native fixtures, 2 rejected controls")
