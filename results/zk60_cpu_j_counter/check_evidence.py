#!/usr/bin/env python3
from pathlib import Path
import re
import sys

here, logfile = map(Path, sys.argv[1:])
log = logfile.read_text()
expected = set()
for source in (here / "lean").glob("*.lean"):
    expected.update(re.findall(r"^#print axioms (\S+)$", source.read_text(), re.M))
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
if set(reports) != expected:
    raise SystemExit("positive axiom report set differs")
if "sorryAx" in log or re.search(r"\.lean:\d+:\d+: error:", log):
    raise SystemExit("positive compilation has an error or sorryAx")
for name, axioms in reports.items():
    if set(axioms.replace(",", " ").split()) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("unexpected positive axiom: " + name)
for name in ["two-increments", "insufficient-space"]:
    if f"CONTROL {name}: intended counter proof rejected" not in log:
        raise SystemExit("missing control: " + name)
print(f"{len(reports)} positive standard-axiom reports; two separate expected failed controls")
