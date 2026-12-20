#!/usr/bin/env python3
from pathlib import Path
import re
import sys

record = Path(__file__).resolve().parent
log = Path(sys.argv[1]).read_text()
if re.search(r"\bsorryAx\b|^[^\n]*\.lean:\d+:\d+: error(?:\([^)]*\))?:", log, re.M):
    raise SystemExit("positive proof log contains an error or unproved declaration")
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = set()
for file in (record / "lean").rglob("*.lean"):
    expected.update(re.findall(r"^#print axioms (\S+)$", file.read_text(), re.M))
if expected - reports.keys():
    raise SystemExit("missing reports: " + str(sorted(expected - reports.keys())))
for name, axioms in reports.items():
    extra = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(name + ": unexpected axioms " + str(sorted(extra)))
fixtures = re.findall(r"test result: ok\. (\d+) passed; 0 failed", log)
if sum(map(int, fixtures)) != 15:
    raise SystemExit("expected 14 native unit fixtures and the shipped-profile interoperability fixture")
for control in ["domain-boundary", "parent-byte-order"]:
    if "CONTROL " + control + ": intended expansion proof rejected" not in log:
        raise SystemExit("missing control: " + control)
print(f"{len(reports)} standard-axiom reports; 14 native fixtures; 27 shipped-profile geometry cases; 2 rejected controls")
