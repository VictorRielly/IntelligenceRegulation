#!/usr/bin/env python3
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
if re.search(r"\bsorryAx\b|^[^\n]*\.lean:\d+:\d+: error:", log, re.M):
    raise SystemExit("positive replay log contains an error or an unproved report")
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = {"SlotVerify.OpeningIndex." + name for name in [
    "squeeze_refines", "squeeze_counter", "inner_eq", "inner_refines",
    "indices_refines", "indices_not_power_of_two", "mask_indices_refines",
]}
if expected - reports.keys():
    raise SystemExit("missing reports: " + str(sorted(expected - reports.keys())))
for name, axioms in reports.items():
    extra = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(name + ": unexpected axioms " + str(sorted(extra)))
if "test result: ok. 3 passed" not in log:
    raise SystemExit("missing successful native fixtures")
for control in ["drop-key", "extra-increment"]:
    if f"CONTROL {control}: intended index proof rejected" not in log:
        raise SystemExit("missing control: " + control)
print(f"{len(reports)} positive standard-axiom reports, 3 native fixtures, 2 rejected controls")
