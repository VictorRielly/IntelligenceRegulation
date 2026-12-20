#!/usr/bin/env python3
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
if re.search(r"\bsorryAx\b|^[^\n]*\.lean:\d+:\d+: error:", log, re.M):
    raise SystemExit("positive log contains an unproved report or Lean error")
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = {"SlotVerify.MaskWeights." + name for name in [
    "addPrefix_length", "addPrefix_after", "addPrefix_take_next", "addRow_length", "addRow_set", "addRow_width",
    "add_prefix_refines", "zero_rows_refines", "native_spec", "functional_terms", "modelRows_set", "modelRows_width",
    "term_index", "term_body_refines", "add_terms_refines", "functional_body_refines", "combined_refines",
]} | {"SlotIrEval.indexed_result_loop"}
if expected - reports.keys():
    raise SystemExit("missing reports: " + str(sorted(expected - reports.keys())))
for name, axioms in reports.items():
    extra = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(name + ": unexpected axioms " + str(sorted(extra)))
if "test result: ok. 3 passed" not in log:
    raise SystemExit("missing native fixture completion")
for control in ["repeat-weight", "repeat-value"]:
    if f"CONTROL {control}: intended weight proof rejected" not in log:
        raise SystemExit("missing control: " + control)
print(f"{len(reports)} positive standard-axiom reports, 3 native fixtures, 2 rejected controls")
