#!/usr/bin/env python3
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
if re.search(r"\bsorryAx\b|^[^\n]*\.lean:\d+:\d+: error(?:\([^)]*\))?:", log, re.M):
    raise SystemExit("positive log contains an unproved report or Lean error")
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = {
    'SlotVerify.MaskPrefix.after_draws_cost',
    'SlotVerify.MaskPrefix.after_draws_refines',
    'SlotVerify.MaskPrefix.after_q_cost',
    'SlotVerify.MaskPrefix.after_q_refines',
    'SlotVerify.MaskPrefix.challenge_vec_refines',
    'SlotVerify.MaskPrefix.columns_cost',
    'SlotVerify.MaskPrefix.columns_refines',
    'SlotVerify.MaskPrefix.draw_loop_refines',
    'SlotVerify.MaskPrefix.draws_counter',
    'SlotVerify.MaskPrefix.draws_key',
    'SlotVerify.MaskPrefix.draws_length',
    'SlotVerify.MaskPrefix.installed_after_prefix',
    'SlotVerify.MaskPrefix.installed_mask_continuation',
    'SlotVerify.MaskPrefix.installed_prefix_cost',
    'SlotVerify.MaskPrefix.installed_prefix_refines',
    'SlotVerify.MaskPrefix.ne_refines',
    'SlotVerify.MaskPrefix.sum_mismatch_refines',
    'SlotVerify.MaskPrefix.trace_erases',
    'SlotVerify.MaskPrefix.trace_start',
    'SlotVerify.MaskPrefix.verify_start',
}
if expected - reports.keys():
    raise SystemExit("missing reports: " + str(sorted(expected - reports.keys())))
for name, axioms in reports.items():
    extra = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(name + ": unexpected axioms " + str(sorted(extra)))
if "test result: ok. 5 passed" not in log:
    raise SystemExit("missing native fixture completion")
for control in ["sum-middle", "q-label"]:
    if f"CONTROL {control}: intended prefix source proof rejected" not in log:
        raise SystemExit("missing control: " + control)
print(f"{len(reports)} positive standard-axiom reports, 5 native fixtures, 2 rejected controls")
