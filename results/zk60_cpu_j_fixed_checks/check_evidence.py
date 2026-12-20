#!/usr/bin/env python3
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
if re.search(r"\bsorryAx\b|^[^\n]*\.lean:\d+:\d+: error(?:\([^)]*\))?:", log, re.M):
    raise SystemExit("positive log contains an unproved report or Lean error")
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = {
    "BlockChecks.block_cutR", "BlockChecks.block_cutR_some",
    "BlockChecks.Native.native_block_entryR", "BlockChecks.Native.native_block_entry_installed",
    "BlockChecks.pathCheck_model", "BlockChecks.block_cut_some",
    "BlockChecks.Native.paths_run", "BlockChecks.Native.entry_run", "BlockChecks.Native.digest_run",
    "BlockChecks.Native.count_run", "BlockChecks.Native.finish_run", "BlockChecks.Native.native_block_entry",
    "BlockChecks.Native.finish_for_block", "BlockChecks.Native.count_after_installed_loop",
}
if expected - reports.keys():
    raise SystemExit(f"missing axiom reports: {sorted(expected - reports.keys())}")
for name, axioms in reports.items():
    extras = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extras:
        raise SystemExit(f"{name}: unexpected axioms {sorted(extras)}")
if "test result: ok. 4 passed" not in log:
    raise SystemExit("missing four successful Rust tests")
for control in ["path-comparison", "digest-bound"]:
    if f"CONTROL {control}: intended loop proof rejected" not in log:
        raise SystemExit("missing negative proof control: " + control)
if "CONTROL old-tower-step: intended rule-entry proof rejected" not in log:
    raise SystemExit("missing rule-entry control")
print(f"{len(reports)} standard-axiom reports, 4 Rust tests, 3 negative proof controls checked")
