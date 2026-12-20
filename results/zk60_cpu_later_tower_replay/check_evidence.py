#!/usr/bin/env python3
"""Audit the later replay and transcript proof endpoints."""

import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text()
standard = {"propext", "Classical.choice", "Quot.sound"}
required = {
    "TowerLater.replay_later_refines",
    "TowerLater.installed_later_chain_refines",
    "TowerLater.native_dispatch_refines",
    "TowerContext.child_parent_refines",
    "TowerContext.absorb_terminal_refines",
    "TowerFold.first_child_counter",
    "TowerFold.first_at_bound_batch_refines",
    "TowerFold.tower_verify_after_batch",
}
reports = set()
for line in log.splitlines():
    match = re.match(r"'([^']+)' depends on axioms: \[(.*)\]$", line)
    if match:
        reports.add(match[1])
        axioms = set(match[2].split(", ")) if match[2] else set()
        if not axioms <= standard:
            raise SystemExit(f"Unexpected axioms in {line}")
    elif re.match(r"^(?:error(?:\[\w+\])?:|.*\.lean:\d+:\d+: error)", line):
        if "cargo-miri" not in line:
            raise SystemExit(line)
missing = required - reports
if missing:
    raise SystemExit(f"Missing proof reports: {sorted(missing)}")
fixtures = re.findall(r"^test result: ok\. (\d+) passed; 0 failed", log, re.M)
if fixtures != ["1"]:
    raise SystemExit(f"Unexpected native fixture results: {fixtures}")
print(f"Proof audit passed with {len(reports)} standard-axiom declarations and the native chain fixture.")
