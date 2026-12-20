#!/usr/bin/env python3
"""Require the native fixtures and the standard axiom reports."""
import re
import sys
from pathlib import Path

output = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", output, re.M))
required = {
    "TowerFold.first_replay_scalar_split",
    "TowerFold.first_scalar_chain",
    "TowerFold.advance_refines",
    "TowerFold.first_transcript_refines",
    "TowerFold.native_installed_scalar",
    "TowerFold.replay_rounds_refines",
    "TowerFold.replay_scalar_refines",
    "TowerFold.start_refines",
}
if required - reports.keys():
    raise SystemExit(f"missing axiom reports for {sorted(required - reports.keys())}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem, axioms in reports.items():
    if extra := set(re.split(r"[,\s]+", axioms)) - allowed - {""}:
        raise SystemExit(f"{theorem}: unexpected axioms {sorted(extra)}")
fixtures = (
    "first_fold_tests::scalar_fold_preserves_shape_roots_rounds_and_counter",
    "first_fold_tests::rejects_wrong_geometry_and_noncanonical_round_messages",
)
for test in fixtures:
    if f"test {test} ... ok" not in output:
        raise SystemExit(f"missing successful Rust fixture {test}")
print(f"{len(reports)} standard axiom reports and {len(fixtures)} native fixtures checked")
