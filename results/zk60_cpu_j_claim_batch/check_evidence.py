#!/usr/bin/env python3
"""Require the native fixtures and the standard axiom reports."""
import re
import sys
from pathlib import Path

output = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", output, re.M))
required = {
    "ClaimBind.native_audit_exact",
    "ClaimBind.native_draw_weights",
    "ClaimBind.native_source_anchor",
    "ClaimBind.native_weighted_terms",
    "ClaimBind.native_weighted_claims",
    "ClaimBind.installed_batch_path",
    "ClaimBind.native_installed_batch",
    "ClaimBind.native_installed_claim_bind",
}
if required - reports.keys():
    raise SystemExit(f"missing axiom reports for {sorted(required - reports.keys())}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem, axioms in reports.items():
    if extra := set(re.split(r"[,\s]+", axioms)) - allowed - {""}:
        raise SystemExit(f"{theorem}: unexpected axioms {sorted(extra)}")
fixtures = (
    "a_then_h_then_balance_weighted_with_h_rows_shifted",
    "missing_key_and_wrong_balance_refuse",
    "installed_policy_accepts_zero_draws",
    "native_schedule_refuses_a_repeated_site",
)
for test in fixtures:
    if f"test batch_tests::{test} ... ok" not in output:
        raise SystemExit(f"missing successful Rust fixture {test}")
print(f"{len(reports)} standard axiom reports and {len(fixtures)} native fixtures checked")
