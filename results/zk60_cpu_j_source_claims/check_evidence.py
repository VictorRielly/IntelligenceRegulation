#!/usr/bin/env python3
"""Require the native fixtures and the standard axiom reports."""
import re
import sys
from pathlib import Path

output = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", output, re.M))
required = {
    "ClaimSource.native_data_part_result",
    "ClaimSource.native_check_site",
    "ClaimSource.native_collect_sites",
    "ClaimSource.native_prepare_installed",
    "ClaimSource.installed_source_project",
    "ClaimSource.native_prepared_source",
    "ClaimSource.native_source_buffer_bound",
    "ClaimSource.native_prepared_bat_inputs",
    "ClaimSource.installed_prepared_source",
    "ClaimSource.native_installed_source_refines",
    "ClaimSource.w16_defined_part_bound",
    "ClaimSource.installed_source_budget_from_slots",
    "ClaimSource.native_source_from_installed_slots",
}
if required - reports.keys():
    raise SystemExit(f"missing axiom reports for {sorted(required - reports.keys())}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem, axioms in reports.items():
    if extra := set(re.split(r"[,\s]+", axioms)) - allowed - {""}:
        raise SystemExit(f"{theorem}: unexpected axioms {sorted(extra)}")
fixtures = (
    "source_prepare_tests::unaligned_cube_uses_msb_first_prefix_and_keeps_suffix",
    "source_prepare_tests::installed_sites_keep_order_and_append_point_free_balance",
    "source_prepare_tests::installed_source_preparation_refuses_duplicate_and_bad_balance",
    "source_prepare_tests::installed_source_terms_match_the_production_source_fixture",
    "row_fold::native::source::tests::installed_source_terms_match_the_serial_source_fixture",
)
for test in fixtures:
    if f"test {test} ... ok" not in output:
        raise SystemExit(f"missing successful Rust fixture {test}")
print(f"{len(reports)} standard axiom reports and {len(fixtures)} native fixtures checked")
