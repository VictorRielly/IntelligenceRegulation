#!/usr/bin/env python3
"""Combine actual compact375/M374 with the targeted383 identity recovery with durable comparison checkpoint.

Preserve every original failed terminal. This is an evidence seal only; no
native work, retry, resource guard or host request is started here.
"""
import ast
import datetime
import json
from pathlib import Path

import run_large_identity_recovery383 as recovery
from d78_admission_identity376 import RUNS, RUNG, SHIELD
from d78_public_transcript186 import require
from run_compact_batch329 import HERE, sha, write_new
from seal_independent_review370 import Evidence, complete_controller, check_guard

OUTPUT = HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_385.json"


def main():
    require(not OUTPUT.exists(), "new integration385 already exists")
    evidence = Evidence()
    core = evidence.load(HERE / "D78_COMPACT_CRITICAL_INTEGRATION_375.json")
    rank = evidence.load(HERE / "D78_ACTUAL_COMPACT_M_RANK_374.json")
    prepared = evidence.load(HERE / "D78_SYNTHETIC_TIED_IDENTITY_PREPARATION_377.json")
    packaging = evidence.load(HERE / "D78_IDENTITY_PACKAGING_DIAGNOSTIC_384.json")
    require(packaging["status"] == "ACTUAL378_REPORT_PATH_FAILURE_PRESERVED_AND_EXACT382_PACKAGING_REPAIR_PREPARED" and packaging["native_comparison_body_unchanged"] is True, "preserved378packagingfailure and exact382repair")
    require(not (HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_380.json").exists(), "old378/381combined seal stays withheld")
    packaging_guard = evidence.load(HERE / "d78-large-identity-recovery378/attempt-000/identities.guard.json")
    require(packaging_guard["exit"] == packaging_guard["child_rc"] == 1 and not packaging_guard["guard_killed"] and packaging_guard["run_id"] == packaging["failed_guard_run_id"], "actual original378packagingfailure")
    spec = evidence.load(recovery.SPEC)
    recovery.verify(spec)
    require(core["status"] == "ACTUAL_COMPACT_CENSUS_FULL_REPLAY_REHASHED_LARGE_IDENTITY_FAILURE_PRESERVED" and core["guarded_leaf_count"] == 14 and core["aggregate368_succeeded"] is False, "actual complete compact core and preserved auxiliary failure")
    require(core["full_suite_counts"] == [1012, 3, 177] and core["native_suite_green"] is False and set(core["per_replay_mode"]) == {"outer", "scaled"}, "actual full regression and two-mode replay scope")
    require(rank["status"] == "BOTH_ACTUAL_COMPACT_CFS_M_RANK_AND_CONSTRUCTIVE_MINORS_PASS_PRIVACY_OPEN" and rank["actual_functional_rows_checked"] == 168 and rank["actual_stage_alteration_controls"] == 32 and rank["whole_view_privacy_established"] is False, "actual compact M-component boundary")
    require(prepared["status"] == "EXACT_NATIVE_SYNTHETIC_SHIELD_TIED_RECORD_PREPARATION_PASS" and prepared["public_block_preimage_recipe_unchanged"] is True and len(prepared["controls_refused"]) == 8, "source-derived exact synthetic tied correction")
    complete_controller(evidence, recovery)
    row = evidence.load(recovery.OUT / "identities.guard.json")
    require(row == evidence.load(recovery.OUT / "attempt-000/identities.guard.json"), "original recovered identity guard")
    guard = check_guard(row, "cpu", 0.5, 1.5, 240, recovery.command())
    result = evidence.load(recovery.OUT / "identities.qualification.json")
    require(result["status"] == "ALL_THREE_EXACT_NATIVE301_IDENTITIES_PASS_WITH_SYNTHETIC_SHIELD_TIED_RECORD" and result["native_cases_compared"] == 12, "complete actual corrected identity parity")
    checkpoint = evidence.load(recovery.OUT / "native-identities.observed.json")
    require(checkpoint["status"] == "ALL_NATIVE_IDENTITY_COMPARISONS_COMPLETED_BEFORE_REPORT_PACKAGING" and checkpoint["native_cases_compared"] == 12 and checkpoint["profiles"] == result["profiles"], "durable actual comparison checkpoint and qualification parity")
    require(checkpoint["spec_sha256"] == sha(recovery.SPEC) and checkpoint["worker_sha256"] == sha(HERE / "d78-blake3-356/worker") and checkpoint["recipe_sha256"] == sha(HERE / "d78_admission_identity376.py"), "checkpoint originalscope/worker/recipe binding")
    profiles = result["profiles"]
    require(len(profiles) == 3 and {r["profile"] for r in profiles} == set(RUNS), "exact three independently reconstructed model fixtures")
    observations = {mode:evidence.load(HERE / "d78-native-admission346" / (mode + ".sanitized.json")) for mode in ("outer", "scaled")}
    for reconstructed in profiles:
        profile = reconstructed["profile"]
        require(reconstructed["native_cases_compared"] == 4 and reconstructed["native_test_synthetic_waiver"] is (profile != RUNG), "native case census and synthetic waiver")
        require(reconstructed["native_synthetic_tied_record"] is (profile == SHIELD), "only native synthetic Shield record is tied")
        require(type(reconstructed["block_digest"]) is str and len(bytes.fromhex(reconstructed["block_digest"])) == 32, "actual independently reconstructed block digest")
        for mode, cases in observations.items():
            require(len(cases) == 6, "actual native case inventory")
            selected = [r for r in cases if r["profile"] == profile]
            require(len(selected) == 2 and all(type(r["registry_checked"]) is bool for r in selected) and {r["registry_checked"] for r in selected} == {False, True}, "both native registry paths")
            require(all(r["model_identity"] == reconstructed["model_identity"] and r["run_profile"] == RUNS[profile] and r["model_test_synthetic_waiver"] is (profile != RUNG) for r in selected), "independent identity/native observation parity: " + mode)
    primitive = evidence.load(HERE / "d78-large-identity359/primitive.qualification.json")
    worker = evidence.load(HERE / "d78-blake3-356/binary.json")
    require(primitive["status"] == "SAME_BLAKE3_PRIMITIVE_256MIB_BOUND_KNOWN_ANSWERS_AND_STREAMING_PASS" and primitive["binary_sha256"] == worker["sha256"] == evidence.pin(HERE / "d78-blake3-356/worker"), "same qualified standard hash worker")
    for name, expected in (("official_known_answers",9),("old_worker_compatible_stream_xof_cases",30),("above128MiB_segmentation_cases",3),("malformed_native_frames_refused",9),("max_input_bytes",256*1024**2),("fixed_native_stream_buffer_bytes",65536)):
        require(primitive[name] == expected, "actual primitive coverage: " + name)
    guards = {**core["guarded_stages"], **{"identity-original-"+k:v for k,v in core["auxiliary_successful_guards"].items()}, "identity-recovery383":guard}
    require(len(guards) == 17 and len({r["run_id"] for r in guards.values()}) == 17, "seventeen actual successful guards across original core and targeted recovery")
    require(all(r["exit"] == r["child_rc"] == 0 for r in guards.values()), "only actual successful guards in success inventory")
    require(core["failed_identity_guard"]["exit"] == 1, "retain failed original identity execution separately")
    require(not (HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_370.json").exists(), "old failed aggregate seal remains withheld")
    modules, pending = set(), [Path(__file__).resolve()]
    while pending:
        path = pending.pop()
        if path in modules:
            continue
        modules.add(path)
        evidence.pin(path)
        for node in ast.walk(ast.parse(path.read_text())):
            imports = [node.module] if isinstance(node, ast.ImportFrom) and node.module else [a.name for a in node.names] if isinstance(node, ast.Import) else []
            for name in imports:
                local = HERE / (name.split('.')[0] + '.py')
                if local.is_file():
                    pending.append(local)
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))), "seal checks survive -O")
    report = {
        "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "ACTUAL_COMPACT_PROOFS_AND_CORRECTED_THREE_SYNTHETIC_MODEL_IDENTITIES_REHASHED_FOR_REVIEW",
        "previous_compact_seal": "D78_COMPACT_CRITICAL_INTEGRATION_375.json",
        "previous_ordinary_admission_seal": "D78_INDEPENDENT_INTEGRATION_REVIEW_361.json",
        "pins_count": len(evidence.pins), "local_python_modules_pinned": len(modules),
        "successful_guarded_stages": guards, "successful_guarded_leaves": 17,
        "historical_failed_identity_guard": core["failed_identity_guard"],
        "original368_359_373_failures_preserved": True, "old370seal_withheld": True,
        "original378_381_packaging_failures_preserved": True, "old380seal_withheld": True,
        "durable_public_comparison_checkpoint_retained": True,
        "historical_packaging_failure_guard": {k:packaging_guard[k] for k in ("run_id","exit","child_rc","child_wall_seconds","peak_rss_gib")},
        "native_suite_green": False, "full_suite_counts": core["full_suite_counts"],
        "baseline_failures_retained": core["baseline_failures_retained"],
        "per_replay_mode": core["per_replay_mode"],
        "actual_compact_M_component": {k:rank[k] for k in ("actual_functional_rows_checked","per_mode_rank_sum_fp2","actual_stage_alteration_controls","whole_view_privacy_established")},
        "independently_reconstructed_model_identities": profiles, "native_identity_cases_compared": 12,
        "native_synthetic_Shield_tied_record_included": True,
        "qualified_worker_reused_without_recompile": True,
        "latest_external_review_reference": "D78_EXTERNAL_REVIEW_REFERENCE_371.json",
        "latest_external_review_qualifies_this_package": False,
        "new_native_work_started_by_this_seal": False, "host_requests_by_this_seal": 0,
        "owned_live_controllers_for_this_batch": [], "pending_host_approvals_for_this_batch": [],
        "goal_status": "active",
        "scope": "Actual completed365critical14leafcompactpipeline plus374finiteMcomponent and targeted383identityrecovery. Both compactB2modes each have35312976savedbytes/507claims/40capturedblockgraphsremoved/continuousFS-M-PCS/atomiclate-tagrefusal. Fourfocusedtests/full1192registryretainexact3baselinepanics,1012pass/177ignored;notgreen. Mcomponent168actualrows/32controls assumes independent slotvariables and doesnotprovewholeview/freshness. Original359identityfailed atShield because354omitted native fallback's5fixedsynthetictiedfields;368and373failed/370withheld remain immutable.376adds thosecanonicalfields only;383reuses qualified356worker tocompareall3independentblock/modelidentities with12actual346cases. Synthetic tied digest bytes[7]/[8]/[9]/[10] are test-constructor metadata,not authenticated realembedding/checkpoint tensors. Original378 reached finalreport after allcomparisons butfailed tofind reused359primitive report undernewoutputdirectory;381withheld380.382fixes exactly2qualifiedinputpaths,preflightsall5and checkpointsactualpubliccomparisonresults before unchangedreportpackaging.383success isrequired;original378/381 failuresstayimmutable. No newcompile,admission,fullsuite,prooforprimitivequalification rerun. SharedstandardBLAKE3andlibmtrust persists. Externalcheckpoint/generalmodeladmission,productionregistration,whole-view/nonlinear/joint/repeated-proofprivacy,actualtrained8Bexport/calibration/quality/fulltoken8B,formalbridgesandfinaluser-approvedadoption/freeze remainopen. Mainnative/formal/Git/security/app/profile andcommon guardunchanged.",
        "pins": evidence.pins,
    }
    write_new(OUTPUT, report)
    print(json.dumps({k:report[k] for k in ("status","pins_count","successful_guarded_leaves","full_suite_counts","native_identity_cases_compared","original368_359_373_failures_preserved")}))


if __name__ == "__main__":
    main()
