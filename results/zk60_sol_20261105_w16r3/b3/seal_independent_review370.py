#!/usr/bin/env python3
"""Rehash the completed correction368 batch without starting native work.

--preflight validates immutable preparation while the original batch runs.
The final seal requires all 17 guarded stages and all three controllers to
finish successfully. Historical failures and the three baseline panics stay.
"""
import argparse
import ast
import datetime
import json
from pathlib import Path
import sys

import run_correction_bundle368 as bundle
import run_census_validation365 as census
import run_large_identity359 as identity
from d78_admission_identity354 import RUNS, RUNG
from d78_public_transcript186 import require
from run_compact_batch329 import HERE, sha, write_new

OUTPUT = HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_370.json"


class Evidence:
    def __init__(self):
        self.pins = {}

    def pin(self, path, expected=None):
        require(path.is_file() and not path.is_symlink(), "regular seal input required: " + str(path))
        actual = sha(path)
        require(expected is None or expected == actual, "seal input changed: " + str(path))
        name = str(path.relative_to(HERE) if path.is_relative_to(HERE) else path)
        require(name not in self.pins or self.pins[name] == actual, "conflicting seal input: " + name)
        self.pins[name] = actual
        return actual

    def load(self, path):
        self.pin(path)
        value = json.loads(path.read_text())
        for name, expected in (value.get("pins", {}) if isinstance(value, dict) else {}).items():
            self.pin(Path(name) if Path(name).is_absolute() else HERE / name, expected)
        return value


def preflight():
    require(not OUTPUT.exists(), "new seal already exists; preserve it")
    evidence = Evidence()
    bundle.verify(evidence.load(bundle.SPEC))
    prepared = evidence.load(HERE / "D78_CORRECTION_BUNDLE_PREPARATION_369.json")
    require(prepared["status"] == "COMPLETE_FIXED_17_LEAF_CORRECTION_PREPARATION_PASS" and prepared["guarded_leaves"] == 17, "complete fixed correction preparation required")
    prior = evidence.load(HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_361.json")
    require(prior["status"] == "FULL_CRATE_ORDINARY_LAYOUT_NATIVE_ADMISSION_DEFINE_AND_MATRIX_FOLDS_REHASHED_FOR_REVIEW", "actual ordinary admission361 seal required")
    reference = evidence.load(HERE / "D78_EXTERNAL_REVIEW_REFERENCE_371.json")
    require(reference["status"] == "REVIEWER_AUTHORED_361_PASS5_REFERENCE_ONLY" and reference["executed_by_sol"] is False and reference["new365_368_or370_reviewed"] is False, "external review reference boundary")
    diagnostic = evidence.load(HERE / "D78_CENSUS_FAILURE_DIAGNOSTIC_364.json")
    require(diagnostic["native_full_suite_counts"] == [1011, 4, 177] and diagnostic["only_new_failure_is_S33"] is True and diagnostic["same_baseline_panic_locations"] is True, "preserved historical S33 failure required")
    correction = evidence.load(HERE / "D78_COMPACT_S33_PREPARATION_364.json")
    require(correction["changed_files"] == ["hashline/src/private_block/s33_tests.rs"] and correction["all_other_S33_source_bytes_unchanged"] is True and correction["candidate_derived_built_vs_raw_coverage_equal"] is True, "no scanner, ASCII or registry waiver")
    for folder in ("d78-validation-bundle347", "d78-census-validation349"):
        require(evidence.load(HERE / folder / "attempt-000/terminal.json")["exit"] == 1, "preserve original failed controller")
    require(evidence.load(HERE / "d78-native-admission346/attempt-000/terminal.json")["exit"] == 0, "actual admission prerequisite")
    require(len(census.commands()) == 14 and len(identity.commands()) == 3 and len(census.TESTS) == 4, "fixed current stage inventory")
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))), "seal checks must survive -O")
    evidence.pin(Path(__file__).resolve())
    return evidence, prior


def complete_controller(evidence, controller):
    attempts = list(controller.OUT.glob("attempt-*"))
    require(len(attempts) == 1 and attempts[0].is_dir() and not attempts[0].is_symlink(), "single original controller attempt required")
    attempt = attempts[0]
    terminal = evidence.load(attempt / "terminal.json")
    require(terminal["exit"] == 0, "complete actual controller success required: " + controller.OUT.name)
    launch = evidence.load(attempt / "launch.json")
    require(launch["spec_sha256"] == sha(controller.SPEC), "actual controller launch/spec binding")
    for path in sorted(attempt.iterdir()):
        if path.is_file():
            evidence.pin(path)
    return terminal


def check_guard(row, cls, need, cap, maximum, command):
    require(row["exit"] == row["child_rc"] == 0 and not row["guard_killed"] and not row.get("stragglers_killed"), "actual resource guard success required")
    require(row["class"] == cls and row["need_gib"] == need and row["cap_gib"] == cap, "actual guard class and fixed memory limits")
    # The pinned common guard retains only the first eight argv entries.
    # Remaining build flags are bound by the controller source/spec/launch
    # hashes; do not claim the guard record independently stores them.
    expected_prefix = [sys.executable, str(HERE / "guard_gap_exec.py"), *command][:8]
    require(row["cmd"] == expected_prefix, "actual retained guard command prefix differs from fixed scope")
    require(isinstance(row["child_wall_seconds"], (int, float)) and 0 <= row["child_wall_seconds"] <= maximum + 15, "guarded stage time bound")
    require(not row.get("refused") and not row.get("guard_error"), "guard refusal/error is not a pass")
    return {**{k: row.get(k) for k in ("run_id", "class", "exit", "child_rc", "need_gib", "cap_gib", "child_wall_seconds", "peak_rss_gib", "enforcement")}, "declared_max_seconds": maximum}


def main():
    evidence, prior = preflight()
    preparation = evidence.load(HERE / "D78_SEAL_PREPARATION_372.json")
    require(preparation["status"] == "POST_CORRECTION_SEAL370_PREFLIGHT_AND_ACTUAL_GUARD_CONTROLS_PASS" and preparation["native_work_started"] is False, "actual post-run preparation audit required")
    automatic_launch = HERE / "d78-postrun-seal373/launch.json"
    if automatic_launch.exists():
        finisher = evidence.load(automatic_launch)
        require(finisher["original_bundle_spec_sha256"] == sha(bundle.SPEC) and finisher["seal_preparation_sha256"] == sha(HERE / "D78_SEAL_PREPARATION_372.json") and finisher["finisher_sha256"] == sha(HERE / "finish_correction373.py"), "automatic finisher source/input binding")
    for controller in (bundle, census, identity):
        evidence.load(controller.SPEC)
        complete_controller(evidence, controller)
    guards = {}
    for prefix, controller in (("census", census), ("identity", identity)):
        for label, cls, need, cap, maximum, command in controller.commands():
            row = evidence.load(controller.OUT / (label + ".guard.json"))
            original = evidence.load(controller.OUT / "attempt-000" / (label + ".guard.json"))
            require(row == original, "published guard must equal original attempt record")
            guards[prefix + "-" + label] = check_guard(row, cls, need, cap, maximum, command)
    require(len(guards) == 17 and len({r["run_id"] for r in guards.values()}) == 17, "seventeen distinct completed guards required")

    native = evidence.load(census.OUT / "binary.json")
    require(native["source_sha256"] == sha(census.SOURCE) and native["guard_run_id"] == guards["census-build"]["run_id"] and evidence.pin(census.OUT / "hashline") == native["sha256"], "same363 binary/source/build binding")
    for case, name in census.TESTS.items():
        report = evidence.load(census.OUT / (case + ".qualification.json"))
        require(report["status"] == "ACTUAL_COMPACT_CENSUS_FOCUSED_TEST_PASS" and report["test"] == name and report["native_exit"] == 0, "actual focused census pass: " + case)
        require(report["pins"][str((census.OUT / "hashline").relative_to(HERE))] == native["sha256"], "focused test binary binding")
    full = evidence.load(census.OUT / "full.qualification.json")
    baseline = evidence.load(HERE / "D78_FULL_LIBRARY_190.json")
    require(full["status"] == "FULL_COMPACT_CENSUS_LIBRARY_NO_NEW_FAILURES" and full["suite_green"] is False and full["native_exit"] == 101, "full suite retains native baseline failure status")
    require(full["counts"] == [1012, 3, 177] and full["registry_total"] == 1192 and full["registry_ignored"] == 177 and full["new_failures"] == [], "exact full registry and count delta")
    require(full["actual_failures"] == baseline["expected_baseline_failures"] and full["panic_locations"] == baseline["panic_locations"] and full["same_panic_locations"] is True, "exact baseline identities and panic locations")
    require(full["pins"][str((census.OUT / "hashline").relative_to(HERE))] == native["sha256"], "full suite binary binding")
    for case in ("outer-produce", "outer-fresh", "scaled-produce", "scaled-fresh"):
        report = evidence.load(census.OUT / (case + ".qualification.json"))
        require(report["status"] == "FIXED_COMPACT_NATIVE_TEST_PASS" and report["case"] == case and report["pins"][str((census.OUT / "hashline").relative_to(HERE))] == native["sha256"], "same binary producer/fresh evidence: " + case)
    artifact = evidence.load(census.OUT / "artifact.qualification.json")
    require(artifact["status"] == "COMPLETE_NATIVE_COMPACT_TOKEN_ARTIFACT_AND_SOURCE_PREIMAGE_AUDIT_PASS" and artifact["independent_complete_wire_CFS_M_PCS_replay_established"] is False, "artifact-only evidence boundary")
    require(len(artifact["modes"]) == 2 and {r["mode"] for r in artifact["modes"]} == {"outer", "scaled"}, "two actual artifact modes")
    replays = {}
    for mode in ("outer", "scaled"):
        report = evidence.load(census.OUT / "replay" / (mode + ".qualification.json"))
        require(report["status"] == "EXACT_PUBLIC_COMPACT_TOKEN_SOURCE_WIRE_FS_M_PCS_REPLAY_PASS" and report["composition_mode"] == mode, "actual complete independent compact replay")
        require(report["projected_claims"] == 507 and report["source_block_private_descriptors"] == 434 and report["source_token_private_descriptors"] == 69 and report["captured_block_graphs_removed"] == 40 and report["ordered_boundary_joins"] == 3, "complete compact claim and graph census")
        require(report["late_tag_control_refused_atomically"] is True and report["host_requests_inside_leaf"] == 0, "late final tag refusal and caller transcript atomicity")
        actual = next(r for r in artifact["modes"] if r["mode"] == mode)
        require(report["serialized_bytes_bound"] == sum(r["bytes"] for r in actual["segments"]), "every serialized segment byte bound")
        require(report["fixture_model_binding"] == actual["model_binding"] and report["source_derived_schedule_digest"] == actual["schedule_digest"] and report["source_numeric_counter"] == actual["source_numeric_counter"], "native artifact and independent replay metadata parity")
        replays[mode] = report
    for name in ("fixture_model_binding", "source_derived_schedule_digest", "source_numeric_counter", "projected_claims", "source_block_private_descriptors", "source_token_private_descriptors"):
        require(replays["outer"][name] == replays["scaled"][name], "paired replay metadata: " + name)

    worker = evidence.load(identity.BINARY.parent / "binary.json")
    build = evidence.load(identity.OUT / "build.qualification.json")
    primitive = evidence.load(identity.OUT / "primitive.qualification.json")
    identities = evidence.load(identity.OUT / "identities.qualification.json")
    require(build["status"] == "SEPARATE_256MIB_BOUNDED_SAME_LIBRARY_WORKER_BUILD_PASS" and worker["new_native_protocol_code"] is False, "bounded cached worker build")
    require(worker["sha256"] == build["binary_sha256"] == primitive["binary_sha256"] == evidence.pin(identity.BINARY), "qualified worker binary binding")
    spec = json.loads(identity.SPEC.read_text())
    require(worker["source_sha256"] == sha(identity.SOURCE) and worker["library_sha256"] == spec["blake3_library_sha256"] and worker["rustc_version"] == spec["rustc_version"], "worker source/library/compiler binding")
    require(primitive["status"] == "SAME_BLAKE3_PRIMITIVE_256MIB_BOUND_KNOWN_ANSWERS_AND_STREAMING_PASS", "actual extended-bound primitive qualification")
    for key, expected in (("official_known_answers", 9), ("old_worker_compatible_stream_xof_cases", 30), ("above128MiB_segmentation_cases", 3), ("malformed_native_frames_refused", 9), ("max_input_bytes", 256 * 1024**2), ("fixed_native_stream_buffer_bytes", 65536)):
        require(primitive[key] == expected, "primitive coverage/bound: " + key)
    require(identities["status"] == "ALL_THREE_EXACT_PUBLIC_SYNTHETIC_NATIVE301_MODEL_IDENTITIES_INDEPENDENTLY_RECONSTRUCTED" and identities["native_cases_compared"] == 12, "actual three-profile independent model identities")
    profiles = identities["profiles"]
    require(len(profiles) == 3 and {r["profile"] for r in profiles} == set(RUNS), "exact independently reconstructed fixture inventory")
    admissions = {mode: evidence.load(HERE / "d78-native-admission346" / (mode + ".sanitized.json")) for mode in ("outer", "scaled")}
    for reconstructed in profiles:
        profile = reconstructed["profile"]
        require(reconstructed["native_cases_compared"] == 4 and reconstructed["native_test_synthetic_waiver"] is (profile != RUNG), "identity case count and synthetic waiver boundary")
        for mode, rows in admissions.items():
            require(len(rows) == 6, "actual admission observations")
            selected = [r for r in rows if r["profile"] == profile]
            require(len(selected) == 2 and {r["registry_checked"] for r in selected} == {False, True}, "paired native registry paths")
            for row in selected:
                require(row["model_identity"] == reconstructed["model_identity"] and row["run_profile"] == RUNS[profile] and row["model_test_synthetic_waiver"] is reconstructed["native_test_synthetic_waiver"], "independent identity/native parity: " + mode)

    # Manifest entries only: source188 also contains an unpinned FIFO.
    source_counts = {}
    for filename in ("SOURCE-d78-188.json", "SOURCE-d78-301.json", "SOURCE-d78-306.json", "SOURCE-d78-336.json", "SOURCE-d78-363.json"):
        manifest = evidence.load(HERE / filename)
        require(len(manifest["files"]) == 341, "exact source inventory")
        for name, expected in manifest["files"].items():
            path = HERE / manifest["source_root"] / name
            require(path.stat().st_size == expected["bytes"], "source byte length")
            evidence.pin(path, expected["sha256"])
        source_counts[filename] = len(manifest["files"])
    for directory in (census.OUT, identity.OUT):
        for path in sorted(directory.iterdir()):
            if path.is_file():
                evidence.pin(path)
    report = {
        "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "ACTUAL_S33_CORRECTION_SAME_BINARY_COMPACT_FULL_REPLAY_AND_THREE_MODEL_IDENTITIES_REHASHED_FOR_REVIEW",
        "previous_seal": "D78_INDEPENDENT_INTEGRATION_REVIEW_361.json",
        "pins_count": len(evidence.pins), "source_files_rehashed": source_counts,
        "guarded_stages": guards, "guarded_leaf_count": 17,
        "guard_command_record_retains_first_argv_entries": 8,
        "remaining_build_arguments_bound_by_fixed_controller_spec_and_launch_hashes": True,
        "host_escalated_bundle_invocations": 1, "new_host_requests_by_this_seal": 0,
        "automatic_postrun_finisher_used": automatic_launch.exists(),
        "same363binary_for_census_fullsuite_producer_and_fresh_verifiers": True,
        "historical347_and349_failures_preserved": True, "native_suite_green": False,
        "full_suite_counts": full["counts"], "baseline_failures_retained": full["actual_failures"],
        "per_replay_mode": {m: {k: r[k] for k in ("serialized_bytes_bound", "projected_claims", "captured_block_graphs_removed", "terminal_counter", "terminal_state", "late_tag_control_refused_atomically")} for m, r in replays.items()},
        "independently_reconstructed_model_identities": profiles,
        "native_identity_cases_compared": 12,
        "reviewer_authored_references": prior["reviewer_authored_references"],
        "latest_external_review_reference": "D78_EXTERNAL_REVIEW_REFERENCE_371.json",
        "latest_external_review_qualifies_this_package": False,
        "reviewer_scripts_counted_as_sol_independent_evidence": False,
        "owned_live_controllers_for_this_batch": [], "pending_host_approvals_for_this_batch": [],
        "goal_status": "active",
        "scope": "Actual evidence after original368/365/359 terminal0 and all17 distinct guards pass. Source363 changes only the S33 test built list, retaining scanner/exact registry/ASCII and separator checks. Four focused tests and the full registered suite pass the no-new-failure criterion with exactly three historical panics; the suite is not green. One363 Metal-enabled binary supplies census/fullsuite/complete public synthetic compact token proofs and fresh verifier processes. Both independent319 replays bind every saved segment byte and continuous FS/M/PCS with507 claims,40 captured block graphs removed and atomic late-tag refusal. Separate bounded cached standard BLAKE3 worker passes9 KAT/30 old-compatible XOF/3 large-stream self-consistency/9 framing controls;354 independently reconstructs all three public synthetic301 block/model identities matching12 native cases. BLAKE3 library trust is shared; large-stream self-consistency is not an independent algorithm oracle. This does not authenticate external checkpoints, establish generic/tied model admission, prove whole-view privacy/formal claims, run trained8B end-to-end or approve adoption/freeze. Historical294 noncompact evidence remains distinct. Main native/formal/Git/security/app/profile and common guard unchanged.",
        "remaining": ["P1 nonlinear/joint-view privacy and repeated-proof freshness", "external checkpoint/general native model admission and libm portability", "actual trained8B export/calibration/quality/fulltoken8B", "coordinator formal, production adoption and final user-approved freeze"],
        "pins": evidence.pins,
    }
    write_new(OUTPUT, report)
    print(json.dumps({k: report[k] for k in ("status", "pins_count", "guarded_leaf_count", "native_suite_green", "full_suite_counts", "native_identity_cases_compared")}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    if args.preflight:
        evidence, _ = preflight()
        print(json.dumps({"status": "POST_RUN_SEAL370_PREFLIGHT_PASS", "pins_rehashed": len(evidence.pins), "new_native_work_started": False, "runtime_success_claimed": False}))
    else:
        main()
