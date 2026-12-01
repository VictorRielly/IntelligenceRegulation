#!/usr/bin/env python3
"""Seal the actual14-leaf compact pipeline; preserve failed auxiliary identity.

The original17-leaf scope and its withheld370seal remain failed. This seals
only completed365 evidence and explicitly retains the359/368/373 failure.
No native work or retry is launched by this operation.
"""
import datetime
import json
from pathlib import Path

import run_census_validation365 as census
import run_large_identity359 as identity
from seal_independent_review370 import Evidence, preflight, complete_controller, check_guard
from d78_public_transcript186 import require
from run_compact_batch329 import HERE, sha, write_new

OUTPUT = HERE / "D78_COMPACT_CRITICAL_INTEGRATION_375.json"


def main():
    require(not OUTPUT.exists(), "critical integration seal exists")
    evidence, prior = preflight()
    evidence.load(HERE / "D78_SEAL_PREPARATION_372.json")
    complete_controller(evidence, census)
    failures = {}
    for folder in ("d78-correction-bundle368/attempt-000", "d78-large-identity359/attempt-000", "d78-postrun-seal373"):
        terminal = evidence.load(HERE / folder / "terminal.json")
        require(terminal["exit"] == 1, "preserve actual failed aggregate/identity/finisher")
        failures[folder] = terminal
        for path in sorted((HERE / folder).iterdir()):
            if path.is_file():
                evidence.pin(path)
    require(not (HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_370.json").exists(), "do not create a full17leafsuccess claim")
    failed_guard = evidence.load(identity.OUT / "attempt-000/identities.guard.json")
    require(failed_guard["exit"] == failed_guard["child_rc"] == 1 and not failed_guard["guard_killed"] and not failed_guard.get("stragglers_killed"), "actual identity comparison failure, not resource failure")
    diagnostic = (identity.OUT / "attempt-000/identities.log").read_text()
    require("independent public synthetic identity differs from native301: outer:hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16r3/1" in diagnostic, "preserve exact Shield identity failure")
    auxiliary = {}
    for label, cls, need, cap, maximum, command in identity.commands()[:2]:
        row = evidence.load(identity.OUT / (label + ".guard.json"))
        require(row == evidence.load(identity.OUT / "attempt-000" / (label + ".guard.json")), "original auxiliary guard binding")
        auxiliary[label] = check_guard(row, cls, need, cap, maximum, command)
        evidence.load(identity.OUT / (label + ".qualification.json"))
    guards = {}
    for label, cls, need, cap, maximum, command in census.commands():
        row = evidence.load(census.OUT / (label + ".guard.json"))
        require(row == evidence.load(census.OUT / "attempt-000" / (label + ".guard.json")), "original critical guard binding")
        guards["census-" + label] = check_guard(row, cls, need, cap, maximum, command)
    require(len(guards) == 14 and len({r["run_id"] for r in guards.values()}) == 14, "14distinct actual critical guards")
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
    evidence.pin(Path(__file__).resolve())
    report = {
        "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "ACTUAL_COMPACT_CENSUS_FULL_REPLAY_REHASHED_LARGE_IDENTITY_FAILURE_PRESERVED",
        "previous_seal": "D78_INDEPENDENT_INTEGRATION_REVIEW_361.json",
        "pins_count": len(evidence.pins), "source_files_rehashed": source_counts,
        "guarded_stages": guards, "guarded_leaf_count": 14,
        "aggregate368_succeeded": False, "withheld370seal_created": False,
        "failed_controllers": failures, "auxiliary_successful_guards": auxiliary,
        "failed_identity_guard": {k:failed_guard[k] for k in ("run_id","exit","child_rc","child_wall_seconds","peak_rss_gib")},
        "native_suite_green": False, "full_suite_counts": full["counts"],
        "baseline_failures_retained": full["actual_failures"],
        "same363binary_for_census_fullsuite_producer_and_fresh_verifiers": True,
        "per_replay_mode": {m:{k:r[k] for k in ("serialized_bytes_bound","projected_claims","captured_block_graphs_removed","terminal_counter","terminal_state","late_tag_control_refused_atomically")} for m,r in replays.items()},
        "large_fixture_independent_identity_parity_established": False,
        "reviewer_authored_references": prior["reviewer_authored_references"],
        "latest_external_review_reference": "D78_EXTERNAL_REVIEW_REFERENCE_371.json",
        "latest_external_review_qualifies_this_package": False,
        "new_native_work_started": False, "host_requests": 0, "goal_status": "active",
        "scope": "Actual14leaf365critical evidence only:341file363source,CPU/Metalbuilds,4focusedtests,full1192testregistry with1012pass/3unchangedbaselinepanics/177ignored,4producer/freshnativechecks,artifactaudit andboth319continuouswire/FS/M/PCSreplays. Eachmode binds35312976serializedbytes/507claims/434block+69tokenprivate descriptors/40capturedblockgraphsremoved/3joins/atomiclate-tagrefusal. One copied363binary throughout. Original368aggregate and359auxiliary identity controller failed1at Shield modelidentity;373correctlywithheld370. New375does not turnthose failures into success. Auxiliary cached256MiBworkerbuild and9KAT/30compatibleXOF/3large-stream/9framing controls passed, but larger-modelidentityparity remains open. Complete compactM-rank,joint/nonlinear/repeated-proofprivacy,externalcheckpoint/generalorproductionmodeladmission,libmportability,actualtrained8Bendtoend,formal/adoption/freeze remain open. No newnative,guard,hostrequest,main/formal/Git/security/profile change. Historical294noncompactand361ordinaryadmission evidence remains distinct.",
        "pins": evidence.pins,
    }
    write_new(OUTPUT, report)
    print(json.dumps({k:report[k] for k in ("status","pins_count","guarded_leaf_count","full_suite_counts","aggregate368_succeeded","large_fixture_independent_identity_parity_established")}))


if __name__ == "__main__":
    main()
