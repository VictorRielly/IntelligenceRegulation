#!/usr/bin/env python3
"""Prepare actual complete compact-token receipt/capture tests,not launch them.

The existing cfg(test)ragged geometry is used under one new exact test-only
token run identity. Main/frozen source and production profile arrays stay
unchanged. Three isolated native files change: two cfg(test)admission branches
and appended test helpers. Actual ordinary proof/verifier/capture APIs remain.
"""
import datetime
import hashlib
import json
from pathlib import Path

from prepare_capture_index146 import item
from d78_public_transcript186 import require

HERE = Path(__file__).resolve().parent
SOURCE_SHA = "bb3be4194faf65f66a217e2bd5975778566db9c6202a634ddd2c3e9382d0a72f"
PROFILE = "hashline-zk-mr1/test-private-token-io-b3-ragged-t32-f3584-three-groups-development-only/1"
CONST = "RUN_PROFILE_TOKEN_IO_B3_RAGGED_306_TEST"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_helpers(original):
    factory = item(original, "fn fx_d78_rung(")
    replacements = [
        ("fx_d78_rung", "fx_d78_compact306"),
        ("shape::W16R3_RUNG_H24", "shape::W16R3_B3_RAGGED.profile"),
        ("range16_tests::case(seed,2)", "range16_tests::case(seed,3)"),
        ('assert_eq!(sh.accuracy_gate_shift,18,"the fixture must exercise C3\'s directGate18");',
         'assert_eq!(sh.accuracy_gate_shift,19);assert_eq!(sh.hidden,3584);assert!(super::super::b3_features::pieces(&sh).is_some());'),
        ("super::super::run::RUN_PROFILE_TOKEN_IO_W16R3_RUNG", "super::super::run::" + CONST),
        ("d78-token-rung-public-G18", "d78-token-compact-public-F3584-G19-three-groups"),
    ]
    for before, after in replacements:
        require(factory.count(before) >= 1, "compact factory replacement: " + before)
        factory = factory.replace(before, after)
    statement = item(original, "pub(super) fn statement(")
    before = 'let run_profile=if fx.sh.d78_bundle() {super::load::token_run_profile_of(&fx.sh)?}else{RUN_PROFILE_TOKEN_IO_RUNG_TC};'
    require(statement.count(before) == 1, "compact statement run selector")
    statement = statement.replace(before, "let run_profile=super::super::run::" + CONST + ";", 1).replace("fn statement(", "fn statement_compact306(", 1)
    prove = item(original, "pub(super) fn prove_pipe(").replace("fn prove_pipe(", "fn prove_pipe_compact306(", 1).replace("let st = statement(", "let st = statement_compact306(", 1)
    capture = item(original, "fn d78_capture_saved_token(").replace("fn d78_capture_saved_token(", "fn d78_capture_compact306(", 1)
    capture = capture.replace("Public synthetic D78 rung.", "Public synthetic compact D78 ragged fixture,three groups,test-only profile.")
    save = item(original, "fn d78_token_save_complete_at(")
    for before, after in (("d78_token_save_complete_at", "d78_compact_save_complete306"),
                          ("fx_d78_rung()", "fx_d78_compact306()"),
                          ("prove_pipe(", "prove_pipe_compact306("),
                          ("d78_capture_saved_token(", "d78_capture_compact306("),
                          ("public synthetic D78 rung G18; pinned deterministic native recipe", "public synthetic compact B3 ragged F3584 G19; three groups; exact test-only profile"),
                          ("D78-TOKEN-SAVED", "D78-COMPACT-SAVED")):
        require(before in save, "compact save replacement: " + before)
        save = save.replace(before, after)
    fresh = item(original, "fn d78_token_rung_saved_complete_run_verifies_in_fresh_process(")
    fresh = fresh.replace("d78_token_rung_saved_complete_run_verifies_in_fresh_process", "d78_compact_saved_complete306_verifies_fresh")
    fresh = fresh.replace("fx_d78_rung()", "fx_d78_compact306()").replace("let st=statement(", "let st=statement_compact306(")
    fresh = fresh.replace("let foreign=statement(", "let foreign=statement_compact306(").replace("D78-TOKEN-FRESH", "D78-COMPACT-FRESH")
    wrappers = r'''
#[test]
#[ignore="Complete public compact-token receipt/capture;fixed guard and fresh directory"]
fn d78_compact_produces_complete306(){d78_compact_save_complete306(&d78_token_fresh_dir());}

#[test]
fn d78_compact_profile_and_model306(){
 let fx=fx_d78_compact306();let tp=profile(&fx);
 let st=statement_compact306(&fx,([1;32],[2;32]),SelectorVariant::PublicRow).unwrap();
 assert_eq!(st.profile(),super::super::run::RUN_PROFILE_TOKEN_IO_B3_RAGGED_306_TEST);
 assert_eq!(st.sh().hidden,3584);assert_eq!(st.sh().accuracy_gate_shift,19);
 assert!(super::super::run::RunShape::new(fx.sh.clone(),2,super::super::run::RUN_PROFILE_TOKEN_IO_W16R3_RUNG).is_err());
 assert_eq!(tp.digest_under(st.profile()),st.tp.digest_under(st.profile()));
 eprintln!("D78-COMPACT-METADATA exact test profile,real shape/layout/model,three groups,G19,F3584,three pieces;production alias refused");
}
'''
    # Existing item extraction omits attributes; explicitly retain the fresh
    # verifier's test-only/ignored status so no suite starts a receipt read.
    return "\n// Public synthetic complete compact-token qualification only.\n" + factory + "\n" + statement + "\n" + prove + "\n" + capture + "\n" + save + "\n#[test]\n#[ignore=\"Fresh public-only compact receipt verifier;separate process after producer\"]\n" + fresh + "\n" + wrappers


def main():
    parent_path = HERE / "SOURCE-d78-188.json"
    require(sha(parent_path) == SOURCE_SHA, "compact receipt parent manifest")
    parent = json.loads(parent_path.read_text())
    out, manifest_path = HERE / "source-d78-306", HERE / "SOURCE-d78-306.json"
    require(not out.exists() and not manifest_path.exists(), "new compact receipt candidate paths exist")
    for name, pin in parent["files"].items():
        path = HERE / parent["source_root"] / name
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"], "compact receipt parent pin: " + name)
    changed = {}
    run_name = "hashline/src/private_block/run.rs"
    run = (HERE / parent["source_root"] / run_name).read_text()
    marker = "pub(crate) const TOKEN_IO_RUN_PROFILES:"
    require(run.count(marker) == 1, "compact test profile declaration boundary")
    run = run.replace(marker, '#[cfg(test)]\npub(crate) const ' + CONST + ': &str = "' + PROFILE + '";\n' + marker, 1)
    marker = "fn registered_block_shape(profile: &str, sh: &Shape) -> Option<Result<Shape, String>> {"
    require(run.count(marker) == 1, "compact test exact geometry registry boundary")
    branch = "\n    #[cfg(test)]\n    if profile == " + CONST + " {\n        return Some(Shape::accuracy_trained(super::shape::W16R3_B3_RAGGED.profile, &sh.norm_calibration(), sh.f_e, sh.accuracy_gate_shift));\n    }\n"
    run = run.replace(marker, marker + branch, 1)
    changed[run_name] = run
    token_name = "hashline/src/private_block/token_io/run.rs"
    token = (HERE / parent["source_root"] / token_name).read_text()
    old = "        if !super::super::run::TOKEN_IO_RUN_PROFILES.contains(&rs.profile()) {"
    new = "        let token_profile_is_registered=super::super::run::TOKEN_IO_RUN_PROFILES.contains(&rs.profile());\n        #[cfg(test)]\n        let token_profile_is_registered=token_profile_is_registered || rs.profile()==super::super::run::" + CONST + ";\n        if !token_profile_is_registered {"
    require(token.count(old) == 1, "compact test token-kind admission boundary")
    changed[token_name] = token.replace(old, new, 1)
    test_name = "hashline/src/private_block/token_io/tests.rs"
    original = (HERE / parent["source_root"] / test_name).read_text()
    changed[test_name] = original + test_helpers(original)
    for name in parent["files"]:
        target = out / name
        target.parent.mkdir(parents=True, exist_ok=True)
        raw = changed[name].encode() if name in changed else (HERE / parent["source_root"] / name).read_bytes()
        with target.open("xb") as f:
            f.write(raw)
    report = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "kind": "UNBUILT_TEST_ONLY_COMPLETE_COMPACT_TOKEN_CANDIDATE",
              "source_root": out.name, "parent": parent_path.name, "parent_sha256": SOURCE_SHA, "commit": parent["commit"],
              "files": {name: {"bytes": (out / name).stat().st_size, "sha256": sha(out / name)} for name in parent["files"]},
              "changed_files": list(changed), "test_profile": PROFILE, "generator": {Path(__file__).name: sha(Path(__file__))},
              "production_profile_array_unchanged": True, "native_runtime_qualified": False,
              "scope": "Preparation only. Existing test-onlyT32/d384/F3584raggedgeometry,3groups/G19,2blocks/fullIN+blocks+OUT,freshordinaryverifier/owners/retainedpublicreceiptandcapture. Original native constructors/prover/verifier/capture APIs retained. One exact cfg(test)run registry branch and one cfg(test)token-kind allowance;production token-profile array remains unchanged. Non-test token-kind condition is merely named by a local bool with same contains expression. Appended test helpers derive from frozen188fixture/proof/save/fresh routines. No source188/main source/151/templates/guard edit or production registration. No native build/proof launched;pending303validation and guarded batch preparation. Public inputs/owners/witnesses remain RAM-only;only accepted public receipt/capture artifacts are intended for retention."}
    with manifest_path.open("x") as f:
        json.dump(report, f, indent=2)
        f.write("\n")
    print(json.dumps({"status": "COMPLETE_COMPACT_TOKEN_TEST_CANDIDATE_PREPARED", "source_files": len(report["files"]), "changed_files": report["changed_files"], "native_build_or_host_requests": 0}))


if __name__ == "__main__":
    main()
