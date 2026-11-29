"""Run the six-crate suites and replay the three frozen receipts from an exact integrated /2 commit."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from candidate_spec import REVISION2_WORDS
from check_integration import NATIVE, SOL, TESTS, extract_sources, git
from check_speed_integration import CRATES, TAG, stage_suite_fixtures, suite_counts
from qualify_trained import run_guard
from replay_revision2 import ARCHIVE, SPEC
from run_trained import full_source_hash

MERGE = "178fb24679dfd867d659504b4caa22b85991f487"
RELEASE = SOL / "classifier/revision2_release"
PERMISSION_TEST = "private_block::token_io::cli_tests::pr4_17_the_prompt_never_goes_on_the_command_line"
PARAMETER_TEST = "private_block::block_compact::tests::b6b_v2_parameter_words_match_the_coordinator_text"
CRATE_SUITES = (("wide/native", []), ("zkp-core", []), ("multiproof", ["--features", "wide-rung"]),
                ("private-block-kernel", []), ("private-block-kernel-shaped", []))
BUILD = ["--release", "--offline", "--locked", "-j", "3"]


def read(path):
    return json.loads(path.read_bytes())


def source_check(commit, build_inputs):
    require(re.fullmatch(r"[0-9a-f]{40}", commit) and
            git("rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit, "exact integrated commit")
    git("merge-base", "--is-ancestor", MERGE, commit)
    manifest_raw = git("show", f"{commit}:{RELEASE}/W16B6B_V2_MANIFEST.json")
    manifest = json.loads(manifest_raw)
    expected = manifest["changed_sources"]
    require(build_inputs["integrated_base"] == manifest["qualification_integrated_base"] == MERGE and
            sha(SPEC) == manifest["approved_candidate_sha256"] and
            git("rev-parse", f"{MERGE}:{NATIVE}").decode().strip() == manifest["base_native_git_tree"] and
            sha256(git("show", f"{commit}:{RELEASE}/W16B6B_V2_NATIVE.patch")).hexdigest() == manifest["patch_sha256"],
            "qualified merge, candidate parameters and committed release patch")
    require(sha256((json.dumps(build_inputs, indent=2) + "\n").encode()).hexdigest() ==
            manifest["qualification_build_inputs_sha256"], "manifest was built from this qualification")
    changes = git("diff", "--no-renames", "--name-only", "-z", MERGE, commit, "--", NATIVE).decode().split("\0")
    require({name for name in changes if name} == set(expected),
            "entire native delta equals the reviewed /2 file set")
    files = git("ls-tree", "-r", "--name-only", "-z", commit, "--", *(NATIVE / n for n in CRATES)).decode()
    inventory = {str(Path(path).relative_to(NATIVE)): sha256(git("show", f"{commit}:{path}")).hexdigest()
                 for path in files.split("\0") if path}
    digest = sha256(json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(len(inventory) == manifest["native_file_count"] and
            digest == build_inputs["six_crate_inventory_sha256"] == manifest["post_patch_native_sha256"] and
            all(inventory.get(str(Path(path).relative_to(NATIVE))) == value for path, value in expected.items()),
            "every committed byte in all six crates agrees with the trained qualification")
    previous = git("ls-tree", "-r", "--name-only", MERGE, "--", NATIVE / "hashline/tests").decode().splitlines()
    tests = git("ls-tree", "-r", "--name-only", commit, "--", NATIVE / "hashline/tests").decode().splitlines()
    require(len(previous) == 27 and set(previous) <= set(tests) and
            all(path not in changes for path in previous), "original Hashline integration tests preserved")
    return {"commit": commit, "qualified_base": MERGE, "qualified_sources_sha256": digest,
            "release_manifest_sha256": sha256(manifest_raw).hexdigest(), "release_patch_sha256": manifest["patch_sha256"],
            "native_file_count": len(inventory), "native_changed_paths": sorted(filter(None, changes)),
            "prior_integration_tests_retained": len(previous)}, tests


def native_suites(run, native, tests, normal_env):
    cargo = ["cargo", "test", "--release", "--offline", "--no-fail-fast", "-j", "3",
             "--target-dir", native / "hashline/target"]
    main = [*normal_env, *cargo, "--locked", "--manifest-path", native / "hashline/Cargo.toml",
            "--features", "gpu-metal"]
    targets = [arg for path in tests for arg in ("--test", Path(path).stem)]
    suites = {}
    for name, filters, threads in (("integration", targets, 1), ("docs", ["--doc"], 1),
                                   ("lib-bins", ["--lib", "--bins"], 8)):
        raw = run("suite-hashline-" + name, [*main, *filters, "--", "--test-threads=" + str(threads)],
                  "gpu", 32, 64, 3600)
        suites["hashline-" + name] = suite_counts(raw)
        if name == "integration":
            actual = sorted(k.decode() for k in re.findall(rb"Running (?:[^\s]+/)?tests/([^\s]+\.rs) \(", raw))
            require(actual == sorted(Path(path).name for path in tests), "all committed integration binaries ran")
            suites["hashline-" + name]["targets"] = actual
    for crate, features in CRATE_SUITES:
        manifest = native / crate / "Cargo.toml"
        locked = ["--locked"] if manifest.with_name("Cargo.lock").exists() else []
        key = crate.replace("/", "-")
        raw = run("suite-" + key, [*normal_env, *cargo, *locked, "--manifest-path", manifest, *features,
                                   "--", "--test-threads=1"], "build", 12, 64, 3600)
        suites[key] = suite_counts(raw)
    return suites, main


def permission_probe(command):
    # The test deliberately asks the OS for a 0644 file. The 077 run is a controlled expected failure.
    results = {}
    for mask in (0o077, 0o022):
        process = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, umask=mask)
        raw = process.stdout
        success = f"test {PERMISSION_TEST} ... ok".encode() in raw
        if mask == 0o077:
            require(process.returncode == 101 and f"test {PERMISSION_TEST} ... FAILED".encode() in raw and
                    b"PR4-17: a prompt file readable by others was accepted" in raw, "expected 077 fixture failure")
        else:
            require(process.returncode == 0 and success, "intended 0644 refusal and 0600 acceptance under 022")
        results[format(mask, "03o")] = {"cargo_exit": process.returncode, "test_passed": success,
                                      "combined_output_sha256": sha256(raw).hexdigest()}
    return results


def check(commit, work, record_path, sources_only, build_inputs_path):
    os.umask(0o077)
    work = work.resolve()
    if build_inputs_path:
        require(sources_only, "a completed trained qualification record is required for every native replay")
        build_inputs = read(build_inputs_path)
    else:
        record_path = record_path.resolve(strict=True)
        record = read(record_path)
        inputs = record["qualification_inputs_and_crosschecks"]
        require(inputs["merge_commit"] == MERGE and inputs["chosen_spec_sha256"] == sha(SPEC),
                "qualification on the approved merge and specification")
        build_inputs = inputs["build_inputs"]
    evidence, tests = source_check(commit, build_inputs)
    work.mkdir(mode=0o700)
    metal, cpu = extract_sources(commit, work)
    for crate, use_metal in ((metal, True), (cpu, False)):
        require(full_source_hash(crate.parent, use_metal) == evidence["qualified_sources_sha256"],
                "fresh committed source and six local Cargo inputs")
    if not build_inputs_path:
        evidence["qualification_record_sha256"] = sha(record_path)
    (work / "REVISION2_SOURCE_CHECK.json").write_text(json.dumps(evidence, indent=2) + "\n")
    if sources_only:
        return evidence
    native = metal.parent.parent
    fixtures = stage_suite_fixtures(native, work)
    scratch = work / "suite-tmp"
    scratch.mkdir(mode=0o700)
    env = ["env", "HL_R13_LOADER_FIXTURES=" + str(fixtures), "TMPDIR=" + str(scratch), "RAYON_NUM_THREADS=8",
           "HL_GPU=0", "HL_GPU_REQUIRED=0", "HL_PB_ORACLE=0"]
    default_env = ["env", "-u", "HL_GPU", "-u", "HL_GPU_REQUIRED", "-u", "HL_PB_ORACLE",
                   "-u", "HL_FOLD", "-u", "HL_NO_FOLD"]
    normal = [*default_env, "/bin/sh", "-c", 'umask 022 && exec "$@"', "suite"]
    phases = {}

    def run(name, args, kind="cpu", need=12, cap=22, timeout=1200):
        phase = "v2-" + name
        stages = run_guard(work, phase, [*env, *args], kind=kind, need=need, cap=cap, timeout=timeout)
        raw = (work / (phase + ".log")).read_bytes()
        phases[name] = dict(stages, log_sha256=sha256(raw).hexdigest())
        return raw

    suites, main = native_suites(run, native, tests, normal)
    selected = (*TESTS, PARAMETER_TEST)
    out = run("registry-layout-golden-words", [*main, "--lib", "--", "--exact", "--test-threads=1",
                                              "--show-output", *selected], "build").decode().splitlines()
    require(all(f"test {test} ... ok" in out for test in selected), "all four named regression tests")
    golden = [line.split()[-1] for line in out if line.startswith("W16R2-GOLDEN W16R2_RUNG_H24 cpu ")]
    legacy_audit = json.loads(git("show", f"{TAG}:{SOL}/classifier/COMPATIBILITY_AUDIT.json"))
    require(golden == [legacy_audit["legacy_seeded_digest"]] and
            [line for line in out if line.startswith("W16B6B_V2_WHOLE_RUN=")] == ["W16B6B_V2_WHOLE_RUN=" + REVISION2_WORDS],
            "frozen legacy digest and precise approved /2 parameter clause")
    permission_args = ["cargo", "test", *BUILD, "--target-dir", metal.parent / "target", "--manifest-path", metal,
                       "--features", "gpu-metal", "--lib", PERMISSION_TEST, "--", "--exact", "--test-threads=1"]
    controls = json.loads(run("permission-control", [*default_env, sys.executable, "-IB", __file__,
                                                     "--permission-probe", *permission_args], "build"))
    old_controls = read(HERE / "D84_GATE_HARNESS_CONTROLS.json")
    permission_source = native / "hashline/src/private_block/token_io/cli_tests.rs"
    require(sha(permission_source) == old_controls["unchanged_test_sha256"] and
            all(controls[mask]["cargo_exit"] == old_controls["results"]["tag-" + mask]["cargo_exit"]
                for mask in ("077", "022")), "permission control reproduces the prior tag")
    hashes, replays = {}, {}
    v1 = read(HERE / "TRAINED_RESULT.json")
    for role, crate, features in (("metal", metal, ["--features", "gpu-metal"]), ("cpu", cpu, [])):
        target = crate.parent / "target"
        run("build-" + role, ["cargo", "build", *BUILD, "--manifest-path", crate, "--target-dir", target,
                               "--example", "zk60_classify", *features], "build")
        binary = target / "release/examples/zk60_classify"
        libs = subprocess.check_output(["otool", "-L", binary]).decode().splitlines()[1:]
        require(libs and any("Metal.framework" in lib for lib in libs) == (role == "metal"),
                "expected build linkage for " + role)
        hashes[role] = sha(binary)
        runner = [sys.executable, "-IB"]
        fresh = json.loads(run("revision2-" + role, [*runner, HERE / "replay_revision2.py", binary, work,
                                                   "--record", record_path]))
        compact = json.loads(run("revision1-" + role, [*runner, HERE / "replay_frozen.py", binary, work]))
        with tempfile.TemporaryDirectory(dir=work) as directory:
            legacy = json.loads(run("legacy-" + role, [*runner, REPO / SOL / "classifier/verify_legacy.py",
                                                       Path(directory) / "receipt", binary]))
        require(fresh["accepted"] and compact["accepted"] and legacy["verified"] and
                fresh["guest_binary_sha256"] == compact["guest_binary_sha256"] == legacy["verifier_sha256"] == hashes[role] and
                fresh["archive_sha256"] == record["archive_sha256"] and compact["archive_sha256"] == v1["archive_sha256"] and
                legacy["proof_bytes"] == 669_561_472 and fresh["frames"] == compact["frames"] == legacy["legacy_frames_rehashed"] == 28,
                "all three public receipts accepted by " + role)
        replays[role] = {"revision2": fresh, "revision1": compact, "W16R2": legacy}
    require(hashes["metal"] != hashes["cpu"], "independent rebuilt executables")
    frozen_binary = REPO / "ops/zkp-mvp/candidate/w16b6b-20261129/zk60_classify"
    frozen = json.loads(run("original-guest-refusal", [sys.executable, "-IB", HERE / "replay_revision2.py",
                          frozen_binary, work, "--record", record_path, "--original-v1-guest"]))
    require(not frozen["accepted"] and frozen["guest_binary_sha256"] == v1["guest_binary_sha256"], "frozen /1 guest refusal")
    evidence.update(cargo_suites=suites, named_checks=selected, legacy_seeded_digest=golden[0],
                    permission_control=controls, permission_source_sha256=sha(permission_source),
                    tag_permission_control_sha256=sha(HERE / "D84_GATE_HARNESS_CONTROLS.json"), guarded_phases=phases,
                    rebuilt_binary_sha256=hashes, accepted_receipts=replays, frozen_guest_refusal=frozen,
                    qualification_binary_sha256={k: record[k] for k in ("prover_binary_sha256", "guest_binary_sha256")},
                    qualification_archive_sha256=sha(ARCHIVE))
    (work / "REVISION2_INTEGRATION_GATE.json").write_text(json.dumps(evidence, indent=2) + "\n")
    return evidence


if __name__ == "__main__":
    if sys.argv[1:2] == ["--permission-probe"]:
        print(json.dumps(permission_probe(sys.argv[2:])))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("commit")
        parser.add_argument("work", type=Path, help="new private directory for detached source, builds and receipts")
        parser.add_argument("--record", type=Path, default=HERE / "REVISION2_TRAINED_RESULT.json")
        parser.add_argument("--sources-only", action="store_true")
        parser.add_argument("--build-inputs", type=Path, help="qualification build manifest for a source-only preflight")
        args = parser.parse_args()
        report = check(args.commit, args.work, args.record, args.sources_only, args.build_inputs)
        print(json.dumps({"commit": report["commit"], "six_crate_sha256": report["qualified_sources_sha256"],
                          "replays_complete": "accepted_receipts" in report}))
