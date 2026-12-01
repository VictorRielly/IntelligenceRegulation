#!/usr/bin/env python3
"""Exact-commit gate for size/w16b6j on the /2 integration gate pattern.

Reuses Astra's and Sol's staged helpers unchanged; writes only to the private
scratch work directory and `results/zk60_agy_b6b_speed_20261129/j_exact_commit_gate/`.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
ASTRA = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
SOL_D84 = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/d84"
SOL_JOINT = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/joint_boundary"
OUT_DIR = HERE / "j_exact_commit_gate"

sys.path.insert(0, str(SOL_D84))
sys.path.insert(0, str(ASTRA))
import batch3_archive_gate as archives
import check_revision2_integration as r2_gate
import joint_receipt_census as census
import joint_trained_request as j_req
import release_coin_checks as coins
import replay_frozen
import replay_revision2
from boundary_run import PILOT, require, sha
from candidate_spec import REVISION2_WORDS
from check_integration import NATIVE, SOL, TESTS, extract_sources, git
from check_speed_integration import CRATES, TAG, stage_suite_fixtures, suite_counts
from qualify_trained import run_guard
from run_trained import full_source_hash

BATCH3_MERGE = "fd7b309b4293ca6e4c34203a0175715996f34a84"
BASE_J_COMMIT = "26575600dfe4acbf66eb067ae8125a7fe80e9bac"
COMMIT_REL_MANIFEST = "results/zk60_sol_20261105_w16r3/b6b/classifier/joint_boundary/w16b6j_release/W16B6J_MANIFEST.json"
COMMIT_REL_PATCH = "results/zk60_sol_20261105_w16r3/b6b/classifier/joint_boundary/w16b6j_release/W16B6J_NATIVE.patch"
TEST_AUDIT_PATCH = "results/zk60_agy_b6b_speed_20261129/j_exact_commit_gate/W16B6J_TEST_AUDIT_FIX_ON_26575600D.patch"
TEST_AUDIT_PREFLIGHT = "results/zk60_agy_b6b_speed_20261129/j_exact_commit_gate/W16B6J_TEST_AUDIT_FIX_PREFLIGHT.json"
WIDE_TEST_PATCH = "results/zk60_agy_b6b_speed_20261129/j_exact_commit_gate/W16B6J_WIDE_TEST_FIX_ON_B557F3083.patch"
WIDE_TEST_PREFLIGHT = "results/zk60_agy_b6b_speed_20261129/j_exact_commit_gate/W16B6J_WIDE_TEST_FIX_PREFLIGHT.json"
ALLOWED_CFG_TEST_FILES = {
    "hashline/src/private_block/hash_domain_tests.rs",
    "hashline/src/private_block/run_capture.rs",
    "hashline/src/private_block/s24_tests.rs",
    "hashline/src/private_block/s25_tests.rs",
    "hashline/src/private_block/w16r2_tests.rs",
    "wide/row_fold/native/tests.rs",
}
NAMES = [f"segment-{i:03d}.bin" for i in range(28)] + ["statement/statement.json"]
BUILD = ["--release", "--offline", "--locked", "-j", "3"]
J_GEOM_TEST = "private_block::token_io::classify_joint::tests::geometry_and_joint_allowance_match_the_independent_model"
J_SEL_TEST = "private_block::token_io::classify_cli::w16r2::joint_profile_uses_its_own_run_selector_and_the_revision_two_block"
J_PARAM_TEST = "private_block::token_io::classify_cli::joint_trained_guest_renders_approved_52_token_parameters"


def read(path: Path):
    return json.loads(path.read_bytes())


def write_portable(path: Path, obj):
    raw = (json.dumps(obj, indent=2, allow_nan=False) + "\n").encode()
    require(re.search(rb"/(?:Users|private|tmp)/", raw) is None, f"portable record {path.name} leaked local path")
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_bytes(raw)
    tmp.replace(path)
    return sha256(raw).hexdigest()


def _six_crate_inv(commit: str):
    files = git("ls-tree", "-r", "--name-only", "-z", commit, "--", *(NATIVE / c for c in CRATES)).decode()
    inv = {str(Path(p).relative_to(NATIVE)): sha256(git("show", f"{commit}:{p}")).hexdigest()
           for p in files.split("\0") if p}
    inv_digest = sha256(json.dumps(inv, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    return inv, inv_digest


def source_check(commit: str, qual_record: dict):
    require(re.fullmatch(r"[0-9a-f]{40}", commit) and
            git("rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit,
            "exact J branch commit")
    git("merge-base", "--is-ancestor", BATCH3_MERGE, commit)
    git("merge-base", "--is-ancestor", BASE_J_COMMIT, commit)

    manifest_raw = git("show", f"{commit}:{COMMIT_REL_MANIFEST}")
    patch_raw = git("show", f"{commit}:{COMMIT_REL_PATCH}")
    manifest = json.loads(manifest_raw)
    expected_changed = manifest["changed_sources"]

    require(sha256(patch_raw).hexdigest() == manifest["patch_sha256"] == qual_record["source"]["patch_sha256"],
            "committed W16B6J_NATIVE.patch matches audited qualification")
    require(manifest["native_sha256"] == qual_record["source"]["native_sha256"],
            "manifest six-crate hash matches trained qualification")

    # 1. Verify base J commit (26575600d) matches trained qualification exactly.
    base_changes = [p for p in git("diff", "--no-renames", "--name-only", "-z", BATCH3_MERGE, BASE_J_COMMIT, "--", NATIVE).decode().split("\0") if p]
    base_rel = {str(Path(p).relative_to(NATIVE)) for p in base_changes}
    require(base_rel == set(expected_changed), "exact 29-file native delta on base J commit vs Batch 3 merge")
    base_inv, base_digest = _six_crate_inv(BASE_J_COMMIT)
    require(base_digest == manifest["native_sha256"] == qual_record["source"]["native_sha256"],
            "base J commit six-crate inventory equals trained qualification")
    require(all(base_inv.get(k) == v for k, v in expected_changed.items()), "every base J changed native file hash matches")

    # 2. Verify commit adds ONLY the 6 strictly #[cfg(test)]-gated files over base J commit.
    audit_changes = [p for p in git("diff", "--no-renames", "--name-only", "-z", BASE_J_COMMIT, commit, "--", NATIVE).decode().split("\0") if p]
    audit_rel = {str(Path(p).relative_to(NATIVE)) for p in audit_changes}
    require(audit_rel == ALLOWED_CFG_TEST_FILES, f"only the 6 reviewed #[cfg(test)] files may differ from {BASE_J_COMMIT}")

    pb_rs = git("show", f"{commit}:{NATIVE}/hashline/src/private_block.rs").decode()
    hd_rs = git("show", f"{commit}:{NATIVE}/hashline/src/private_block/hash_domain.rs").decode()
    wn_rs = git("show", f"{commit}:{NATIVE}/wide/row_fold/native.rs").decode()
    cfg_test_proofs = {
        "hashline/src/private_block/hash_domain_tests.rs": '#[cfg(test)]\n#[path = "hash_domain_tests.rs"]' in hd_rs,
        "hashline/src/private_block/run_capture.rs": "#[cfg(test)]\nmod run_capture;" in pb_rs,
        "hashline/src/private_block/s24_tests.rs": "#[cfg(test)]\nmod s24_tests;" in pb_rs,
        "hashline/src/private_block/s25_tests.rs": "#[cfg(test)]\nmod s25_tests;" in pb_rs,
        "hashline/src/private_block/w16r2_tests.rs": "#[cfg(test)]\nmod w16r2_tests;" in pb_rs,
        "wide/row_fold/native/tests.rs": "#[cfg(test)]\nmod tests;" in wn_rs,
    }
    require(all(cfg_test_proofs.values()), "all 6 changed files strictly #[cfg(test)]-gated")

    inv, inv_digest = _six_crate_inv(commit)
    require(len(inv) == len(base_inv) == 358, "six-crate file count unchanged (358)")
    unchanged_base = {k: v for k, v in base_inv.items() if k not in ALLOWED_CFG_TEST_FILES}
    unchanged_cur = {k: v for k, v in inv.items() if k not in ALLOWED_CFG_TEST_FILES}
    require(unchanged_base == unchanged_cur and len(unchanged_cur) == 352,
            "all 352 non-test-fix six-crate files (100% of production files) byte-identical to qualified J")
    unchanged_sha = sha256(json.dumps(unchanged_cur, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    audit_patch_raw = git("show", f"{commit}:{TEST_AUDIT_PATCH}")
    audit_preflight_raw = git("show", f"{commit}:{TEST_AUDIT_PREFLIGHT}")
    wide_patch_raw = git("show", f"{commit}:{WIDE_TEST_PATCH}")
    wide_preflight_raw = git("show", f"{commit}:{WIDE_TEST_PREFLIGHT}")
    wide_preflight = json.loads(wide_preflight_raw)
    require(sha256(wide_patch_raw).hexdigest() == wide_preflight["patch_sha256"] and
            inv_digest == wide_preflight["source_identity_check"]["patched_six_crate_sha256"] and
            unchanged_sha == wide_preflight["source_identity_check"]["unchanged_352_six_crate_files_sha256"],
            "committed wide test-fix patch & preflight bind exact commit inventory")

    changes = [p for p in git("diff", "--no-renames", "--name-only", "-z", BATCH3_MERGE, commit, "--", NATIVE).decode().split("\0") if p]
    rel_changes = {str(Path(p).relative_to(NATIVE)) for p in changes}

    prior_tests = git("ls-tree", "-r", "--name-only", BATCH3_MERGE, "--", NATIVE / "hashline/tests").decode().splitlines()
    cur_tests = git("ls-tree", "-r", "--name-only", commit, "--", NATIVE / "hashline/tests").decode().splitlines()
    require(len(prior_tests) == 27 and set(prior_tests) <= set(cur_tests) and
            all(p not in changes for p in prior_tests), "all 27 original hashline integration tests retained")

    return dict(
        commit=commit,
        base_j_commit=BASE_J_COMMIT,
        batch3_merge=BATCH3_MERGE,
        native_git_tree=git("rev-parse", f"{commit}:{NATIVE}").decode().strip(),
        committed_six_crate_sha256=inv_digest,
        qualified_sources_sha256=base_digest,
        unchanged_352_six_crate_sha256=unchanged_sha,
        test_audit_patch_sha256=sha256(audit_patch_raw).hexdigest(),
        test_audit_preflight_sha256=sha256(audit_preflight_raw).hexdigest(),
        wide_test_patch_sha256=sha256(wide_patch_raw).hexdigest(),
        wide_test_preflight_sha256=sha256(wide_preflight_raw).hexdigest(),
        test_only_changed_cfg_test_files=sorted(audit_rel),
        changed_production_files_since_qualified_j=0,
        release_manifest_sha256=sha256(manifest_raw).hexdigest(),
        release_patch_sha256=sha256(patch_raw).hexdigest(),
        native_file_count=len(inv),
        native_changed_paths=sorted(rel_changes),
        prior_integration_tests_retained=len(prior_tests),
    ), cur_tests


def replay_j_archive(binary: Path, archive_tar: Path, qual_record: dict, scratch: Path):
    require(sha(archive_tar) == qual_record["archive_sha256"], "archived J receipt matches qualification SHA-256")
    spec = j_req.settings()
    pin = qual_record["fixture"]["trained_identity"]
    with tempfile.TemporaryDirectory(dir=scratch) as td:
        tmp = Path(td)
        packet = tmp / "j-receipt"
        packet.mkdir(mode=0o700)
        with tarfile.open(archive_tar, "r:") as tar:
            require(tar.getnames() == NAMES and all(m.isreg() for m in tar.getmembers()), "J archive inventory")
            tar.extractall(packet, filter="data")
        receipt = census.inspect_receipt(packet, spec["profile"], spec["qualified_input_request_parameter_line"])
        require(receipt["proof_bytes"] == qual_record["receipt"]["proof_bytes"] and
                receipt["segment_sha256"] == qual_record["receipt"]["segment_sha256"] and
                receipt["statement_sha256"] == qual_record["receipt"]["statement_sha256"],
                "extracted J archive bytes match qualification")
        event, _ = j_req.native(tmp, "j-replay", binary, "verify", spec["flag"], j_req.check_args(packet, pin), "classified")
        require(event["event"] == "classified" and event["trained_statement_identity"] == pin and
                event["policy"] == j_req.base.POLICY and event["verdict"] == "not-flagged" and
                event["whole_run_floor_bits"] == 97 and event["chunk"] == 0 and event["chunks"] == 1,
                "J archive verified by rebuilt binary")
        return dict(
            accepted=True,
            guest_binary_sha256=sha(binary),
            archive_sha256=sha(archive_tar),
            statement_sha256=receipt["statement_sha256"],
            proof_bytes=receipt["proof_bytes"],
            frames=28,
            trained_statement_identity=pin,
            verdict=event["verdict"],
            whole_run_floor_bits=event["whole_run_floor_bits"],
            verify_seconds=event["verify_seconds"],
        )


def replay_frozen_v2_guest_refuses_j(frozen_v2_guest: Path, archive_tar: Path, qual_record: dict, scratch: Path):
    require(sha(archive_tar) == qual_record["archive_sha256"], "archived J receipt matches qualification")
    j_pin = qual_record["fixture"]["trained_identity"]
    v2_pin = archives.expected()["/2"]["trained_identity"]
    with tempfile.TemporaryDirectory(dir=scratch) as td:
        tmp = Path(td)
        packet = tmp / "j-receipt"
        packet.mkdir(mode=0o700)
        with tarfile.open(archive_tar, "r:") as tar:
            require(tar.getnames() == NAMES and all(m.isreg() for m in tar.getmembers()), "J archive inventory")
            tar.extractall(packet, filter="data")
        # 1. Under J selector: frozen /2 guest does not support J selector -> refused / nonzero exit.
        t_j = j_req.invoke_native(tmp, "v2guest-jflag", frozen_v2_guest, "verify",
                                  j_req.settings()["flag"], j_req.check_args(packet, j_pin))
        raw_j = (tmp / "v2guest-jflag.native.log").read_text(errors="replace")
        require(t_j["exit"] != 0 and '"event":"classified"' not in raw_j,
                "frozen /2 guest must refuse J selector")
        # 2. Under /2 selector: frozen /2 guest reaches canonical statement refusal.
        ev_v2, _ = j_req.native(tmp, "v2guest-v2flag", frozen_v2_guest, "verify",
                                "--dev-w16b6b-v2-public-content-only", j_req.check_args(packet, v2_pin), "refused")
        require(ev_v2["command"] == "classify-verify" and j_req.CANONICAL in ev_v2["error"],
                "frozen /2 guest refuses J receipt under /2 selector by canonical statement")
        return dict(
            accepted=False,
            frozen_v2_guest_sha256=sha(frozen_v2_guest),
            j_selector_exit=t_j["exit"],
            v2_selector_refusal="canonical statement differs",
        )


def cross_selector_refusals(j_guest: Path, archive_tar: Path, qual_record: dict, scratch: Path):
    pins = archives.expected()
    j_pin = qual_record["fixture"]["trained_identity"]
    j_flag = j_req.settings()["flag"]
    rows = {}
    with tempfile.TemporaryDirectory(dir=scratch) as td:
        tmp = Path(td)
        j_packet = tmp / "j-receipt"
        j_packet.mkdir(mode=0o700)
        with tarfile.open(archive_tar, "r:") as tar:
            require(tar.getnames() == NAMES and all(m.isreg() for m in tar.getmembers()), "J archive inventory")
            tar.extractall(j_packet, filter="data")

        for profile, flag in (("W16R2", "--dev-w16r2-public-content-only"),
                              ("/1", replay_frozen.FLAG),
                              ("/2", "--dev-w16b6b-v2-public-content-only")):
            label = archives.ARCHIVES[profile]
            if profile == "W16R2":
                old_dir = tmp / "legacy"
                subprocess.run([sys.executable, "-IB", archives.OLD, old_dir, j_guest],
                               check=True, stdout=subprocess.DEVNULL)
                old_packet = old_dir / "receipt"
                old_pin = read(PILOT / "native/c0.sexual.native.json")["verified"]["trained_statement_identity"]
            else:
                tarpath = replay_frozen.FROZEN if profile == "/1" else replay_revision2.ARCHIVE
                require(sha(tarpath) == pins[profile]["archive_sha256"], "frozen archive pin")
                old_packet = tmp / f"frozen-{label}"
                old_packet.mkdir(mode=0o700)
                with tarfile.open(tarpath, "r:") as tar:
                    require(tar.getnames() == NAMES and all(m.isreg() for m in tar.getmembers()), "frozen inventory")
                    tar.extractall(old_packet, filter="data")
                old_pin = pins[profile]["trained_identity"]

            ev1, _ = j_req.native(tmp, f"{label}-J-on-prior", j_guest, "verify", flag,
                                  j_req.check_args(j_packet, old_pin), "refused")
            require(ev1["command"] == "classify-verify" and j_req.CANONICAL in ev1["error"],
                    f"J receipt refused under {flag}")
            ev2, _ = j_req.native(tmp, f"{label}-prior-on-J", j_guest, "verify", j_flag,
                                  j_req.check_args(old_packet, j_pin), "refused")
            require(ev2["command"] == "classify-verify" and j_req.CANONICAL in ev2["error"],
                    f"{profile} receipt refused under {j_flag}")
            rows[profile] = {
                "J-on-prior": dict(selector=flag, expected_identity=old_pin, reason="canonical statement differs"),
                "prior-on-J": dict(selector=j_flag, expected_identity=j_pin, reason="canonical statement differs"),
            }
    return dict(j_guest_sha256=sha(j_guest), refusals=rows)


def run_gate(commit: str, work: Path, qual_json: Path, archive_tar: Path, frozen_v2_guest: Path, sources_only: bool):
    os.umask(0o077)
    work = work.resolve()
    qual_json = qual_json.resolve(strict=True)
    archive_tar = archive_tar.resolve(strict=True)
    frozen_v2_guest = frozen_v2_guest.resolve(strict=True)

    qual_record = read(qual_json)
    evidence, tests = source_check(commit, qual_record)
    evidence["qualification_record_sha256"] = sha(qual_json)
    evidence["qualification_archive_sha256"] = sha(archive_tar)

    if not work.exists():
        work.mkdir(mode=0o700)
    require(not work.stat().st_mode & 0o077 and not work.is_relative_to(REPO), "owner-only private scratch")

    metal_manifest = work / "prover-source" / NATIVE / "hashline/Cargo.toml"
    cpu_manifest = work / "guest-source" / NATIVE / "hashline/Cargo.toml"
    if not metal_manifest.exists():
        metal, cpu = extract_sources(commit, work)
    else:
        metal, cpu = metal_manifest, cpu_manifest

    for crate, use_metal in ((metal, True), (cpu, False)):
        require(full_source_hash(crate.parent, use_metal) == evidence["committed_six_crate_sha256"],
                "fresh committed source agrees with exact committed six-crate inventory")

    write_portable(work / "W16B6J_SOURCE_CHECK.json", evidence)
    if sources_only:
        return evidence

    native = metal.parent.parent
    fixtures = work / "loader-fixtures"
    if not fixtures.exists():
        fixtures = stage_suite_fixtures(native, work)
    scratch = work / "suite-tmp"
    scratch.mkdir(mode=0o700, exist_ok=True)

    base_env = ["env", "HL_R13_LOADER_FIXTURES=" + str(fixtures), "TMPDIR=" + str(scratch),
                "RAYON_NUM_THREADS=8", "HL_GPU=0", "HL_GPU_REQUIRED=0", "HL_PB_ORACLE=0"]
    default_env = ["env", "-u", "HL_GPU", "-u", "HL_GPU_REQUIRED", "-u", "HL_PB_ORACLE",
                   "-u", "HL_FOLD", "-u", "HL_NO_FOLD"]
    normal = [*default_env, "/bin/sh", "-c", 'umask 022 && exec "$@"', "suite"]
    phases = {}

    def run(name, args, kind="cpu", need=12, cap=22, timeout=1200):
        phase = "j-" + name
        guard_path = work / (phase + ".guard.json")
        log_path = work / (phase + ".log")
        if guard_path.is_file() and log_path.is_file():
            g = read(guard_path)
            if g.get("exit") == 0 and g.get("child_rc") == 0 and not g.get("guard_killed"):
                raw = log_path.read_bytes()
                phases[name] = dict(
                    run_id=g["run_id"],
                    guard_sha256=sha(guard_path),
                    child_wall_seconds=g["child_wall_seconds"],
                    peak_rss_gib=g["peak_rss_gib"],
                    peak_vram_mib=g.get("peak_vram_mib"),
                    ts_end=g["ts_end"],
                    log_sha256=sha256(raw).hexdigest(),
                )
                return raw
        g = run_guard(work, phase, [*base_env, *args], kind=kind, need=need, cap=cap, timeout=timeout)
        raw = log_path.read_bytes()
        phases[name] = dict(
            run_id=g["run_id"],
            guard_sha256=sha(guard_path),
            child_wall_seconds=g["child_wall_seconds"],
            peak_rss_gib=g["peak_rss_gib"],
            peak_vram_mib=g.get("peak_vram_mib"),
            ts_end=g["ts_end"],
            log_sha256=sha256(raw).hexdigest(),
        )
        return raw

    # 1. Clean Metal & no-Metal rebuilds from exact commit 26575600d
    rebuilt_hashes = {}
    rebuilt_bins = {}
    for role, crate, features in (("metal", metal, ["--features", "gpu-metal"]), ("cpu", cpu, [])):
        target = crate.parent / "target"
        run("build-" + role, ["cargo", "build", *BUILD, "--no-default-features", "--manifest-path", crate,
                              "--target-dir", target, "--example", "zk60_classify", *features], "build")
        binary = target / "release/examples/zk60_classify"
        libs = subprocess.check_output(["otool", "-L", binary]).decode().splitlines()[1:]
        require(libs and any("Metal.framework" in lib for lib in libs) == (role == "metal"),
                "expected build linkage for " + role)
        rebuilt_hashes[role] = sha(binary)
        rebuilt_bins[role] = binary
    require(rebuilt_hashes["metal"] != rebuilt_hashes["cpu"], "two independent rebuilt executables")

    # 2. Seeded-coin absence on exact commit 26575600d source AND both rebuilt binaries
    release_coins = coins.release_evidence(work, commit, rebuilt_hashes)

    # 3. Full 8 Cargo suites + named regression tests + ignored J trained parameter check + PR4-17 permission control
    suites, main = r2_gate.native_suites(run, native, tests, normal)
    selected = (*TESTS, r2_gate.PARAMETER_TEST, J_GEOM_TEST, J_SEL_TEST)
    out = run("registry-layout-golden-words", [*main, "--lib", "--", "--exact", "--test-threads=1",
                                               "--show-output", *selected], "build").decode().splitlines()
    require(all(f"test {t} ... ok" in out for t in selected), "all six named regression tests passed")
    golden = [line.split()[-1] for line in out if line.startswith("W16R2-GOLDEN W16R2_RUNG_H24 cpu ")]
    legacy_audit = json.loads(git("show", f"{TAG}:{SOL}/classifier/COMPATIBILITY_AUDIT.json"))
    require(golden == [legacy_audit["legacy_seeded_digest"]] and
            [line for line in out if line.startswith("W16B6B_V2_WHOLE_RUN=")] == ["W16B6B_V2_WHOLE_RUN=" + REVISION2_WORDS],
            "frozen legacy digest and approved /2 parameter clause preserved")

    from boundary_run import local_export
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS
    j_param_out = run(
        "joint-parameter-words",
        ["env", f"ZK60_JOINT_TEST_GUEST_EXPORT={local_export('verify')}", f"ZK60_MODELS={NATIVE_MODELS}",
         *main, "--lib", "--", "--exact", "--ignored", "--test-threads=1", "--show-output", J_PARAM_TEST],
        "cpu",
    ).decode().splitlines()
    require(f"test {J_PARAM_TEST} ... ok" in j_param_out, "J trained 52-token guest parameter words test passed")

    perm_args = ["cargo", "test", *BUILD, "--no-default-features", "--target-dir", metal.parent / "target",
                 "--manifest-path", metal, "--features", "gpu-metal", "--lib", r2_gate.PERMISSION_TEST,
                 "--", "--exact", "--test-threads=1"]
    perm_controls = json.loads(run("permission-control",
                                   [*default_env, sys.executable, "-IB", str(ASTRA / "check_revision2_integration.py"),
                                    "--permission-probe", *perm_args], "build"))
    old_controls = read(ASTRA / "D84_GATE_HARNESS_CONTROLS.json")
    perm_src = native / "hashline/src/private_block/token_io/cli_tests.rs"
    require(sha(perm_src) == old_controls["unchanged_test_sha256"] and
            all(perm_controls[m]["cargo_exit"] == old_controls["results"]["tag-" + m]["cargo_exit"]
                for m in ("077", "022")), "PR4-17 permission control matches prior tag")

    # 4. Archive replays on BOTH rebuilt Metal and rebuilt CPU executables (J + W16R2 + /1 + /2)
    pins = archives.expected()
    replays = {}
    runner = [sys.executable, "-IB"]
    for role in ("metal", "cpu"):
        binary = rebuilt_bins[role]
        j_rep = json.loads(run("replay-j-" + role,
                               [*runner, str(Path(__file__).resolve()), "--replay-j",
                                str(binary), str(archive_tar), str(qual_json), str(work)], "cpu"))
        v2_rep = json.loads(run("replay-v2-" + role,
                                [*runner, str(ASTRA / "replay_revision2.py"), str(binary), str(work)], "cpu"))
        v1_rep = json.loads(run("replay-v1-" + role,
                                [*runner, str(ASTRA / "replay_frozen.py"), str(binary), str(work)], "cpu"))
        with tempfile.TemporaryDirectory(dir=work) as td:
            w16_rep = json.loads(run("replay-w16r2-" + role,
                                     [*runner, str(REPO / SOL / "classifier/verify_legacy.py"),
                                      str(Path(td) / "receipt"), str(binary)], "cpu"))
        require(j_rep["accepted"] and j_rep["guest_binary_sha256"] == rebuilt_hashes[role], "J archive accepted by " + role)
        archives.result("/2", v2_rep, pins["/2"], rebuilt_hashes[role])
        archives.result("/1", v1_rep, pins["/1"], rebuilt_hashes[role])
        archives.result("W16R2", w16_rep, pins["W16R2"], rebuilt_hashes[role])
        replays[role] = {"J": j_rep, "/2": v2_rep, "/1": v1_rep, "W16R2": w16_rep}

    # 5. Frozen /2 guest refuses J + rebuilt J CPU guest refuses all 6 cross-selector pairings
    frozen_v2_refusal = json.loads(run("frozen-v2-guest-refuses-j",
                                       [*runner, str(Path(__file__).resolve()), "--frozen-v2-refuses-j",
                                        str(frozen_v2_guest), str(archive_tar), str(qual_json), str(work)], "cpu"))
    require(frozen_v2_refusal["accepted"] is False, "frozen /2 guest refused J")

    cross_refusals = json.loads(run("cross-selector-refusals",
                                    [*runner, str(Path(__file__).resolve()), "--cross-refusals",
                                     str(rebuilt_bins["cpu"]), str(archive_tar), str(qual_json), str(work)], "cpu"))

    evidence.update(
        status="passed",
        scope="Exact-commit J gate (builds, 8 native suites, named checks, PR4-17, 8 archive replays, frozen /2 guest refusal, 6 cross-selector refusals, seeded-coin absence). Sol v4 real-caller fixed-coin parity is recorded separately.",
        rebuilt_binary_sha256=rebuilt_hashes,
        qualification_binary_sha256=qual_record["builds"],
        release_coin_checks=release_coins,
        cargo_suites=suites,
        named_checks=list(selected),
        legacy_seeded_digest=golden[0],
        permission_control=perm_controls,
        permission_source_sha256=sha(perm_src),
        accepted_receipts=replays,
        frozen_v2_guest_refuses_j=frozen_v2_refusal,
        cross_selector_refusals=cross_refusals,
        guarded_phases=phases,
    )
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    h_work = write_portable(work / "W16B6J_EXACT_COMMIT_GATE.json", evidence)
    h_out = write_portable(OUT_DIR / "W16B6J_EXACT_COMMIT_GATE.json", evidence)
    require(h_work == h_out, "matching exact-commit gate digest")
    return dict(commit=commit, status="passed", gate_sha256=h_out,
                rebuilt_binary_sha256=rebuilt_hashes,
                suite_totals={k: (v["passed"], v["failed"], v["ignored"]) for k, v in suites.items()})


def main():
    if sys.argv[1:2] == ["--replay-j"]:
        binary, tar_p, qual_p, scratch = map(Path, sys.argv[2:6])
        print(json.dumps(replay_j_archive(binary, tar_p, read(qual_p), scratch)))
        return
    if sys.argv[1:2] == ["--frozen-v2-refuses-j"]:
        guest, tar_p, qual_p, scratch = map(Path, sys.argv[2:6])
        print(json.dumps(replay_frozen_v2_guest_refuses_j(guest, tar_p, read(qual_p), scratch)))
        return
    if sys.argv[1:2] == ["--cross-refusals"]:
        guest, tar_p, qual_p, scratch = map(Path, sys.argv[2:6])
        print(json.dumps(cross_selector_refusals(guest, tar_p, read(qual_p), scratch)))
        return

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("commit")
    p.add_argument("work", type=Path)
    p.add_argument("--qual-json", type=Path, required=True)
    p.add_argument("--archive-tar", type=Path, required=True)
    p.add_argument("--frozen-v2-guest", type=Path, required=True)
    p.add_argument("--sources-only", action="store_true")
    a = p.parse_args()
    out = run_gate(a.commit, a.work, a.qual_json, a.archive_tar, a.frozen_v2_guest, a.sources_only)
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
