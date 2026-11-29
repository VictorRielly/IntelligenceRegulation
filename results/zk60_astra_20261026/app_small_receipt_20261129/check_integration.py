"""Test the committed W16B6B/1 native tree against both frozen receipts on the pilot Mac."""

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
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from qualify_trained import run_guard

NATIVE = Path("ops/zkp-mvp/gpu-metal")
SOL = Path("results/zk60_sol_20261105_w16r3/b6b")
TESTS = (
    "private_block::w16r2_tests::w16r2_profiles_fix_rate_one_half_and_q_280_and_change_nothing_else",
    "private_block::block_compact::tests::b6b_is_additive_and_keeps_the_native_circuit_layout",
    "private_block::w16r2_tests::w16r2_rung_core_proves_and_verifies_and_its_golden_digest_is_pinned",
)


def git(*args):
    return subprocess.check_output(["git", "-C", REPO, *args])


def extract_sources(commit, work):
    crates = []
    with tempfile.TemporaryDirectory(dir=work) as temp:
        tar = Path(temp) / "sources.tar"
        git("archive", "--format=tar", "-o", tar, commit, "--", NATIVE)
        for role in ("prover-source", "guest-source"):
            root = work / role
            root.mkdir()
            with tarfile.open(tar, "r:") as archive:
                archive.extractall(root, filter="data")
            manifest = root / NATIVE / "hashline/Cargo.toml"
            cmd = ["cargo", "metadata", "--format-version", "1", "--offline", "--locked",
                   "--filter-platform", "aarch64-apple-darwin",
                   "--features", "gpu-metal", "--manifest-path", manifest]
            packages = json.loads(subprocess.check_output(cmd))["packages"]
            local = [Path(p["manifest_path"]).resolve() for p in packages if p["source"] is None]
            require(manifest in local and all(p.is_relative_to(root) for p in local),
                    "all local Cargo sources come from the selected commit")
            crates.append(manifest)
    return crates


def check(commit_ref, work):
    os.umask(0o077)
    commit = git("rev-parse", "--verify", commit_ref + "^{commit}").decode().strip()
    shape = git("show", f"{commit}:{NATIVE}/hashline/src/private_block/shape.rs")
    require(b"W16B6B_SHIELD_T128_H24" in shape, "commit must contain integrated W16B6B source")
    record_path = SOL / "classifier/W16B6B_V1_INTEGRATION.json"
    source_record = git("show", f"{commit}:{record_path}")
    source_files = json.loads(source_record)["patched_source_digests"]
    require(source_files and all(sha256(git("show", f"{commit}:{path}")).hexdigest() == digest
                                 for path, digest in source_files.items()), "committed source manifest")
    work = work.resolve()
    work.mkdir(mode=0o700)
    author, guest = extract_sources(commit, work)
    phases = {}
    env = ["env", "HL_GPU=0", "HL_GPU_REQUIRED=0", "HL_PB_ORACLE=0", "RAYON_NUM_THREADS=8"]
    flags = ["--offline", "--locked", "--release", "-j", "3"]

    def stage(name, command, kind="cpu"):
        phases[name] = run_guard(work, name, [*env, *command], kind=kind, need=12, cap=22, timeout=1200)

    stage("integration-tests", ["cargo", "test", *flags, "--manifest-path", author, "--target-dir",
                                 author.parent / "target", "--features", "gpu-metal",
                                 "--lib", "--", "--test-threads=1", "--show-output", "--exact", *TESTS], "build")
    lines = (work / "integration-tests.log").read_text().splitlines()
    require(all("test " + name + " ... ok" in lines for name in TESTS),
            "the branch ran and passed each registered compatibility test")
    golden = [match[1] for line in lines
              if (match := re.fullmatch(r"W16R2-GOLDEN W16R2_RUNG_H24 cpu ([0-9a-f]{64})", line))]
    original_digest = json.loads(git("show", f"{commit}:{SOL}/classifier/COMPATIBILITY_AUDIT.json"))["legacy_seeded_digest"]
    require(golden == [original_digest], "complete frozen W16R2 seeded digest")
    old = json.loads((HERE / "TRAINED_RESULT.json").read_bytes())
    outcomes = {}
    binaries = {}
    for role, manifest, features in (("prover", author, ["--features", "gpu-metal"]), ("guest", guest, [])):
        stage(role + "-build", ["cargo", "build", *flags, "--manifest-path", manifest, "--target-dir", manifest.parent / "target",
                                "--example", "zk60_classify", *features], "build")
        binary = manifest.parent / "target/release/examples/zk60_classify"
        binaries[role] = sha(binary)
        if role == "guest":
            linked = subprocess.check_output(["otool", "-L", binary]).decode().splitlines()[1:]
            require(linked and not any("Metal.framework" in line for line in linked), "CPU guest link libraries")
        compact = role + "-compact"
        stage(compact, [sys.executable, "-IB", HERE / "replay_frozen.py", binary, work])
        outcomes[compact] = json.loads((work / (compact + ".log")).read_bytes())
        require(outcomes[compact]["accepted"] and outcomes[compact]["archive_sha256"] == old["archive_sha256"]
                and outcomes[compact]["guest_binary_sha256"] == binaries[role], "frozen compact replay")
        legacy = role + "-legacy"
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            stage(legacy, [sys.executable, "-IB", REPO / SOL / "classifier/verify_legacy.py",
                           Path(tmp) / "receipt", binary])
        outcomes[legacy] = json.loads((work / (legacy + ".log")).read_bytes())
        require(outcomes[legacy]["legacy_frames_rehashed"] == 28 and outcomes[legacy]["verified"]
                and outcomes[legacy]["verifier_sha256"] == binaries[role], "frozen W16R2 replay")
    require(binaries["prover"] != binaries["guest"], "independent Metal and CPU binaries")
    packet = {field: old[field] for field in ("profile", "proof_bytes", "archive_bytes", "archive_sha256",
                                               "segment_sha256", "statement_bytes", "statement_sha256")}
    report = dict(commit=commit, verified_source_files=len(source_files),
                  source_manifest_sha256=sha256(source_record).hexdigest(),
                  tests=TESTS, legacy_seeded_digest=original_digest, guarded_phases=phases, receipts=outcomes, frozen_packet=packet,
                  rebuilt_binary_sha256=binaries, original_binary_sha256={
                      "prover": old["prover_binary_sha256"], "guest": old["guest_binary_sha256"]})
    (work / "INTEGRATION_GATE.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"commit": commit, "passed": True, "rebuilt_binary_sha256": binaries}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("commit", help="exact integrated Git commit supplied by the coordinator")
    parser.add_argument("destination", type=Path, help="new private scratch directory")
    args = parser.parse_args()
    check(args.commit, args.destination)
