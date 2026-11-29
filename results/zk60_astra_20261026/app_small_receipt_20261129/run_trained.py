"""Build the selected candidate twice, prove the garden fixture and qualify a fresh public packet."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from candidate_spec import REVISION2_WORDS, read_candidate, revision_for_fixture
from qualify_trained import qualify, run_guard

SOL = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier"


def assemble(work, preparer, integrated_base=None):
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(work))
    builds = []
    for role in ("prover-source", "guest-source"):
        dest = work / role
        # Sol's preparers import sibling modules using normal script path semantics.
        args = [sys.executable, "-B", str(preparer), str(dest)]
        if integrated_base:
            args.extend(["--integrated-base", integrated_base])
        subprocess.run(args, env=env, check=True, cwd=work)
        crate = dest / "hashline"
        for path in ("Cargo.toml", "src/private_block/wire/compact.rs", "src/private_block/block_compact.rs"):
            require((crate / path).is_file(), "assembled native W16B6B source")
        builds.append(crate)
    return builds


def source_hash(crate):
    # For /2 the assembler includes all three detached dependencies beside hashline.
    # In /1 its sibling zkp-core is a link to the native checkout.
    digest = hashlib.sha256()
    assembly = crate.parent
    for name in ("hashline", "zkp-core", "wide", "multiproof"):
        root = assembly / name
        if not root.is_dir():
            continue
        for directory, subdirs, files in os.walk(root):
            subdirs[:] = sorted(d for d in subdirs if d not in {"target", ".git"})
            for file in sorted(files):
                path = Path(directory) / file
                digest.update(path.relative_to(assembly).as_posix().encode() + b"\0")
                digest.update(bytes.fromhex(sha(path)))
    return digest.hexdigest()


def full_source_hash(crate, metal):
    root = crate.parent
    names = ("hashline", "zkp-core", "wide", "multiproof", "private-block-kernel", "private-block-kernel-shaped")
    args = ["cargo", "metadata", "--offline", "--locked", "--format-version", "1", "--filter-platform",
            "aarch64-apple-darwin", "--manifest-path", crate / "Cargo.toml"]
    if metal:
        args.extend(["--features", "gpu-metal"])
    packages = json.loads(subprocess.check_output(args))["packages"]
    local = {Path(p["manifest_path"]).resolve() for p in packages if p["source"] is None}
    expected = {(root / ("wide/native" if name == "wide" else name) / "Cargo.toml") for name in names}
    require(local == expected, "all six Cargo inputs belong to this independent source assembly")
    inventory = {p.relative_to(root).as_posix(): sha(p) for name in names for p in (root / name).rglob("*")
                 if p.is_file() and "target" not in p.relative_to(root).parts}
    return hashlib.sha256(json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def check_revision_words(work, crate):
    test = "private_block::block_compact::tests::b6b_v2_parameter_words_match_the_coordinator_text"
    cmd = ["cargo", "test", "--offline", "--locked", "--release", "-j", "3",
           "--manifest-path", crate / "Cargo.toml", "--features", "gpu-metal",
           "--lib", test, "--", "--exact", "--show-output"]
    run_guard(work, "revision-words", cmd, kind="build", need=8, cap=16, timeout=900)
    lines = (work / "revision-words.log").read_bytes().splitlines()
    prefix = b"W16B6B_V2_WHOLE_RUN="
    produced = [line.removeprefix(prefix) for line in lines if line.startswith(prefix)]
    require(produced == [REVISION2_WORDS.encode("ascii")], "native /2 whole-run text before proving")


def main(args):
    os.umask(0o077)
    work = args.destination.resolve()
    if not work.exists():
        work.mkdir(mode=0o700, parents=True)
    require(work.is_dir() and not any(work.iterdir()), "new or empty destination")
    require(not work.stat().st_mode & 0o077, "owner-only destination")
    preparer = args.prepare.resolve(strict=True)
    spec_path = args.candidate_spec.resolve(strict=True) if args.candidate_spec else None
    candidate = read_candidate(spec_path)
    if spec_path:
        frozen = REPO / "ops/zkp-mvp/candidate/w16b6b-20261129/classifier-receipt.tar"
        require(candidate == revision_for_fixture(frozen, candidate.w2_depth, candidate.w2_queries),
                "approved fixture parameters before proving")
        # Snapshot Claude's checked public geometry/description from outside the receipt.
        pinned = work / "EXPECTED_PROFILE.json"
        pinned.write_bytes(spec_path.read_bytes())
        require(read_candidate(pinned) == candidate, "approved profile snapshot")
        spec_path = pinned
    if args.integrated_base:
        require(spec_path and re.fullmatch(r"[a-f0-9]{40}", args.integrated_base) and
                subprocess.check_output(["git", "-C", REPO, "rev-parse", "--verify",
                                         args.integrated_base + "^{commit}"]).decode().strip() == args.integrated_base,
                "exact integrated native source commit for revision /2")
    prover, guest = assemble(work, preparer, args.integrated_base)
    digest = source_hash(prover)
    require(source_hash(guest) == digest, "independent builds have matching protocol sources")
    manifest = {"preparer": preparer.name, "preparer_sha256": sha(preparer),
                "assembled_source_sha256": digest, "expected_profile": candidate.profile, "fixture": "public garden, 52 tokens, sexual policy"}
    if args.integrated_base or args.expected_native_sha256:
        six = full_source_hash(prover, True)
        require(six == full_source_hash(guest, False), "all six prover and CPU guest crates are identical")
        if args.expected_native_sha256:
            require(six == args.expected_native_sha256, "full native tree matches the independently reviewed assembly")
        manifest.update(integrated_base=args.integrated_base, six_crate_inventory_sha256=six)
    (work / "BUILD_INPUTS.json").write_text(json.dumps(manifest, indent=2) + "\n")
    if args.prepare_only:
        return

    def build(kind, crate, metal):
        cmd = ["cargo", "build", "--release", "--offline", "-j", "3", "--manifest-path", crate / "Cargo.toml",
               "--example", "zk60_classify"]
        if args.integrated_base or args.expected_native_sha256:
            cmd.append("--locked")
        if metal:
            cmd += ["--features", "gpu-metal"]
        run_guard(work, kind, cmd, kind="build", need=8, cap=16, timeout=600)
        return crate / "target/release/examples/zk60_classify"

    author = build("build", prover, True)
    reader = build("guest-build", guest, False)
    if args.integrated_base:
        for binary, metal in ((author, True), (reader, False)):
            libs = subprocess.check_output(["otool", "-L", binary]).decode().splitlines()[1:]
            require(libs and any("Metal.framework" in lib for lib in libs) == metal, "linkage of independent /2 binaries")
    require(sha(author) != sha(reader) and sha(prover / "Cargo.lock") == sha(guest / "Cargo.lock"),
            "two independent native builds with matching dependency versions")
    if spec_path:
        check_revision_words(work, prover)
    run = [sys.executable, "-IB", HERE / "boundary_run.py"]
    flags = ["--profile", "b6b"]
    if spec_path:
        flags += ["--candidate-spec", spec_path]
    run_guard(work, "fixture", [*run,"fixture",work,author,*flags], need=40, cap=52, timeout=360)
    run_guard(work, "pin", [*run,"pin",work,reader,*flags])
    run_guard(work, "prove", [*run,"prove",work,author,*flags], kind="gpu", need=96, cap=140, timeout=2100)
    result = qualify(work, author, reader, spec_path)
    print(json.dumps({k: result[k] for k in ("profile","proof_bytes","archive_sha256","floor_bits","verdict")}))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("destination", type=Path)
    ap.add_argument("--prepare", type=Path, default=SOL / "prepare_candidate.py",
                    help="approved source assembler that writes DEST/hashline")
    ap.add_argument("--candidate-spec", type=Path, help="trusted /2 selector, W2 shape and complete approved parameter line")
    ap.add_argument("--integrated-base", help="full commit ID passed to the /2 assembler as its native base")
    ap.add_argument("--expected-native-sha256", help="SHA-256 of the sorted six-crate path-to-SHA-256 JSON inventory")
    ap.add_argument("--prepare-only", action="store_true", help="check both source assemblies without building or proving")
    main(ap.parse_args())
