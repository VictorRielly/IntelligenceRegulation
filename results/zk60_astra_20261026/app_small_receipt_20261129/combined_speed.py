"""Qualify the first tiled CPU round together with the measured Metal wide encoder."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from compact_profile_overlay import before, instrument_workers, measured
from qualify_trained import run_guard
from run_compact_profile import candidate_digest
from trained_receipt import inspect_receipt

SOL = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier"
sys.path.insert(0, str(SOL / "d84"))
from prepare_batch_round import INTEGRATED_V1_BASE, apply_batch_round, materialize

GUEST = REPO / "ops/zkp-mvp/candidate/w16b6b-20261129/zk60_classify"
ROUND_PIN = "07f93701a796d498e148e5d5cb06edf507592198f4225b10d6e1224867920787"
ENCODER_PIN = "d079564bd1c838ab512e6659355f4c90997cfff3498d118314fa94544ae5f5a4"


def prepare(work, metal_root, round_record, replay_from=None):
    work.mkdir(mode=0o700)
    source = work / "source"
    source.mkdir()
    tag = materialize(work / "tag-source", INTEGRATED_V1_BASE).parent
    for name in ("zkp-core", "private-block-kernel", "private-block-kernel-shaped"):
        shutil.copytree(tag / name, source / name)
    for name, origin in (("hashline", metal_root / "src/hashline"), ("wide", metal_root / "b6b"),
                         ("multiproof", metal_root / "multiproof")):
        skip = ("target", "__pycache__", "classifier") if name == "wide" else ("target", "__pycache__")
        shutil.copytree(origin, source / name, ignore=shutil.ignore_patterns(*skip))
    encoder = source / "hashline/src/gpu/metal_wide.rs"
    require(sha(encoder) == ENCODER_PIN, "same tested Metal encoder as Lever 1")
    crate_names = {"zkp-core": "zkp-core", "private-block-kernel": "private-block-kernel",
                   "private-block-kernel-shaped": "private-block-kernel-shaped",
                   "zk60-b6b-opening-dev": "wide/native", "astra-column-multiproof": "multiproof"}
    for rel in ("hashline/Cargo.toml", "wide/native/Cargo.toml", "multiproof/Cargo.toml"):
        manifest = source / rel
        original = manifest.read_text()
        table = tomllib.loads(original)
        dependencies = table.get("dependencies", {}) | table.get("dev-dependencies", {})
        for name, dep in dependencies.items():
            if isinstance(dep, dict) and "path" in dep:
                dest = os.path.relpath(source / crate_names[name], manifest.parent)
                original = original.replace('path = "' + dep["path"] + '"', 'path = "' + dest + '"')
        manifest.write_text(original)
    apply_batch_round(source / "zkp-core", source / "wide")
    checked = json.loads(round_record.read_bytes())
    require(checked["candidate_tree_sha256"] == ROUND_PIN, "qualified unseeded round source")
    for name, digest in checked["changed_sources"].items():
        require(sha(source / name) == digest, f"byte-gated source {name}")
    metadata = json.loads(subprocess.check_output(["cargo", "metadata", "--format-version", "1",
        "--filter-platform", "aarch64-apple-darwin", "--locked", "--offline",
        "--manifest-path", source / "hashline/Cargo.toml"]))
    require(all(Path(p["manifest_path"]).resolve().is_relative_to(source)
                for p in metadata["packages"] if p["source"] is None), "all local dependencies are detached")
    production_digest = candidate_digest(source)
    if replay_from:
        expected = json.loads((replay_from / "source.json").read_bytes())
        require(expected["combined_tree_sha256"] == production_digest, "same uninstrumented source as timed prover")
        (work / "source.json").write_text(json.dumps(expected, indent=2) + "\n")
        print(production_digest)
        return
    instrument_workers(source / "zkp-core/src/kernel.rs")
    fold = source / "wide/row_fold.rs"
    for call in ("batch.round(&point, source_m)", "batch.round(&point, |r, c| message[r * batch.width + c])"):
        measured(fold, call, "first_batch_round")
    classify = source / "hashline/src/private_block/token_io/classify_run.rs"
    before(classify, "let (w_calls, w_chunks, w_rows, w_words, w_secs)",
           'eprintln!("B6B-COMBINED|a12={:?}|wide_fallbacks={}", crate::gpu::MetalTables::build_stats(), crate::gpu::metal_wide::metal_wide_fallbacks());')
    result = dict(gated_round_tree=ROUND_PIN, gated_round_sources=checked["changed_sources"],
                  metal_encoder_sha256=sha(encoder), base_tag_commit=INTEGRATED_V1_BASE,
                  combined_tree_sha256=production_digest, timed_tree_sha256=candidate_digest(source))
    (work / "source.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


def run(work, fixture):
    source = work / "source"
    inputs = json.loads((work / "source.json").read_bytes())
    require(candidate_digest(source) == inputs["timed_tree_sha256"], "unchanged combined timing sources")
    require(sha(GUEST) == json.loads((HERE / "TRAINED_RESULT.json").read_bytes())["guest_binary_sha256"],
            "retained CPU-only verifier")
    target = work / "target"
    common = ["--offline", "--locked", "--release", "-j", "3", "--features", "gpu-metal",
              "--manifest-path", source / "hashline/Cargo.toml", "--target-dir", target]
    run_guard(work, "combined-build", ["cargo", "build", *common, "--example", "zk60_classify"],
              kind="build", need=8, cap=16, timeout=600)
    request = work / "request"
    request.mkdir(mode=0o700)
    runner = [sys.executable, "-IB", HERE / "phase_benchmark.py"]
    run_guard(work, "combined-prove", ["env", "HL_B6B_WIDE_NTT=metal", *runner, "prove", "b6b", request,
              target / "release/examples/zk60_classify", fixture], kind="gpu", need=64, cap=100, timeout=1800)
    run_guard(work, "retained-verify", [*runner, "verify", "b6b", request, GUEST, fixture],
              kind="cpu", need=12, cap=18, timeout=360)
    census, _ = inspect_receipt(request / "public/receipt")
    (work / "census.json").write_text(json.dumps(census, indent=2) + "\n")
    print(json.dumps({k: census[k] for k in ("profile", "proof_bytes", "floor_bits", "verdict")}))


def replay(work):
    source = work / "source"
    inputs = json.loads((work / "source.json").read_bytes())
    require(candidate_digest(source) == inputs["combined_tree_sha256"], "unchanged uninstrumented combined tree")
    target = work / "cpu-target"
    run_guard(work, "cpu-build", ["cargo","build","--offline","--locked","--release","-j","3",
        "--manifest-path",source/"hashline/Cargo.toml","--target-dir",target,"--example","zk60_classify"],
        kind="build", need=8, cap=16, timeout=600)
    binary = target / "release/examples/zk60_classify"
    libraries = subprocess.check_output(["otool", "-L", binary], text=True).splitlines()[1:]
    require(libraries and all("Metal.framework" not in lib for lib in libraries), "CPU-only replay build")
    python = [sys.executable, "-IB"]
    run_guard(work, "frozen-compact", [*python, HERE/"replay_frozen.py", binary, work])
    run_guard(work, "frozen-legacy", [*python, SOL/"verify_legacy.py", work/"legacy-receipt", binary])
    compact, legacy = (json.loads((work/(name+".log")).read_bytes()) for name in ("frozen-compact","frozen-legacy"))
    require(compact["accepted"] and legacy["verified"] and compact["frames"] == legacy["legacy_frames_rehashed"] == 28,
            "both complete retained receipts accepted")
    require(compact["proof_bytes"] == 45_808_552 and legacy["proof_bytes"] == 669_561_472
            and compact["guest_binary_sha256"] == legacy["verifier_sha256"] == sha(binary), "pinned guest and receipts")
    guards = {}
    for stage in ("cpu-build","frozen-compact","frozen-legacy"):
        guard = json.loads((work/(stage+".guard.json")).read_bytes())
        guards[stage] = {k:guard[k] for k in ("run_id","ts_end","exit","child_wall_seconds","peak_rss_gib")}
    result = dict(combined_tree_sha256=inputs["combined_tree_sha256"], cpu_guest_sha256=sha(binary),
                  guards=guards, compact=compact, legacy=legacy)
    (work/"retained.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"frames": [compact["frames"], legacy["legacy_frames_rehashed"]], "cpu_guest_sha256":sha(binary)}))


if __name__ == "__main__":
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "run", "replay"))
    parser.add_argument("work", type=Path)
    parser.add_argument("--metal-root", type=Path)
    parser.add_argument("--round-record", type=Path)
    parser.add_argument("--fixture", type=Path)
    parser.add_argument("--replay-from", type=Path, help="Prepare the combined prover's exact uninstrumented source for CPU replay")
    args = parser.parse_args()
    if args.action == "prepare":
        prepare(args.work.resolve(), args.metal_root.resolve(strict=True), args.round_record.resolve(strict=True),
                args.replay_from.resolve(strict=True) if args.replay_from else None)
    elif args.action == "replay":
        replay(args.work.resolve(strict=True))
    else:
        run(args.work.resolve(strict=True), args.fixture.resolve(strict=True))
