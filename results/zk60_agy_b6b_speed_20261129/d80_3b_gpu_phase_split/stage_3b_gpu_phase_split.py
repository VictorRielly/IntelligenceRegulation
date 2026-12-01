"""Stage, resident-service runner, and plan for the test-only 3B installed-profile (W16R2) Metal GPU phase split.

Runs through the resident W16R2 service (`--lanes 1 --lane-threads 8 --witness-cache-gib 16`)
with one NDJSON request so witnesses are retained across seal and proof exactly as in D65
(Claude 03:05:42Z). `stage` and `plan` do NOT build or execute any prover or GPU workload.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "ops/zkp-mvp").is_dir())
sys.path.insert(0, str(ROOT / "apps/proven-media"))
from proven_media.classifier_cli import CONTEXT as DEPLOYMENT_CONTEXT
from proven_media.w16r2_runtime import FLAG as W16R2_FLAG, NATIVE_SETTINGS as W16R2_NATIVE_SETTINGS

NATIVE_REL = Path("ops/zkp-mvp/gpu-metal")
CRATES = (
    "hashline",
    "wide",
    "multiproof",
    "zkp-core",
    "private-block-kernel",
    "private-block-kernel-shaped",
)
PATCH = HERE / "d80_3b_gpu_phase_trace_test_only.patch"
ANALYZER = HERE / "analyze_3b_gpu_phases.py"
GUARD = ROOT / "scripts/zk60_resource_guard.py"
SCRIPT = Path(__file__).resolve()

ANCHOR_COMMIT = "944936f35d0db17d9fc10c8076f6634642a54b82"
EXPECTED_NATIVE_SHA256 = "ca51c5fce79168e0d9fd4c44cf1383e3c8e87c6ed9f798cf2e64d99931fc4b9e"
POLICY = "shieldstral-1.0-3b-moderate-sexual/1"
LANES = 1
LANE_THREADS = 8
WITNESS_CACHE_GIB = 16


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inventory(native_root):
    rows = {}
    for crate in CRATES:
        for p in sorted((native_root / crate).rglob("*")):
            if p.is_file() and "target" not in p.relative_to(native_root).parts:
                rows[p.relative_to(native_root).as_posix()] = sha(p.read_bytes())
    return rows


def record_hash(inv):
    return sha(json.dumps(inv, sort_keys=True, separators=(",", ":")).encode())


def resident_prover_env(run_dir, trace_prefix, models_dir, base_env=None):
    """Build sanitized resident-service environment inheriting exact D65 W16R2 NATIVE_SETTINGS.

    Strips ambient HL_*/DYLD_*/A26_FIXED_* knobs so no unrelated shell state leaks in.
    """
    src_env = os.environ if base_env is None else base_env
    env = {k: v for k, v in src_env.items() if not k.startswith(("HL_", "DYLD_", "A26_FIXED_"))}
    env.update(W16R2_NATIVE_SETTINGS)
    env.update(
        HL_GPU="1",
        HL_GPU_REQUIRED="1",
        HL_PB_ORACLE="0",
        HL_PB_TIMING="0",
        HL_OWNER_PRIVATE_DIR=str(run_dir / "diagnostics"),
        HL_A27_GPU_TRACE=str(trace_prefix),
        ZK60_MODELS=str(models_dir),
    )
    return env


def stage(work, commit, allow_other_tree=False):
    require(not work.exists(), f"stage work dir must be fresh: {work}")
    require(DEPLOYMENT_CONTEXT == "zk60-classify-verdict", f"unexpected deployment context: {DEPLOYMENT_CONTEXT!r}")
    full_commit = subprocess.check_output(
        ["git", "-C", str(ROOT), "rev-parse", "--verify", f"{commit}^{{commit}}"], text=True
    ).strip()
    work.mkdir(parents=True, mode=0o700)
    src_root = work / "src"
    src_root.mkdir(mode=0o700)

    cmd = ["git", "-C", str(ROOT), "archive", full_commit, "--"] + [
        (NATIVE_REL / c).as_posix() for c in CRATES
    ]
    p1 = subprocess.Popen(cmd, stdout=subprocess.PIPE)
    subprocess.check_call(["tar", "-x", "-C", str(src_root)], stdin=p1.stdout)
    p1.wait()
    require(p1.returncode == 0, "git archive failed")

    native = src_root / NATIVE_REL
    before_inv = inventory(native)
    before_hash = record_hash(before_inv)
    if not allow_other_tree:
        require(
            before_hash == EXPECTED_NATIVE_SHA256,
            f"base native inventory {before_hash} != expected Batch 3 {EXPECTED_NATIVE_SHA256}",
        )

    subprocess.check_call(["git", "apply", "--check", str(PATCH.resolve())], cwd=src_root)
    subprocess.check_call(["git", "apply", str(PATCH.resolve())], cwd=src_root)
    subprocess.check_call(["git", "apply", "-R", "--check", str(PATCH.resolve())], cwd=src_root)

    after_inv = inventory(native)
    after_hash = record_hash(after_inv)
    changed = sorted(p for p, h in after_inv.items() if before_inv.get(p) != h)
    expected_changed = sorted([
        "hashline/src/gpu/metal.rs",
        "hashline/src/gpu/mod.rs",
        "hashline/src/private_block/protocol.rs",
        "hashline/src/private_block/token_io/classify_cli.rs",
        "hashline/src/private_block/token_io/classify_run.rs",
        "hashline/src/private_block/token_io/stage_in_c.rs",
        "hashline/src/private_block/token_io/stage_out_c.rs",
    ])
    require(changed == expected_changed, f"unexpected changed paths: {changed}")

    meta = dict(
        test_only=True,
        scope="Test-only 3B installed-profile (W16R2) resident-service Metal GPU phase-split overlay. Never shipped.",
        base_commit=full_commit,
        base_native_sha256=before_hash,
        patched_native_sha256=after_hash,
        patch_sha256=sha(PATCH.read_bytes()),
        analyzer_sha256=sha(ANALYZER.read_bytes()),
        deployment_context=DEPLOYMENT_CONTEXT,
        w16r2_flag=W16R2_FLAG,
        resident_service_args=dict(
            lanes=LANES,
            lane_threads=LANE_THREADS,
            witness_cache_gib=WITNESS_CACHE_GIB,
            requests=1,
        ),
        inherited_d65_native_settings=dict(sorted(W16R2_NATIVE_SETTINGS.items())),
        intentional_differences_vs_d65_stream=dict(
            lanes="1 (single isolated request for phase split; D65 matched stream used 6 concurrent lanes)",
            HL_GPU_REQUIRED="1 (fail-closed GPU check; D65 stream used 0)",
            HL_A27_GPU_TRACE="enabled (hardware GPUStartTime/GPUEndTime per completed command buffer)",
        ),
        changed_paths={p: after_inv[p] for p in changed},
        launched=False,
    )
    with (work / "PHASE_SPLIT_INPUTS.json").open("x") as f:
        json.dump(meta, f, indent=2, sort_keys=True)
        f.write("\n")
    return meta


def run_serve(work, export_dir, fixture_dir, models_dir):
    """Execute one guarded 1-lane resident W16R2 NDJSON request (called under `--class gpu` guard)."""
    job_path = os.environ.get("ZK60_GUARD_JOB")
    run_id = os.environ.get("ZK60_GUARD_RUN_ID")
    locks = {x for x in os.environ.get("ZK60_GUARD_HELD_LOCKS", "").split(",") if x}
    require(bool(job_path and run_id and "heavy" in locks), "run-serve must execute inside `--class gpu` resource guard")
    job = json.loads(Path(job_path).read_bytes())
    require(job.get("class") == "gpu" and job.get("run_id") == run_id, "active resource guard must be `--class gpu`")

    meta = json.loads((work / "PHASE_SPLIT_INPUTS.json").read_bytes())
    native = work / "src" / NATIVE_REL
    require(record_hash(inventory(native)) == meta["patched_native_sha256"], "staged source hash mismatch")
    exe = work / "target-metal/release/examples/zk60_classify"
    require(exe.is_file(), f"built zk60_classify binary missing: {exe}")
    require(b"Metal.framework" in subprocess.check_output(["otool", "-L", str(exe)]), "binary must link Metal.framework")

    trace_dir = work / "trace"
    trace_dir.mkdir(mode=0o700, exist_ok=True)
    run_dir = work / "run"
    run_dir.mkdir(mode=0o700, exist_ok=True)
    (run_dir / "public").mkdir(mode=0o700, exist_ok=True)
    trace_prefix = trace_dir / "w16r2_3b"

    # Copy content.ids with strict 0600 mode required by classify_serve::content_of
    src_ids = fixture_dir / "content.ids"
    local_ids = run_dir / "content.ids"
    shutil.copyfile(src_ids, local_ids)
    os.chmod(local_ids, 0o600)
    require(sha(local_ids.read_bytes()) == sha(src_ids.read_bytes()), "copied content.ids digest mismatch")

    req_obj = dict(
        id="d80-3b-phase-1req",
        content_file=str(local_ids.resolve()),
        policy=POLICY,
        chunk=0,
        seq_dir=str((fixture_dir / "activations/chunk").resolve()),
        out=str((run_dir / "public/receipt").resolve()),
        owner_dir=str((run_dir / "owner").resolve()),
    )
    ndjson_in = (json.dumps(req_obj, separators=(",", ":")) + "\n").encode()

    env = resident_prover_env(run_dir, trace_prefix, models_dir)
    cmd = [
        str(exe),
        "serve",
        W16R2_FLAG,
        "--export", str(export_dir),
        "--tables", str(export_dir / "token_io"),
        "--policies", POLICY,
        "--label", DEPLOYMENT_CONTEXT,
        "--lanes", str(LANES),
        "--lane-threads", str(LANE_THREADS),
        "--witness-cache-gib", str(WITNESS_CACHE_GIB),
    ]
    serve_log = run_dir / "serve.log"
    serve_err = run_dir / "serve.stderr.log"
    with serve_log.open("xb") as out_f, serve_err.open("xb") as err_f:
        proc = subprocess.run(cmd, input=ndjson_in, env=env, stdout=out_f, stderr=err_f)
    require(proc.returncode == 0, f"zk60_classify serve exited with rc={proc.returncode}")

    traces = sorted(trace_dir.glob("w16r2_3b.*.tsv"))
    require(len(traces) == 1, f"expected exactly 1 GPU trace TSV in {trace_dir}, got {len(traces)}")
    return dict(
        binary_sha256=sha(exe.read_bytes()),
        source_sha256=meta["patched_native_sha256"],
        guard_run_id=run_id,
        trace_file=traces[0].name,
        trace_sha256=sha(traces[0].read_bytes()),
        serve_log_sha256=sha(serve_log.read_bytes()),
        receipt_dir="run/public/receipt",
    )


def plan(work, export_dir, fixture_dir, models_dir):
    meta = json.loads((work / "PHASE_SPLIT_INPUTS.json").read_bytes())
    native = work / "src" / NATIVE_REL
    require(record_hash(inventory(native)) == meta["patched_native_sha256"], "staged source hash mismatch")
    guards = work / "guards"
    guards.mkdir(mode=0o700, exist_ok=True)
    trace_dir = work / "trace"
    trace_dir.mkdir(mode=0o700, exist_ok=True)
    run_dir = work / "run"
    run_dir.mkdir(mode=0o700, exist_ok=True)
    (run_dir / "public").mkdir(mode=0o700, exist_ok=True)

    target_dir = work / "target-metal"
    trace_prefix = trace_dir / "w16r2_3b"

    build_cmd = [
        sys.executable, "-IB", str(GUARD), "run",
        "--class", "build", "--label", "d80-3b-gpu-phase-build",
        "--need-gib", "8", "--cap-gib", "20", "--max-secs", "900",
        "--log", str(guards / "build.log"),
        "--result-json", str(guards / "build.json"),
        "--",
        "cargo", "build", "--release", "--locked", "--offline", "-j", "3",
        "--no-default-features", "--features", "gpu-metal",
        "--manifest-path", str(native / "hashline/Cargo.toml"),
        "--target-dir", str(target_dir),
        "--example", "zk60_classify",
    ]
    serve_cmd = [
        sys.executable, "-IB", str(GUARD), "run",
        "--class", "gpu", "--label", "d80-3b-gpu-phase-serve-1req",
        "--need-gib", "24", "--cap-gib", "48", "--max-secs", "900",
        "--log", str(guards / "serve.log"),
        "--result-json", str(guards / "serve.json"),
        "--",
        sys.executable, "-IB", str(SCRIPT), "run-serve",
        str(work),
        "--export", str(export_dir),
        "--fixture", str(fixture_dir),
        "--models", str(models_dir),
    ]
    analyze_cmd = [
        sys.executable, "-IB", str(ANALYZER),
        f"{trace_prefix}.<PID>.tsv",
        "--serve-log", str(run_dir / "serve.log"),
        "--guard-json", str(guards / "serve.json"),
        "--require-complete",
        "--out-json", str(work / "D80_3B_GPU_PHASE_SPLIT.json"),
        "--out-md", str(work / "D80_3B_GPU_PHASE_SPLIT.md"),
    ]
    return dict(
        inputs_sha256=sha((work / "PHASE_SPLIT_INPUTS.json").read_bytes()),
        deployment_context=DEPLOYMENT_CONTEXT,
        w16r2_flag=W16R2_FLAG,
        resident_service_args=dict(lanes=LANES, lane_threads=LANE_THREADS, witness_cache_gib=WITNESS_CACHE_GIB, requests=1),
        inherited_d65_native_settings=dict(sorted(W16R2_NATIVE_SETTINGS.items())),
        guest_verify_target=str(run_dir / "public/receipt"),
        launched=False,
        commands=dict(build=build_cmd, serve_1req=serve_cmd, analyze_template=analyze_cmd),
    )


def main():
    os.umask(0o077)
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="mode", required=True)
    ps = sub.add_parser("stage")
    ps.add_argument("work", type=Path)
    ps.add_argument("--commit", default=ANCHOR_COMMIT)
    ps.add_argument("--allow-other-tree", action="store_true")

    for name in ("plan", "run-serve"):
        sp = sub.add_parser(name)
        sp.add_argument("work", type=Path)
        sp.add_argument("--export", type=Path, required=True)
        sp.add_argument("--fixture", type=Path, required=True)
        sp.add_argument("--models", type=Path, required=True)

    a = p.parse_args()
    if a.mode == "stage":
        out = stage(a.work.resolve(), a.commit, a.allow_other_tree)
    elif a.mode == "plan":
        out = plan(a.work.resolve(strict=True), a.export.resolve(strict=True), a.fixture.resolve(strict=True), a.models.resolve(strict=True))
    else:
        out = run_serve(a.work.resolve(strict=True), a.export.resolve(strict=True), a.fixture.resolve(strict=True), a.models.resolve(strict=True))
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
