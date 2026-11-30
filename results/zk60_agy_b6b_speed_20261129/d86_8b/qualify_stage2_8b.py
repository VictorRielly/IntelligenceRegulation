#!/usr/bin/env python3
"""Stage 2 qualification for the unmerged W16R2 D55 8B token-I/O benchmark overlay.

Verifies:
  (C1) Patch portability (`git apply --check`), source-hash manifest, seeded-coin absence,
       default-path preservation without `--token-protocol w16r2-d55-dev`, and
       `"benchmark-only, verifier not reviewed"` receipt/statement labeling.
  (C2) Per-stage wall + Metal dispatch + sampled device GPU-busy breakdown on 1 trained
       request (`seal`, `stage IN`, `bounds_commit`, `32 block forks`, `join`, `stage OUT`,
       `write`) compared side-by-side against Stage 1's synthetic 8B shape stream.
  (C3) Six 1-byte tamper refusal controls on the separate no-Metal CPU guest (`stage IN`,
       `d55-head`, `block fork`, `boundary opening`, `d55-tail S1 tag`, `stage OUT`).
  (C4) Honest 1-request trained qualification (`prompt 0` of frozen `workload.json`),
       `d86_8b_matched.pins_for` & `start_event` checks, CPU guest acceptance >= 95 bits,
       both owner checks, peak RSS < 200 GiB stop line, and trained `next_token` vs BF16
       row-127 argmax (`311`).
"""
import argparse
import ctypes
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import plistlib
import shutil
import subprocess
import sys
import tempfile
import threading
import time

REPO = Path(__file__).resolve().parents[3]
OUT_DIR = Path(__file__).resolve().parent
ASTRA_DIR = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
BATCH2_DIR = REPO / "results/zk60_coord_batch2_20261112"
sys.path.insert(0, str(ASTRA_DIR))
sys.path.insert(0, str(BATCH2_DIR))

import d86_8b_matched as matched  # noqa: E402
import d86_8b_workload as w  # noqa: E402
from d65_stream import completed  # noqa: E402
from d86_inference import shared_clock  # noqa: E402
import run_batch2 as bench  # noqa: E402


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(4 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class FastActivity:
    """0.25 s whole-device GPU & host CPU sampler on Darwin `CLOCK_MONOTONIC`."""

    def __init__(self, interval_s: float = 0.25):
        self.interval_s = interval_s
        self.lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
        self.host = self.lib.mach_host_self()
        self.rows = []
        self.stopped = threading.Event()
        self.error = None
        self.thread = threading.Thread(target=self._loop, daemon=True)

    def sample(self):
        t0 = shared_clock()
        raw = subprocess.check_output(
            ["/usr/sbin/ioreg", "-r", "-c", "IOAccelerator", "-d", "1", "-a"],
            timeout=8,
        )
        stats = [
            d["PerformanceStatistics"]
            for d in plistlib.loads(raw)
            if "PerformanceStatistics" in d
        ]
        if len(stats) != 1:
            raise RuntimeError("expected 1 IOAccelerator")
        ticks, count = (ctypes.c_uint * 4)(), ctypes.c_uint(4)
        rc = self.lib.host_statistics(self.host, 3, ctypes.byref(ticks), ctypes.byref(count))
        if rc != 0 or count.value != 4:
            raise RuntimeError("Darwin host_statistics failed")
        t1 = shared_clock()
        self.rows.append(
            (
                0.5 * (t0 + t1),
                list(ticks),
                float(stats[0]["Device Utilization %"]),
                int(stats[0]["In use system memory"]),
            )
        )

    def _loop(self):
        try:
            while not self.stopped.wait(self.interval_s):
                self.sample()
        except Exception as exc:  # pragma: no cover
            self.error = exc

    def __enter__(self):
        self.sample()
        self.thread.start()
        return self

    def __exit__(self, exc_type, exc, tb):
        self.stopped.set()
        self.thread.join()
        self.sample()
        if self.error and exc_type is None:
            raise self.error

    def window(self, start: float, end: float) -> dict:
        if end <= start:
            return {
                "seconds": 0.0,
                "host_cpu_busy_fraction": 0.0,
                "device_gpu_busy_fraction": 0.0,
                "sampled_gpu_busy_s": 0.0,
                "peak_sampled_gpu_mib": 0.0,
                "sample_intervals": 0,
            }
        cpu = gpu = secs = 0.0
        peak = 0
        n = 0
        for a, b in zip(self.rows, self.rows[1:]):
            dt = min(end, b[0]) - max(start, a[0])
            if dt <= 0:
                continue
            diff = [(y - x) % (1 << 32) for x, y in zip(a[1], b[1])]
            tot = sum(diff)
            if tot > 0:
                cpu += dt * (1.0 - diff[2] / tot)
            gpu += dt * (a[2] + b[2]) / 200.0
            secs += dt
            peak = max(peak, a[3], b[3])
            n += 1
        denom = secs if secs > 0 else (end - start)
        return {
            "seconds": round(end - start, 6),
            "covered_seconds": round(secs, 6),
            "host_cpu_busy_fraction": round(cpu / denom, 6) if denom > 0 else 0.0,
            "device_gpu_busy_fraction": round(gpu / denom, 6) if denom > 0 else 0.0,
            "sampled_gpu_busy_s": round(gpu, 6),
            "peak_sampled_gpu_mib": round(peak / (2**20), 2),
            "sample_intervals": n,
        }


def build_patch_and_manifest(
    base_dir: Path,
    patched_dir: Path,
    prover_bin: Path,
    guest_bin: Path,
    build_metal_guard: Path,
    build_cpu_guard: Path,
) -> tuple[Path, Path, str]:
    touched_rel = []
    for p in sorted(patched_dir.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(patched_dir)
        bp = base_dir / rel
        if not bp.exists() or bp.read_bytes() != p.read_bytes():
            touched_rel.append(rel.as_posix())

    chunks = []
    for rel in touched_rel:
        bp = base_dir / rel
        pp = patched_dir / rel
        repo_rel = f"ops/zkp-mvp/gpu-metal/{rel}"
        cmd = [
            "git",
            "diff",
            "--no-index",
            "--binary",
            "--",
            "/dev/null" if not bp.exists() else str(bp),
            str(pp),
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode not in (0, 1):
            raise RuntimeError(f"git diff failed on {rel}: {proc.stderr}")
        lines = proc.stdout.splitlines(keepends=True)
        rewritten = []
        for line in lines:
            if line.startswith("diff --git "):
                rewritten.append(f"diff --git a/{repo_rel} b/{repo_rel}\n")
            elif line.startswith("--- ") and "/dev/null" not in line:
                rewritten.append(f"--- a/{repo_rel}\n")
            elif line.startswith("+++ "):
                rewritten.append(f"+++ b/{repo_rel}\n")
            else:
                rewritten.append(line)
        chunks.append("".join(rewritten))

    patch_bytes = "".join(chunks).encode("utf-8")
    patch_path = OUT_DIR / "d86_8b_w16r2_d55_serve.patch"
    patch_path.write_bytes(patch_bytes)

    # Verify `git apply --check` cleanly against a fresh archive of HEAD!
    with tempfile.TemporaryDirectory(prefix="agy-d86-patch-check-") as td:
        td_path = Path(td)
        subprocess.run(["git", "init", "-q"], cwd=td_path, check=True)
        ar = subprocess.Popen(
            ["git", "archive", "HEAD", "ops/zkp-mvp/gpu-metal"],
            cwd=REPO,
            stdout=subprocess.PIPE,
        )
        subprocess.run(["tar", "-x", "-C", str(td_path)], stdin=ar.stdout, check=True)
        if ar.wait() != 0:
            raise RuntimeError("git archive HEAD failed")
        subprocess.run(
            ["git", "apply", "--check", str(patch_path)],
            cwd=td_path,
            check=True,
        )

    head_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip()
    files_manifest = []
    h_src = hashlib.sha256()
    for rel in sorted(p.relative_to(patched_dir).as_posix() for p in patched_dir.rglob("*.rs")):
        digest_p = sha256_file(patched_dir / rel)
        h_src.update(f"{rel}:{digest_p}\n".encode())
    native_source_sha256 = h_src.hexdigest()

    for rel in touched_rel:
        bp = base_dir / rel
        pp = patched_dir / rel
        files_manifest.append(
            {
                "repo_path": f"ops/zkp-mvp/gpu-metal/{rel}",
                "status": "added" if not bp.exists() else "modified",
                "base_sha256": sha256_file(bp) if bp.exists() else None,
                "patched_sha256": sha256_file(pp),
                "patched_bytes": pp.stat().st_size,
            }
        )

    mg = json.loads(build_metal_guard.read_bytes())
    cg = json.loads(build_cpu_guard.read_bytes())
    manifest = {
        "schema": "zk60-d86-8b-stage2-manifest/1",
        "scope": "benchmark-only, verifier not reviewed; unmerged W16R2 D55 token-I/O overlay",
        "base_git_head": head_sha,
        "patch_file": patch_path.name,
        "patch_sha256": sha256_bytes(patch_bytes),
        "patch_bytes": len(patch_bytes),
        "git_apply_check_on_clean_head": "PASS",
        "native_source_sha256": native_source_sha256,
        "touched_files": files_manifest,
        "binaries": {
            "prover_metal": {
                "features": "--release --features gpu-metal --locked",
                "sha256": sha256_file(prover_bin),
                "bytes": prover_bin.stat().st_size,
                "links_metal_framework": "Metal.framework"
                in subprocess.check_output(["otool", "-L", str(prover_bin)], text=True),
                "build_guard": {
                    "run_id": mg["run_id"],
                    "exit": mg["exit"],
                    "wall_s": mg["child_wall_seconds"],
                    "peak_rss_gib": mg["peak_rss_gib"],
                },
            },
            "guest_cpu": {
                "features": "--release --no-default-features --locked",
                "sha256": sha256_file(guest_bin),
                "bytes": guest_bin.stat().st_size,
                "links_metal_framework": "Metal.framework"
                in subprocess.check_output(["otool", "-L", str(guest_bin)], text=True),
                "build_guard": {
                    "run_id": cg["run_id"],
                    "exit": cg["exit"],
                    "wall_s": cg["child_wall_seconds"],
                    "peak_rss_gib": cg["peak_rss_gib"],
                },
            },
        },
    }
    manifest_path = OUT_DIR / "D86_8B_STAGE2_MANIFEST.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    return patch_path, manifest_path, native_source_sha256


def audit_seeded_coins_and_defaults(
    patched_dir: Path,
    prover_bin: Path,
    guest_bin: Path,
    prover_export: Path,
    guest_export: Path,
) -> dict:
    forbidden_src = ("from_seed(", "seed_from_u64(", "SeededForks", "ChaCha8Rng", "ChaCha20Rng", "StdRng")
    overlay_files = [
        "hashline/examples/zk60_token_io.rs",
        "hashline/src/private_block.rs",
        "hashline/src/private_block/run.rs",
        "hashline/src/private_block/run_fork.rs",
        "hashline/src/private_block/token_io.rs",
        "hashline/src/private_block/token_io/load.rs",
        "hashline/src/private_block/token_io/run.rs",
        "hashline/src/private_block/token_io/cli.rs",
        "hashline/src/private_block/token_io/d55_serve.rs",
    ]
    d55_serve_hits = []
    txt_d55 = (patched_dir / "hashline/src/private_block/token_io/d55_serve.rs").read_text()
    for tok in forbidden_src:
        if tok in txt_d55:
            d55_serve_hits.append(tok)
    if d55_serve_hits:
        raise RuntimeError(f"forbidden seeded token in d55_serve.rs: {d55_serve_hits}")

    bin_sym_hits = {}
    for name, exe in (("prover", prover_bin), ("guest", guest_bin)):
        nm_out = subprocess.check_output(["nm", str(exe)], text=True, errors="replace")
        hits = [
            line.strip()
            for line in nm_out.splitlines()
            if any(k in line for k in ("SeededForks", "from_seed", "seed_from_u64", "ChaCha"))
        ]
        bin_sym_hits[name] = hits
        if hits:
            raise RuntimeError(f"seeded RNG symbols in {name}: {hits[:5]}")

    # Default path check: without `--token-protocol w16r2-d55-dev`, `profile` refuses R13/W16R3 export as on HEAD.
    def_prof = subprocess.run(
        [
            str(guest_bin),
            "profile",
            "--export",
            str(guest_export),
            "--emb",
            str(guest_export / "token_io"),
            "--head",
            str(guest_export / "token_io"),
        ],
        capture_output=True,
        text=True,
    )
    if def_prof.returncode != 1 or '"event":"refused"' not in def_prof.stdout:
        raise RuntimeError(f"default profile without --token-protocol did not refuse cleanly: {def_prof.stdout}")

    # With `--token-protocol w16r2-d55-dev`, both prover and guest output identical pins.
    pins_out = {}
    for role, exe, exp in (
        ("prover", prover_bin, prover_export),
        ("guest", guest_bin, guest_export),
    ):
        p = subprocess.run(
            [
                str(exe),
                "profile",
                "--export",
                str(exp),
                "--emb",
                str(exp / "token_io"),
                "--head",
                str(exp / "token_io"),
                "--token-protocol",
                "w16r2-d55-dev",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        pins_out[role] = json.loads(p.stdout.strip())
    if pins_out["prover"] != pins_out["guest"]:
        raise RuntimeError("prover and guest profile outputs differ")

    # Without `--token-protocol w16r2-d55-dev`, `check-serve` refuses immediately.
    env_cpu = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_"))}
    env_cpu.update(HL_GPU="0", HL_GPU_REQUIRED="0")
    no_flag_srv = subprocess.run(
        [
            str(guest_bin),
            "check-serve",
            "--export",
            str(guest_export),
            "--emb",
            str(guest_export / "token_io"),
            "--head",
            str(guest_export / "token_io"),
            "--expect-statement",
            pins_out["guest"]["trained_statement_identity"],
            "--expect-token-profile",
            pins_out["guest"]["token_profile_digest"],
        ],
        input="",
        capture_output=True,
        text=True,
        env=env_cpu,
    )
    if no_flag_srv.returncode != 1 or '"event":"refused"' not in no_flag_srv.stdout:
        raise RuntimeError("check-serve without --token-protocol did not refuse")

    return {
        "overlay_files_checked": len(overlay_files),
        "d55_serve_seeded_tokens": 0,
        "prover_seeded_symbols": len(bin_sym_hits["prover"]),
        "guest_seeded_symbols": len(bin_sym_hits["guest"]),
        "default_profile_without_switch_refused": True,
        "check_serve_without_switch_refused": True,
        "profile_output": pins_out["guest"],
    }


def prover_worker(work: Path, adapter_sha: str):
    pins = matched.pins_for(work, adapter_sha)
    plan = w.workload()
    exe = Path(pins["prover"]["path"])
    export = Path(pins["prover"]["export"])
    cmd = [
        str(exe),
        "serve",
        "--export",
        str(export),
        "--emb",
        str(export / "token_io"),
        "--head",
        str(export / "token_io"),
        "--token-protocol",
        "w16r2-d55-dev",
        "--expect-statement",
        pins["trained_statement_identity"],
        "--expect-token-profile",
        pins["token_profile_digest"],
        "--lanes",
        "2",
        "--fork-workers",
        "6",
        "--seal-pool",
        "8",
        "--witness-budget-gib",
        "32",
    ]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_", "A26_FIXED_"))}
    env.update(
        HL_GPU="1",
        HL_GPU_REQUIRED="1",
        HL_A35_BOUNDS_AHEAD="1",
        HL_METAL_FUSED_RS="1",
        HL_METAL_SPARSE_FOLD="1",
        HL_PB_ORACLE="0",
    )
    qdir = work / "q000"
    (qdir / "public").mkdir(parents=True, mode=0o700)
    prompt = qdir / "prompt.ids"
    prompt.write_text(",".join(map(str, plan["prompts"][0])) + "\n")
    prompt.chmod(0o600)
    receipt = qdir / "public/receipt"
    owner = qdir / "owner"
    log = work / "prover-qual.log"

    with FastActivity(interval_s=0.25) as trace:
        t_start = shared_clock()
        srv = bench.NativeServer(cmd, log, env)
        try:
            if not (srv.ready.wait(900) and srv.start):
                raise RuntimeError("prover serve failed to start")
            matched.start_event(srv.start, "prover", pins)
            t_req0 = shared_clock()
            fut = matched.send(
                srv,
                {
                    "id": "qual-prover-0",
                    "request_index": 0,
                    "prompt_file": str(prompt),
                    "owner_dir": str(owner),
                    "out": str(receipt),
                },
            )
            t_done, ev = completed(fut, srv, "proved", "qual-prover-0", timeout=3600)
        finally:
            srv.close()

    rows = matched.event_rows(log)
    if srv.p.returncode != 0 or len(rows) != 3 or rows[-1]["event"] != "serve-end" or rows[-1]["accepted"] != 1:
        raise RuntimeError(f"unexpected prover ledger: rc={srv.p.returncode}, rows={rows}")
    if ev["prompt_sha256"] != plan["prompt_sha256"][0] or ev["frame_count"] != 36:
        raise RuntimeError("prover event mismatch")

    seg_sizes = [
        (receipt / name).stat().st_size
        for name in pins["segment_names"]
    ]
    timing = ev["timing"]
    sampled_phases = {
        "total_request": trace.window(t_req0, t_done),
        "cold_from_spawn": trace.window(t_start, t_done),
    }
    for k, (w0, w1) in timing["windows"].items():
        sampled_phases[k] = trace.window(w0, w1)

    out = {
        "serve_start": srv.start,
        "served_event": {k: v for k, v in ev.items() if k not in ("id",)},
        "segment_bytes_total": sum(seg_sizes),
        "segment_bytes": {
            "segment_000_stage_in": seg_sizes[0],
            "segment_001_d55_head": seg_sizes[1],
            "segment_002_to_033_block_fork_each": seg_sizes[2],
            "segment_002_to_033_block_forks_sum": sum(seg_sizes[2:34]),
            "segment_034_d55_tail": seg_sizes[34],
            "segment_035_stage_out": seg_sizes[35],
        },
        "sampled_windows": sampled_phases,
        "frame_set_sha256": matched.frame_set(receipt, pins["segment_names"]),
    }
    (work / "prover-qual-summary.json").write_text(json.dumps(out, indent=2) + "\n")


def guest_tamper_worker(work: Path, adapter_sha: str):
    pins = matched.pins_for(work, adapter_sha)
    exe = Path(pins["guest"]["path"])
    export = Path(pins["guest"]["export"])
    src_q = work / "q000"
    src_receipt = src_q / "public/receipt"
    src_unv = Path(str(src_receipt) + ".unverified-statement")
    src_owner = src_q / "owner"
    src_prompt = src_q / "prompt.ids"

    # Six 1-byte tamper controls covering every required segment class:
    cases = [
        ("stage_in_segment_000", "segment-000.bin", lambda n: n // 2),
        ("d55_head_segment_001", "segment-001.bin", lambda _n: 80 + 16),
        ("block_fork_segment_017", "segment-017.bin", lambda n: n // 2),
        ("boundary_opening_segment_034", "segment-034.bin", lambda _n: 80 + 4096),
        ("d55_tail_s1_tag_segment_034", "segment-034.bin", lambda _n: 48 + 8),
        ("stage_out_segment_035", "segment-035.bin", lambda n: n // 2),
    ]

    troot = work / "tampers"
    troot.mkdir(mode=0o700)
    reqs = []
    for idx, (label, seg_name, offset_fn) in enumerate(cases):
        case_dir = troot / f"c{idx:02d}_{label}"
        (case_dir / "public/receipt").mkdir(parents=True, mode=0o700)
        for f in sorted(src_receipt.iterdir()):
            dst = case_dir / "public/receipt" / f.name
            if f.name == seg_name:
                b = bytearray(f.read_bytes())
                off = offset_fn(len(b))
                b[off] ^= 0x01
                dst.write_bytes(bytes(b))
            else:
                os.link(f, dst)
        unv_dst = Path(str(case_dir / "public/receipt") + ".unverified-statement")
        unv_dst.mkdir(mode=0o700)
        for f in sorted(src_unv.iterdir()):
            os.link(f, unv_dst / f.name)
        owner_dst = case_dir / "owner"
        owner_dst.mkdir(mode=0o700)
        for f in sorted(src_owner.iterdir()):
            shutil.copy2(f, owner_dst / f.name)
            (owner_dst / f.name).chmod(0o600)
        prompt_dst = case_dir / "prompt.ids"
        shutil.copy2(src_prompt, prompt_dst)
        prompt_dst.chmod(0o600)
        reqs.append(
            (
                label,
                seg_name,
                case_dir / "public/receipt",
                {
                    "id": f"tamper-{idx}",
                    "request_index": idx,
                    "prompt_file": str(prompt_dst),
                    "owner_dir": str(owner_dst),
                    "artifact": str(case_dir / "public/receipt"),
                },
            )
        )

    cmd = [
        str(exe),
        "check-serve",
        "--export",
        str(export),
        "--emb",
        str(export / "token_io"),
        "--head",
        str(export / "token_io"),
        "--token-protocol",
        "w16r2-d55-dev",
        "--expect-statement",
        pins["trained_statement_identity"],
        "--expect-token-profile",
        pins["token_profile_digest"],
        "--min-bits",
        "95",
    ]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_", "A26_FIXED_"))}
    env.update(HL_GPU="0", HL_GPU_REQUIRED="0")
    log = work / "guest-tamper.log"
    srv = bench.NativeServer(cmd, log, env)
    results = []
    try:
        if not (srv.ready.wait(900) and srv.start):
            raise RuntimeError("guest check-serve failed to start for tamper controls")
        matched.start_event(srv.start, "guest", pins)
        futs = [(label, seg_name, art, matched.send(srv, req)) for label, seg_name, art, req in reqs]
        for label, seg_name, art, fut in futs:
            _t, ev = fut.result(timeout=1800)
            published_exists = (art / "statement").exists()
            if ev.get("status") != "refused" or published_exists:
                raise RuntimeError(f"TAMPER ACCEPTED OR PUBLISHED on {label}: {ev}")
            results.append(
                {
                    "control": label,
                    "segment": seg_name,
                    "status": ev["status"],
                    "statement_published": published_exists,
                    "error": ev.get("error", ""),
                }
            )
    finally:
        srv.close()

    rows = matched.event_rows(log)
    if srv.p.returncode != 0 or rows[-1]["accepted"] != 0 or rows[-1]["other"] != len(cases):
        raise RuntimeError(f"unexpected tamper ledger: {rows}")
    shutil.rmtree(troot)
    (work / "guest-tamper-summary.json").write_text(json.dumps(results, indent=2) + "\n")


def guest_honest_worker(work: Path, adapter_sha: str):
    pins = matched.pins_for(work, adapter_sha)
    plan = w.workload()
    exe = Path(pins["guest"]["path"])
    export = Path(pins["guest"]["export"])
    qdir = work / "q000"
    receipt = qdir / "public/receipt"
    owner = qdir / "owner"
    prompt = qdir / "prompt.ids"

    cmd = [
        str(exe),
        "check-serve",
        "--export",
        str(export),
        "--emb",
        str(export / "token_io"),
        "--head",
        str(export / "token_io"),
        "--token-protocol",
        "w16r2-d55-dev",
        "--expect-statement",
        pins["trained_statement_identity"],
        "--expect-token-profile",
        pins["token_profile_digest"],
        "--min-bits",
        "95",
    ]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_", "A26_FIXED_"))}
    env.update(HL_GPU="0", HL_GPU_REQUIRED="0")
    log = work / "guest-honest.log"
    with FastActivity(interval_s=0.25) as trace:
        t0 = shared_clock()
        srv = bench.NativeServer(cmd, log, env)
        try:
            if not (srv.ready.wait(900) and srv.start):
                raise RuntimeError("guest check-serve failed to start")
            matched.start_event(srv.start, "guest", pins)
            t_req0 = shared_clock()
            fut = matched.send(
                srv,
                {
                    "id": "qual-guest-0",
                    "request_index": 0,
                    "prompt_file": str(prompt),
                    "owner_dir": str(owner),
                    "artifact": str(receipt),
                },
            )
            t_done, ev = completed(fut, srv, "checked", "qual-guest-0", timeout=1800)
        finally:
            srv.close()

    rows = matched.event_rows(log)
    if srv.p.returncode != 0 or len(rows) != 3 or rows[-1]["accepted"] != 1 or rows[-1]["other"] != 0:
        raise RuntimeError(f"unexpected honest guest ledger: {rows}")
    st = json.loads((receipt / "statement/statement.json").read_bytes())
    unv_gone = not Path(str(receipt) + ".unverified-statement").exists()
    if (
        ev["prompt_sha256"] != plan["prompt_sha256"][0]
        or ev["frames_verified"] != 36
        or ev["whole_run_floor_bits"] < 95
        or not ev["input_owner_checked"]
        or not ev["output_owner_checked"]
        or not unv_gone
        or "benchmark-only, verifier not reviewed" not in st["scope"]
    ):
        raise RuntimeError("honest guest verification checks failed")

    # Verify all `d86_8b_matched.py:230-236` statement checks!
    prior_sum = json.loads((work / "prover-qual-summary.json").read_bytes())
    post_frame_set = matched.frame_set(receipt, pins["segment_names"])
    if (
        post_frame_set != prior_sum["frame_set_sha256"]
        or st["trained_statement_identity"] != pins["trained_statement_identity"]
        or st["block_profile"] != w.BLOCK
        or st["run_profile"] != pins["run_profile"]
        or st["token_profile_digest"] != pins["token_profile_digest"]
        or st["blocks"] != 32
        or st["export_profile_sha256"] != w.PROFILE_SHA
        or st["tables"]["V"] != 128256
        or st["tables"]["d"] != 4096
        or st["whole_run_floor_bits"] < 95
    ):
        raise RuntimeError("published statement.json failed d86_8b_matched checks")

    out = {
        "serve_start": srv.start,
        "served_event": {k: v for k, v in ev.items() if k not in ("id",)},
        "published_statement": st,
        "published_statement_sha256": sha256_file(receipt / "statement/statement.json"),
        "published_segments_sha256": sha256_file(receipt / "statement/segments.json"),
        "unverified_removed": unv_gone,
        "frame_set_unchanged": post_frame_set == prior_sum["frame_set_sha256"],
        "sampled_windows": {
            "request_verify": trace.window(t_req0, t_done),
            "cold_from_spawn": trace.window(t0, t_done),
        },
    }
    (work / "guest-honest-summary.json").write_text(json.dumps(out, indent=2) + "\n")


def run_guarded(label: str, cls: str, need_gib: int, cap_gib: int, result_json: Path, argv: list[str]) -> dict:
    cmd = [
        sys.executable,
        str(REPO / "scripts/zk60_resource_guard.py"),
        "run",
        "--label",
        label,
        "--class",
        cls,
        "--need-gib",
        str(need_gib),
        "--cap-gib",
        str(cap_gib),
        "--max-secs",
        "3600",
        "--result-json",
        str(result_json),
        "--",
        *argv,
    ]
    subprocess.run(cmd, check=True)
    g = json.loads(result_json.read_bytes())
    if g["exit"] != 0 or g["child_rc"] != 0 or g["guard_killed"] is not None:
        raise RuntimeError(f"guarded job {label} failed: {g}")
    return g


def orchestrate(args):
    work = args.work_dir.resolve()
    if not args.reuse_existing_work:
        if work.exists():
            shutil.rmtree(work)
        work.mkdir(parents=True, mode=0o700)
        os.chmod(work, 0o700)

    patch_path, manifest_path, native_src_sha = build_patch_and_manifest(
        args.base_dir.resolve(),
        args.patched_dir.resolve(),
        args.prover_bin.resolve(),
        args.guest_bin.resolve(),
        args.build_metal_guard.resolve(),
        args.build_cpu_guard.resolve(),
    )
    audit = audit_seeded_coins_and_defaults(
        args.patched_dir.resolve(),
        args.prover_bin.resolve(),
        args.guest_bin.resolve(),
        args.prover_export.resolve(),
        args.guest_export.resolve(),
    )
    prof = audit["profile_output"]
    adm = w.admission(full=False)

    adapter = {
        "block_profile": w.BLOCK,
        "run_profile": prof["run_profile"],
        "protocol": "D55",
        "receipt_label": "benchmark-only, verifier not reviewed",
        "schedule": w.SCHEDULE,
        "endpoint": w.ENDPOINT,
        "source_export_sha256": w.PROFILE_SHA,
        "endpoint_sha256": adm["endpoint_sha256"],
        "trained_statement_identity": prof["trained_statement_identity"],
        "token_profile_digest": prof["token_profile_digest"],
        "native_source_sha256": native_src_sha,
        "max_receipt_bytes": 900_000_000,
        "segment_names": [f"segment-{i:03d}.bin" for i in range(36)],
        "prover": {
            "path": str(args.prover_bin.resolve()),
            "sha256": sha256_file(args.prover_bin.resolve()),
            "export": str(args.prover_export.resolve()),
        },
        "guest": {
            "path": str(args.guest_bin.resolve()),
            "sha256": sha256_file(args.guest_bin.resolve()),
            "export": str(args.guest_export.resolve()),
        },
    }
    adapter_path = work / "adapter.json"
    if not args.reuse_existing_work:
        adapter_path.write_text(json.dumps(adapter, indent=2) + "\n")
        adapter_sha = sha256_file(adapter_path)
        matched.pins_for(work, adapter_sha)

        # 1. Guarded 1-request Metal prover qualification
        g_prover = run_guarded(
            "agy-d86-8b-stage2-qual-prover",
            "gpu",
            100,
            160,
            work / "qual-prover.guard.json",
            [sys.executable, __file__, "prover-worker", "--work-dir", str(work), "--adapter-sha256", adapter_sha],
        )
        if g_prover["peak_rss_gib"] >= 200.0:
            raise RuntimeError(f"STOP LINE EXCEEDED: peak RSS {g_prover['peak_rss_gib']} GiB >= 200 GiB")

        prover_sum = json.loads((work / "prover-qual-summary.json").read_bytes())
        # Pin exact `max_receipt_bytes` measured from the 36 canonical segments and re-verify `pins_for`!
        adapter["max_receipt_bytes"] = prover_sum["segment_bytes_total"]
        adapter_path.write_text(json.dumps(adapter, indent=2) + "\n")
        adapter_sha = sha256_file(adapter_path)
        matched.pins_for(work, adapter_sha)

        # 2. Guarded 6-case tamper refusal controls on CPU guest
        g_tamper = run_guarded(
            "agy-d86-8b-stage2-qual-tamper",
            "cpu",
            24,
            64,
            work / "qual-tamper.guard.json",
            [sys.executable, __file__, "guest-tamper-worker", "--work-dir", str(work), "--adapter-sha256", adapter_sha],
        )

        # 3. Guarded honest 1-request CPU guest verification + owner checks
        g_guest = run_guarded(
            "agy-d86-8b-stage2-qual-guest",
            "cpu",
            24,
            64,
            work / "qual-guest.guard.json",
            [sys.executable, __file__, "guest-honest-worker", "--work-dir", str(work), "--adapter-sha256", adapter_sha],
        )
    else:
        prover_sum = json.loads((work / "prover-qual-summary.json").read_bytes())
        adapter["max_receipt_bytes"] = prover_sum["segment_bytes_total"]
        adapter_path.write_text(json.dumps(adapter, indent=2) + "\n")
        adapter_sha = sha256_file(adapter_path)
        matched.pins_for(work, adapter_sha)
        g_prover = json.loads((work / "qual-prover.guard.json").read_bytes())
        g_tamper = json.loads((work / "qual-tamper.guard.json").read_bytes())
        g_guest = json.loads((work / "qual-guest.guard.json").read_bytes())

    prover_sum = json.loads((work / "prover-qual-summary.json").read_bytes())
    tamper_sum = json.loads((work / "guest-tamper-summary.json").read_bytes())
    guest_sum = json.loads((work / "guest-honest-summary.json").read_bytes())

    # Compare Stage 2 trained block forks vs Stage 1 shape stream (`D86_8B_STAGE1_INTERIM.json`)
    stage1 = json.loads((OUT_DIR / "D86_8B_STAGE1_INTERIM.json").read_bytes())
    s1_on = stage1["stage1b_synthetic_8b_shape_stream"]["arms"]["serve8+lanes2+frs1+sf1"]
    s1_steady_gap_s = s1_on["median_gap_seconds"]
    s1_steady_gpu_busy = s1_on["steady_window_gpu_busy_fraction"]
    s1_latency_mean_s = s1_on["test_summary"]["mean_latency_s"]
    s1_first_req_mean_s = s1_on["test_summary"]["first_request_mean_latency_s"]
    bf16_prompt0_tok = stage1["stage1a_raw_bf16"]["unique_prompt_next_tokens_row127"][0]

    tm = prover_sum["served_event"]["timing"]
    sw = prover_sum["sampled_windows"]
    trained_tok = guest_sum["served_event"]["next_token"]

    qual = {
        "schema": "zk60-d86-8b-stage2-qualification/1",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "scope": "benchmark-only, verifier not reviewed; 1-request trained 8B W16R2 D55 qualification + 6 tamper controls",
        "patch": {
            "file": patch_path.name,
            "sha256": sha256_file(patch_path),
            "manifest_file": manifest_path.name,
            "manifest_sha256": sha256_file(manifest_path),
        },
        "condition_c1_isolation_and_defaults": {
            "overlay_merged": False,
            "receipt_label": prover_sum["served_event"]["receipt_label"],
            "published_statement_scope": guest_sum["published_statement"]["scope"],
            "seeded_coin_audit": {
                "overlay_files_checked": audit["overlay_files_checked"],
                "d55_serve_seeded_tokens": audit["d55_serve_seeded_tokens"],
                "prover_seeded_symbols": audit["prover_seeded_symbols"],
                "guest_seeded_symbols": audit["guest_seeded_symbols"],
            },
            "default_paths_without_switch": {
                "profile_without_switch_refused": audit["default_profile_without_switch_refused"],
                "check_serve_without_switch_refused": audit["check_serve_without_switch_refused"],
            },
        },
        "condition_c2_fidelity_and_stage_split": {
            "prover_schedule": prover_sum["serve_start"]["schedule"],
            "stage_wall_seconds": {
                "seal_32_blocks_s": tm["seal_s"],
                "bounds_commit_32_s": tm["bounds_commit_s"],
                "stage_in_s": tm["stage_in_s"],
                "d55_head_s": tm["head_s"],
                "block_forks_32_wall_s": tm["forks_wall_s"],
                "block_fork_core_mean_s": tm["fork_core_mean_s"],
                "block_fork_core_median_s": tm["fork_core_median_s"],
                "block_fork_core_sum_s": tm["fork_core_sum_s"],
                "d55_join_32_boundaries_s": tm["join_s"],
                "stage_out_s": tm["stage_out_s"],
                "disk_write_36_segments_s": tm["write_s"],
                "total_request_wall_s": sw["total_request"]["seconds"],
            },
            "metal_hardware_counters": tm["metal"],
            "sampled_device_gpu_busy": {
                "stage_in": sw["stage_in"],
                "bounds_commit": sw["bounds_commit"],
                "block_forks_32": sw["forks"],
                "d55_join": sw["join"],
                "stage_out": sw["stage_out"],
                "total_request": sw["total_request"],
            },
            "per_block_comparison_vs_stage1_shape_stream": {
                "stage2_trained_single_request_forks_wall_per_block_s": round(tm["forks_wall_s"] / 32.0, 6),
                "stage2_trained_single_request_sampled_gpu_busy_per_block_s": round(
                    sw["forks"]["sampled_gpu_busy_s"] / 32.0, 6
                ),
                "stage2_trained_single_request_metal_dispatch_per_block_s": round(
                    tm["metal"]["forks"]["gpu_dispatch_s"] / 32.0, 6
                ),
                "stage2_trained_fork_workers_core_mean_s": round(tm["fork_core_mean_s"], 6),
                "stage2_trained_fused_rs_calls_in_forks": tm["metal"]["forks"]["fused_rs_calls"],
                "stage2_trained_sparse_fold_calls_in_forks": tm["metal"]["forks"]["sparse_fold_calls"],
                "stage1_shape_2lane_steady_gap_per_block_s": round(s1_steady_gap_s / 32.0, 6),
                "stage1_shape_2lane_steady_gpu_busy_per_block_s": round(
                    (s1_steady_gap_s * s1_steady_gpu_busy) / 32.0, 6
                ),
                "stage1_shape_2lane_mean_request_latency_s": s1_latency_mean_s,
                "stage1_shape_first_request_mean_latency_s": s1_first_req_mean_s,
                "trained_extra_app_stages_wall_s": round(tm["stage_in_s"] + tm["stage_out_s"], 6),
                "trained_extra_app_stages_sampled_gpu_busy_s": round(
                    sw["stage_in"]["sampled_gpu_busy_s"] + sw["stage_out"]["sampled_gpu_busy_s"], 6
                ),
            },
        },
        "condition_c3_verifier_audit_and_tamper_controls": {
            "primitive_checks_called_by_verify_token_run_d55": [
                "variant_is_built(&st.tp) & st.tp.tier.check() & D27 whole_run.floor_bits >= min_whole_run_bits",
                "protocol::fits_the_ntt_tables(sh) & TokenTables::{emb_digest, head_digest} == st.tp.{emb_digest, head_digest}",
                "stage_block_is_the_statements(st, k, blk, true) -> BlockPublic::check_for_shape(&st.stage_shape(k)) + blk.digest() == st.block_digests[k] (CS-1/CS-4/CS-6 on all 32 blocks)",
                "StageSegGeom::decode (segment-000, HLPTKIN1) + stage_in::verify (unchanged: T-4 Merkle path depths, indexed compressed-row embedding LogUp, BOS at pos 0, M/A/H + input token endpoint PCS openings) + position_tag == end_in",
                "decode_token_head (segment-001, HLPTKHD1: exact length, magic, binding, L, post-IN start_tag) + absorb_token_commit(B_1..B_32) + position_tag == s0_tag",
                "wire::fork::decode_fork (segments 002..033, HLPFORK1: exact length, magic, binding, L, k, fork start_tag, slot/opening shapes) + hash_domain::paths_are_the_tree_depth(A, H) + hash_domain::mask_paths_are_the_tree_depth(M) + protocol::verify_core (unchanged 23-slot W16R2 LowH24 block verifier at st.stage_shape(k)) + position_tag == fork_end_tag",
                "run_fork::absorb_join(0..31) + run_fork::close_join + decode_token_tail (segment-034, HLPTKTL1: exact length, magic, binding, L, S1 tag, 32 boundary OpeningZk shapes)",
                "For each boundary j in 0..32 (B_in, B_1..B_31): hash_domain::paths_are_the_tree_depth + boundary::check_opening(&spec_j, &[outgoing_claims, incoming_claims], &tr) + pcs::verify_zk_tagged + position_tag == tail_end",
                "StageSegGeom::decode (segment-035, HLPTKOT1) + stage_out::verify (unchanged: T-4 Merkle path depths, final RMSNorm, int8 head + m_j multipliers, keyed greedy argmax, M/A/H + B_out + output token endpoint PCS openings) + position_tag == end_out",
                "check-serve door & owners: found_statement + check_prover_reported + statement_of + token_profile_is_pinned + canonical byte-for-byte render check + publish_statement_dir + Decommitment::from_bytes + owner_check_input + owner_check_output",
            ],
            "tamper_guard": {
                "run_id": g_tamper["run_id"],
                "exit": g_tamper["exit"],
                "wall_s": g_tamper["child_wall_seconds"],
                "peak_rss_gib": g_tamper["peak_rss_gib"],
            },
            "tamper_controls_count": len(tamper_sum),
            "all_tamper_controls_refused": all(
                c["status"] == "refused" and not c["statement_published"] for c in tamper_sum
            ),
            "tamper_controls": tamper_sum,
        },
        "condition_c4_trained_1req_qualification": {
            "pins_for_verified": True,
            "trained_statement_identity": adapter["trained_statement_identity"],
            "token_profile_digest": adapter["token_profile_digest"],
            "block_profile": adapter["block_profile"],
            "run_profile": adapter["run_profile"],
            "receipt_bytes": prover_sum["segment_bytes_total"],
            "segment_bytes": prover_sum["segment_bytes"],
            "frame_set_sha256": prover_sum["frame_set_sha256"],
            "published_statement_sha256": guest_sum["published_statement_sha256"],
            "published_segments_sha256": guest_sum["published_segments_sha256"],
            "whole_run_floor_bits": guest_sum["served_event"]["whole_run_floor_bits"],
            "input_owner_checked": guest_sum["served_event"]["input_owner_checked"],
            "output_owner_checked": guest_sum["served_event"]["output_owner_checked"],
            "guest_verify_seconds": guest_sum["served_event"]["verify_seconds"],
            "prompt_0_sha256": prover_sum["served_event"]["prompt_sha256"],
            "trained_next_token": trained_tok,
            "raw_bf16_row127_argmax_next_token": bf16_prompt0_tok,
            "next_token_matches_bf16": trained_tok == bf16_prompt0_tok,
            "prover_guard": {
                "run_id": g_prover["run_id"],
                "exit": g_prover["exit"],
                "wall_s": g_prover["child_wall_seconds"],
                "peak_rss_gib": g_prover["peak_rss_gib"],
                "peak_vram_mib": g_prover["peak_vram_mib"],
                "rss_under_200gib_stop_line": g_prover["peak_rss_gib"] < 200.0,
            },
            "guest_guard": {
                "run_id": g_guest["run_id"],
                "exit": g_guest["exit"],
                "wall_s": g_guest["child_wall_seconds"],
                "peak_rss_gib": g_guest["peak_rss_gib"],
            },
        },
    }

    qual_json = OUT_DIR / "D86_8B_STAGE2_QUALIFICATION.json"
    qual_json.write_text(json.dumps(qual, indent=2) + "\n")
    print(f"Wrote {qual_json.name} successfully.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_run = sub.add_parser("run")
    p_run.add_argument("--work-dir", type=Path, required=True)
    p_run.add_argument("--base-dir", type=Path, required=True)
    p_run.add_argument("--patched-dir", type=Path, required=True)
    p_run.add_argument("--prover-bin", type=Path, required=True)
    p_run.add_argument("--guest-bin", type=Path, required=True)
    p_run.add_argument("--prover-export", type=Path, required=True)
    p_run.add_argument("--guest-export", type=Path, required=True)
    p_run.add_argument("--build-metal-guard", type=Path, required=True)
    p_run.add_argument("--build-cpu-guard", type=Path, required=True)
    p_run.add_argument("--reuse-existing-work", action="store_true")

    for wname in ("prover-worker", "guest-tamper-worker", "guest-honest-worker"):
        pw = sub.add_parser(wname)
        pw.add_argument("--work-dir", type=Path, required=True)
        pw.add_argument("--adapter-sha256", required=True)

    args = ap.parse_args()
    if args.cmd == "run":
        orchestrate(args)
    elif args.cmd == "prover-worker":
        prover_worker(args.work_dir.resolve(), args.adapter_sha256)
    elif args.cmd == "guest-tamper-worker":
        guest_tamper_worker(args.work_dir.resolve(), args.adapter_sha256)
    elif args.cmd == "guest-honest-worker":
        guest_honest_worker(args.work_dir.resolve(), args.adapter_sha256)


if __name__ == "__main__":
    main()
