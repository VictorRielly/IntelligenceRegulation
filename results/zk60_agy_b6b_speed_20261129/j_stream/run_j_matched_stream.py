#!/usr/bin/env python3
"""Run and read back J's matched 6-lane stream + D86 BF16 factor on e8b8b4099.

Reuses Astra's unchanged `d65_stream.py` and Sol's unchanged `readback_d65_arm.py` /
`readback_d86_bf16.py` readback helpers; adapts only the 2-file resident profile
selector overlay (`stream_resident_w16b6j.patch`) and J profile/identity pins.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
ASTRA = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
SOL_D84 = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/d84"
SOL_JOINT = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/joint_boundary"
AGY = HERE.parent

sys.path.insert(0, str(SOL_D84))
sys.path.insert(0, str(SOL_JOINT))
sys.path.insert(0, str(ASTRA))
import measure_d65_pair as d65_pair
import readback_d65_arm as sol_arm
import readback_d86_bf16 as sol_d86
import release_coin_checks as coins
from boundary_run import require, sha
from check_integration import NATIVE, extract_sources, git
from qualify_trained import run_guard
from run_joint_fixed_caller import check_release_binary
from run_trained import full_source_hash
from stage_joint_fixed_caller import require_no_seed_fixture

MERGE_COMMIT = "e8b8b4099bd83197ee34e8d603fdffe95930b1e0"
CLEAN_SIX_CRATE_SHA = "c84979ee6ce9fad63fc8c19114a475558ef65da5277223f74aec99541997c80a"
PATCH = HERE / "stream_resident_w16b6j.patch"
PATCH_SHA = "6c5e251fbc56d83f3e8aa3ec5b5aebc31289ba14aecd29ce07c238069e8599b0"
J_PROFILE = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/1"
J_IDENTITY = "a7d627c37ed1d9d734d5466f1d10371621d32786a2d23757945811488bdf0600"
J_FLAG = "--dev-w16b6j-public-content-only"
J_MAX_FRAME_BYTES = 32_014_772
BF16_SHA = "8ebffa1c007b94992f509b2e7157214165591a22c30967b544b48370738a5a8a"
PRIOR_D65_SHA = "e38f6cff8103fabee65c3fcae73e19ccf53a33200702cd4231b5bf9ab468df22"
BATCH3_STREAM_PATH = AGY / "batch3_streams/D84_BATCH3_MATCHED_STREAM_SLOTS_1.json"
BUILD = ["--release", "--offline", "--locked", "-j", "3"]
CLOCKS = ("arrival_s", "witness_start_s", "witness_ready_s", "prover_submit_s", "proved_s", "checked_s")
GUARD_FAILURES = ("guard_killed", "guard_error", "refused", "hard_killed", "gpu_drain_failed", "gpu_telemetry_lost")
HEX64 = re.compile(r"[0-9a-f]{64}")


def read(path: Path):
    return json.loads(path.read_bytes())


def write_portable(path: Path, obj):
    raw = (json.dumps(obj, indent=2, allow_nan=False) + "\n").encode()
    require(re.search(rb"/(?:Users|private|tmp)/", raw) is None, f"portable record {path.name} leaked local path")
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_bytes(raw)
    tmp.replace(path)
    return sha256(raw).hexdigest()


def write_text_portable(path: Path, text: str):
    raw = text.encode("utf-8")
    require(re.search(rb"/(?:Users|private|tmp)/", raw) is None, f"portable text {path.name} leaked local path")
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_bytes(raw)
    tmp.replace(path)
    return sha256(raw).hexdigest()


def prepare_and_build(work: Path):
    os.umask(0o077)
    require(sha(PATCH) == PATCH_SHA, "pinned 2-file J resident stream selector patch")
    require(git("rev-parse", "--verify", MERGE_COMMIT + "^{commit}").decode().strip() == MERGE_COMMIT,
            "exact J merge commit")
    if not work.exists():
        work.mkdir(mode=0o700)
    require(not work.stat().st_mode & 0o077 and not work.is_relative_to(REPO), "private scratch outside repo")

    metal_manifest = work / "prover-source" / NATIVE / "hashline/Cargo.toml"
    cpu_manifest = work / "guest-source" / NATIVE / "hashline/Cargo.toml"
    if not metal_manifest.exists():
        metal, cpu = extract_sources(MERGE_COMMIT, work)
        patched_hashes = {}
        for role, manifest, use_metal in (("prover", metal, True), ("guest", cpu, False)):
            stage = manifest.parents[4]
            require(full_source_hash(manifest.parent, use_metal) == CLEAN_SIX_CRATE_SHA,
                    f"clean {role} six-crate inventory matches e8b8b4099")
            for args in (["--check"], [], ["--check", "--reverse"]):
                subprocess.run(["git", "apply", *args, str(PATCH)], cwd=stage, check=True)
            # Scan patched source for seeded-coin absence
            for p in (stage / NATIVE).rglob("*"):
                if p.is_file() and "target" not in p.parts:
                    require_no_seed_fixture(str(p.relative_to(stage / NATIVE)), p.read_bytes())
            patched_hashes[role] = full_source_hash(manifest.parent, use_metal)
        require(patched_hashes["prover"] == patched_hashes["guest"], "matching patched prover/guest trees")
        source_meta = dict(
            commit=MERGE_COMMIT,
            native_git_tree=git("rev-parse", f"{MERGE_COMMIT}:{NATIVE}").decode().strip(),
            original_inventory=CLEAN_SIX_CRATE_SHA,
            patched_inventory=patched_hashes["prover"],
            overlay_file="results/zk60_agy_b6b_speed_20261129/j_stream/stream_resident_w16b6j.patch",
            overlay_sha256=PATCH_SHA,
            driver_sha256=sha(Path(__file__)),
            d65_stream_sha256=sha(ASTRA / "d65_stream.py"),
            seed_fixtures_absent_in_patched_source=True,
        )
        write_portable(work / "source.json", source_meta)
    else:
        metal, cpu = metal_manifest, cpu_manifest
        source_meta = read(work / "source.json")

    builds = {}
    bins = {}
    for role, crate, features, expect_metal in (
        ("prover", metal, ["--features", "gpu-metal"], True),
        ("guest", cpu, [], False),
    ):
        target = crate.parent / "target"
        phase = "j-stream-build-" + role
        guard_p = work / (phase + ".guard.json")
        if not guard_p.exists():
            run_guard(
                work,
                phase,
                ["cargo", "build", *BUILD, "--no-default-features", "--manifest-path", crate,
                 "--target-dir", target, "--example", "zk60_classify", *features],
                kind="build",
                need=12,
                cap=22,
                timeout=1200,
            )
        g = read(guard_p)
        require(g["exit"] == g["child_rc"] == 0 and not any(g.get(k) for k in GUARD_FAILURES),
                f"{phase} passed cleanly")
        exe = target / "release/examples/zk60_classify"
        libs = subprocess.check_output(["otool", "-L", exe]).decode().splitlines()[1:]
        require(libs and any("Metal.framework" in lib for lib in libs) == expect_metal,
                f"expected Metal linkage ({expect_metal}) on {role}")
        coin_scan = check_release_binary(exe)
        builds[role] = dict(
            guard_id=g["run_id"],
            guard_sha256=sha(guard_p),
            child_wall_seconds=g["child_wall_seconds"],
            peak_rss_gib=g["peak_rss_gib"],
            executable_sha256=coin_scan["sha256"],
            metal_linked=expect_metal,
            seed_fixtures_absent=coin_scan["seed_fixtures_absent"],
            scanned_binary_and_symbols=coin_scan["scanned_binary_and_symbols"],
        )
        bins[role] = dict(path=str(exe), sha256=coin_scan["sha256"])
    require(bins["prover"]["sha256"] != bins["guest"]["sha256"], "distinct prover and no-Metal CPU guest")

    config = {
        "small": dict(
            commit=MERGE_COMMIT,
            overlay_sha256=PATCH_SHA,
            prover=bins["prover"],
            guest=bins["guest"],
            profile=J_PROFILE,
            identity=J_IDENTITY,
            max_frame_bytes=J_MAX_FRAME_BYTES,
            flag=J_FLAG,
            first_fold_slots=1,
        )
    }
    (work / "config.json").write_text(json.dumps(config, indent=2) + "\n")
    return source_meta, builds, config


def run_stream_arm(work: Path):
    guard_p = work / "stream-small.guard.json"
    if not guard_p.exists():
        run_guard(
            work,
            "stream-small",
            [sys.executable, "-IB", ASTRA / "d65_stream.py", work, "small", work / "config.json"],
            kind="gpu",
            need=128,
            cap=190,
            timeout=6000,
        )
    g = read(guard_p)
    require(g["exit"] == g["child_rc"] == 0 and not any(g.get(k) for k in GUARD_FAILURES),
            "J 6-lane stream arm passed cleanly")
    return g


def readback_and_publish(work: Path, source_meta: dict, builds: dict, config: dict):
    prior_file = ASTRA / "D65_MATCHED_STREAM.json"
    raw_file = ASTRA / "D86_BF16_RESULT.json"
    require(sha(prior_file) == PRIOR_D65_SHA and sha(raw_file) == BF16_SHA, "pinned D65 prior & D86 BF16 baseline")
    prior = read(prior_file)["arms"]["small"]
    raw = read(raw_file)
    require(raw["posts_sha256"] == sol_d86.POST_HASH and raw["all_54_verdicts_match"] is True,
            "qualified BF16 baseline")
    batch3_stream = read(BATCH3_STREAM_PATH)
    def b3_summary(arm_obj):
        w = arm_obj["windows"]
        rw = raw["measurements"]["windows"]
        return dict(
            guard_id=arm_obj["guard"]["run_id"],
            amortized_positions_per_second=w["amortized"]["proved_positions_per_second"],
            amortized_factor=rw["amortized"]["padded_positions_per_second"] / w["amortized"]["proved_positions_per_second"],
            steady_positions_per_second=w["steady"]["proved_positions_per_second"],
            steady_factor=rw["steady"]["padded_positions_per_second"] / w["steady"]["proved_positions_per_second"],
            through_all_checks_positions_per_second=w["through_all_checks"]["proved_positions_per_second"],
            through_all_checks_factor=rw["amortized"]["padded_positions_per_second"] / w["through_all_checks"]["proved_positions_per_second"],
            steady_cpu_busy=w["steady"]["host_cpu_busy_fraction"],
            steady_gpu_busy=w["steady"]["device_gpu_busy_fraction"],
            amortized_cpu_busy=w["amortized"]["host_cpu_busy_fraction"],
            amortized_gpu_busy=w["amortized"]["device_gpu_busy_fraction"],
            peak_rss_gib=arm_obj["guard"]["peak_rss_gib"],
            peak_vram_mib=arm_obj["guard"]["peak_vram_mib"],
            median_proof_bytes=int(statistics.median(r["proof_bytes"] for r in arm_obj["requests"][6:])),
            steady_latency=arm_obj["steady_latency"],
        )
    b3_small = b3_summary(batch3_stream["arms"]["small"])
    b3_installed = b3_summary(batch3_stream["arms"]["installed"])

    arm_dir = work / "small"
    gp = work / "stream-small.guard.json"
    mp = arm_dir / "measurement.json"
    trace_p = arm_dir / "activity.json"
    g, m, trace = read(gp), read(mp), read(trace_p)
    c = config["small"]

    # Every structural check of Sol's check_d84_3_stream_retained.py adapted only for J's commit/profile/overlay.
    require(g["exit"] == g["child_rc"] == 0 and not any(g.get(k) for k in GUARD_FAILURES), "clean guard terminal")
    require(g["class"] == "gpu" and g["label"] == "astra-b6b-stream-small", "exact guard class and label")
    require(any(a.endswith("/d65_stream.py") for a in g["cmd"]) and g["cmd"][-2:] == ["small", str(work / "config.json")],
            "unchanged Astra d65_stream.py command")
    require(all(sol_d86.positive(g[k]) for k in ("child_wall_seconds", "peak_rss_gib", "peak_vram_mib")),
            "positive wall, RSS, and GPU memory")
    require(m.get("first_fold_slots") == 1 and type(m["first_fold_slots"]) is int, "explicit first_fold_slots = 1")
    require(m["source_commit"] == MERGE_COMMIT and m["source_overlay_sha256"] == PATCH_SHA, "exact commit and overlay")
    require((m["arm"], m["profile"], m["input_sha256"]) == ("small", J_PROFILE, sol_d86.POST_HASH),
            "exact J profile and 8-post stream")
    dims = ("warm_requests", "timed_requests", "verified_receipts", "prover_lanes", "prover_threads_per_lane",
            "witness_workers", "checker_lanes", "checker_threads_per_lane")
    require(tuple(m[k] for k in dims) == tuple(prior[k] for k in dims) == (6, 48, 54, 6, 8, 2, 3, 4),
            "exact D65 6-lane protocol dimensions")
    rows = m["requests"]
    require(len(rows) == 54, "54 verified requests")
    for i, (r, orig) in enumerate(zip(rows, prior["requests"], strict=True)):
        require((r["index"], r["post_index"], r["content_tokens"], r["phase"]) == (
            i, i % 8, sol_d86.POST_LENGTHS[i % 8], "warm" if i < 6 else "steady"), f"request {i} shape")
        require(all(r[k] == orig[k] for k in ("post_index", "content_tokens", "verdict")),
                f"request {i} verdict matches prior D65 & BF16")
        clock = [r[k] for k in CLOCKS]
        require(all(sol_d86.positive(v) for v in clock) and clock == sorted(clock), f"request {i} monotonic clock")
        require(type(r["proof_bytes"]) is int and 0 < r["proof_bytes"] <= J_MAX_FRAME_BYTES, f"request {i} proof bytes")
        require(len(r["events_sha256"]) == 2 and all(HEX64.fullmatch(h) for h in r["events_sha256"]), f"request {i} logs")
        require(all(HEX64.fullmatch(r[k]) for k in ("statement_sha256", "frame_inventory_sha256")), f"request {i} digests")
    require(len({r["statement_sha256"] for r in rows}) == 54, "54 distinct verified statements")

    # Sol's unchanged serve.log / check-serve.log verifier!
    logs = {role: sol_arm.read_responses(arm_dir / name, role, m, c)
            for role, name in (("prover", "serve.log"), ("guest", "check-serve.log"))}

    last_proof = max(r["proved_s"] for r in rows)
    last_check = max(r["checked_s"] for r in rows)
    second_wave = rows[6]["arrival_s"]
    require(min(r["checked_s"] for r in rows) >= last_proof and last_check <= g["child_wall_seconds"],
            "separate verification after proof stream")
    require(max(r["proved_s"] for r in rows[:6]) <= second_wave and all(r["arrival_s"] == second_wave for r in rows[6:]),
            "wave barrier between warm and steady")

    rates = {}
    for key, start, end, count in (("amortized", 0, last_proof, 54),
                                   ("steady", second_wave, last_proof, 48),
                                   ("through_all_checks", 0, last_check, 54)):
        window = m["windows"][key]
        content = sum(row["content_tokens"] for row in rows[-count:])
        speed = sol_d86.rate(window, count, content, end - start, "proved_positions", f"j/{key}")
        sol_arm.activity(trace, window, start, end)
        raw_w = raw["measurements"]["windows"]["amortized" if count == 54 else "steady"]
        require((raw_w["padded_positions"], raw_w["content_positions"]) == (count * 128, content),
                "matched BF16 window positions")
        rates[key] = dict(
            seconds=end - start,
            proved_positions=count * 128,
            content_positions=content,
            proved_positions_per_second=speed,
            content_positions_per_second=content / (end - start),
            raw_bf16_positions_per_second=raw_w["padded_positions_per_second"],
            raw_bf16_over_proved=raw_w["padded_positions_per_second"] / speed,
            host_cpu_busy_fraction=window["host_cpu_busy_fraction"],
            device_gpu_busy_fraction=window["device_gpu_busy_fraction"],
            peak_sampled_gpu_mib=window["peak_sampled_gpu_mib"],
        )

    steady_rows = rows[6:]
    steady_latency = dict(
        arrival_to_proved=d65_pair.distribution([r["proved_s"] - r["arrival_s"] for r in steady_rows]),
        native_prover_service=d65_pair.distribution([r["prover_service_s"] for r in steady_rows]),
        arrival_to_verified=d65_pair.distribution([r["checked_s"] - r["arrival_s"] for r in steady_rows]),
        native_guest_service=d65_pair.distribution([r["guest_service_s"] for r in steady_rows]),
    )
    proof_bytes_set = sorted({r["proof_bytes"] for r in rows})
    median_proof_bytes = int(statistics.median(r["proof_bytes"] for r in steady_rows))

    compact_guard = {k: g[k] for k in (
        "run_id", "ts_end", "class", "label", "exit", "child_rc",
        "child_wall_seconds", "peak_rss_gib", "peak_vram_mib", "min_mem_available_gib"
    )}

    readback_obj = dict(
        schema="zk60-w16b6j-stream-retained-readback/1",
        scope="Independent readback of J's matched 6-lane stream using Sol's unchanged readback_d65_arm.py / readback_d86_bf16.py helpers, adapted from check_d84_3_stream_retained.py only for J's merge commit, 2-file resident selector patch, and J profile/identity.",
        adapted_from="results/zk60_sol_20261105_w16r3/b6b/classifier/d84/check_d84_3_stream_retained.py",
        adaptations=[
            "Commit pinned to J merge e8b8b4099bd83197ee34e8d603fdffe95930b1e0 (6-crate clean c84979ee...)",
            "Resident selector overlay pinned to stream_resident_w16b6j.patch (6c5e251f..., 2 files: classify_w16r2.rs + classify_serve.rs)",
            "Profile and identity pinned to w16b6j-dev-only/1 (a7d627c3...) with max_frame_bytes 32,014,772",
            "All clock, wave-barrier, 54-verdict, activity-trace, serve.log/check-serve.log, and D86 BF16 rate checks run unchanged via readback_d65_arm.py and readback_d86_bf16.py",
        ],
        arm="small",
        profile=J_PROFILE,
        trained_identity=J_IDENTITY,
        explicit_slots=1,
        source_commit=MERGE_COMMIT,
        guarded_terminal_id=g["run_id"],
        peak_rss_gib=g["peak_rss_gib"],
        peak_vram_mib=g["peak_vram_mib"],
        verified_receipts=len(rows),
        median_proof_bytes=median_proof_bytes,
        unique_proof_byte_sizes=proof_bytes_set,
        windows=rates,
        steady_latency=steady_latency,
        retained_prover_and_verifier_log_sha256=logs,
        guard_sha256=sha(gp),
        measurement_sha256=sha(mp),
        source_sha256=sha(work / "source.json"),
        baseline_bf16_sha256=BF16_SHA,
    )

    published_stream = dict(
        schema="zk60-w16b6j-matched-stream/1",
        status="passed",
        source=source_meta,
        builds=builds,
        baseline_bf16=dict(
            result_sha256=BF16_SHA,
            amortized_positions_per_s=raw["measurements"]["windows"]["amortized"]["padded_positions_per_second"],
            steady_positions_per_s=raw["measurements"]["windows"]["steady"]["padded_positions_per_second"],
            all_54_verdicts_match=True,
        ),
        arm=dict(
            **m,
            guard=compact_guard,
            guard_sha256=sha(gp),
            steady_latency=steady_latency,
            d86_factors=rates,
            median_proof_bytes=median_proof_bytes,
            unique_proof_byte_sizes=proof_bytes_set,
        ),
        comparison_vs_batch3_slots_1=dict(
            batch3_stream_sha256=sha(BATCH3_STREAM_PATH),
            batch3_merge=batch3_stream["source"]["commit"],
            j_vs_batch3_small=dict(
                steady_pos_per_s_ratio=rates["steady"]["proved_positions_per_second"] / b3_small["steady_positions_per_second"],
                amortized_pos_per_s_ratio=rates["amortized"]["proved_positions_per_second"] / b3_small["amortized_positions_per_second"],
                through_checks_pos_per_s_ratio=rates["through_all_checks"]["proved_positions_per_second"] / b3_small["through_all_checks_positions_per_second"],
                peak_rss_delta_gib=round(g["peak_rss_gib"] - b3_small["peak_rss_gib"], 2),
                peak_vram_delta_mib=g["peak_vram_mib"] - b3_small["peak_vram_mib"],
                proof_bytes_delta=median_proof_bytes - int(b3_small["median_proof_bytes"]),
            ),
            batch3_small_reference=b3_small,
            batch3_installed_reference=b3_installed,
        ),
    )

    stream_sha = write_portable(HERE / "W16B6J_MATCHED_STREAM_SLOTS_1.json", published_stream)
    readback_sha = write_portable(HERE / "W16B6J_STREAM_READBACK.json", readback_obj)
    write_portable(work / "W16B6J_MATCHED_STREAM_SLOTS_1.json", published_stream)
    write_portable(work / "W16B6J_STREAM_READBACK.json", readback_obj)

    md = f"""# Shieldstral 3B J (`w16b6j-dev-only/1`) Matched 6-Lane Stream & D86 BF16 Factor

Measured on Apple M3 Ultra on J merge commit `{MERGE_COMMIT}` (`w16b6j-dev-v1`) with the 2-file resident profile selector overlay (`stream_resident_w16b6j.patch`, SHA-256 `{PATCH_SHA[:12]}…`), using Astra's unchanged `d65_stream.py` protocol (8 public posts, 6 prover lanes × 8 threads, 16 GiB witness cache, 6 warm + 48 timed arrivals, `first_fold_slots = 1`, separate no-Metal CPU-only verifier with 3 lanes × 4 threads, all 54 receipts checked and matching the isolated BF16 baseline `{BF16_SHA[:12]}…`).

## Throughput & D86 BF16 Factor (vs Batch 3 `/2` and Installed `W16R2` at `slots = 1`)

| Profile | Cold (pos/s) | Cold Factor | Steady (pos/s) | Steady Factor | Through-Checks (pos/s) | Through-Checks Factor | Median Proof (B) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Raw BF16 (isolated) | {raw['measurements']['windows']['amortized']['padded_positions_per_second']:,.2f} | 1.00× | {raw['measurements']['windows']['steady']['padded_positions_per_second']:,.2f} | 1.00× | — | — | — |
| Installed W16R2 (Batch 3) | {b3_installed['amortized_positions_per_second']:.3f} | {b3_installed['amortized_factor']:.2f}× | {b3_installed['steady_positions_per_second']:.3f} | {b3_installed['steady_factor']:.2f}× | {b3_installed['through_all_checks_positions_per_second']:.3f} | {b3_installed['through_all_checks_factor']:.2f}× | {int(b3_installed['median_proof_bytes']):,} |
| Compact `/2` (Batch 3, slots=1) | {b3_small['amortized_positions_per_second']:.3f} | {b3_small['amortized_factor']:.2f}× | {b3_small['steady_positions_per_second']:.3f} | {b3_small['steady_factor']:.2f}× | {b3_small['through_all_checks_positions_per_second']:.3f} | {b3_small['through_all_checks_factor']:.2f}× | {int(b3_small['median_proof_bytes']):,} |
| **Joint J (`w16b6j`, slots=1)** | **{rates['amortized']['proved_positions_per_second']:.3f}** | **{rates['amortized']['raw_bf16_over_proved']:.2f}×** | **{rates['steady']['proved_positions_per_second']:.3f}** | **{rates['steady']['raw_bf16_over_proved']:.2f}×** | **{rates['through_all_checks']['proved_positions_per_second']:.3f}** | **{rates['through_all_checks']['raw_bf16_over_proved']:.2f}×** | **{median_proof_bytes:,}** |

## Latency, Utilization, and 6-Lane Peak Memory

| Metric | Compact `/2` (Batch 3, slots=1) | Joint J (`w16b6j`, slots=1) | Delta (J vs `/2`) |
| --- | ---: | ---: | ---: |
| Arrival-to-proved p50 / p95 (s) | {b3_small['steady_latency']['arrival_to_proved']['p50_s']:.2f} / {b3_small['steady_latency']['arrival_to_proved']['p95_s']:.2f} | {steady_latency['arrival_to_proved']['p50_s']:.2f} / {steady_latency['arrival_to_proved']['p95_s']:.2f} | — |
| Prover service p50 / p95 (s) | {b3_small['steady_latency']['native_prover_service']['p50_s']:.2f} / {b3_small['steady_latency']['native_prover_service']['p95_s']:.2f} | {steady_latency['native_prover_service']['p50_s']:.2f} / {steady_latency['native_prover_service']['p95_s']:.2f} | — |
| Arrival-to-verified p50 / p95 (s) | {b3_small['steady_latency']['arrival_to_verified']['p50_s']:.2f} / {b3_small['steady_latency']['arrival_to_verified']['p95_s']:.2f} | {steady_latency['arrival_to_verified']['p50_s']:.2f} / {steady_latency['arrival_to_verified']['p95_s']:.2f} | — |
| Steady host CPU / GPU busy | {100*b3_small['steady_cpu_busy']:.2f}% / {100*b3_small['steady_gpu_busy']:.2f}% | {100*rates['steady']['host_cpu_busy_fraction']:.2f}% / {100*rates['steady']['device_gpu_busy_fraction']:.2f}% | — |
| Amortized host CPU / GPU busy | — | {100*rates['amortized']['host_cpu_busy_fraction']:.2f}% / {100*rates['amortized']['device_gpu_busy_fraction']:.2f}% | — |
| Peak RSS (GiB) | {b3_small['peak_rss_gib']:.2f} | **{g['peak_rss_gib']:.2f}** | {g['peak_rss_gib'] - b3_small['peak_rss_gib']:+.2f} GiB |
| Peak GPU memory (MiB) | {b3_small['peak_vram_mib']:,} | **{g['peak_vram_mib']:,}** | {g['peak_vram_mib'] - b3_small['peak_vram_mib']:+,} MiB |

## Guard IDs & Provenance

- Metal prover build: guard `{builds['prover']['guard_id']}` (`{builds['prover']['executable_sha256'][:12]}…`, seeded-coin absent).
- No-Metal CPU verifier build: guard `{builds['guest']['guard_id']}` (`{builds['guest']['executable_sha256'][:12]}…`, seeded-coin absent).
- Matched 6-lane stream arm (`astra-b6b-stream-small`): guard `{g['run_id']}` (`exit=0`, `{g['child_wall_seconds']:.1f} s`, peak `{g['peak_rss_gib']:.2f} GiB` RSS, `{g['peak_vram_mib']:,} MiB` GPU).
- Records: `W16B6J_MATCHED_STREAM_SLOTS_1.json` (`{stream_sha[:12]}…`), `W16B6J_STREAM_READBACK.json` (`{readback_sha[:12]}…`).
"""
    md_sha = write_text_portable(HERE / "W16B6J_STREAM_REPORT.md", md)
    write_text_portable(work / "W16B6J_STREAM_REPORT.md", md)

    return dict(
        status="passed",
        guard_id=g["run_id"],
        steady_pos_per_s=round(rates["steady"]["proved_positions_per_second"], 3),
        steady_factor=round(rates["steady"]["raw_bf16_over_proved"], 2),
        amortized_pos_per_s=round(rates["amortized"]["proved_positions_per_second"], 3),
        amortized_factor=round(rates["amortized"]["raw_bf16_over_proved"], 2),
        through_checks_pos_per_s=round(rates["through_all_checks"]["proved_positions_per_second"], 3),
        through_checks_factor=round(rates["through_all_checks"]["raw_bf16_over_proved"], 2),
        peak_rss_gib=g["peak_rss_gib"],
        peak_vram_mib=g["peak_vram_mib"],
        median_proof_bytes=median_proof_bytes,
        stream_json_sha256=stream_sha,
        readback_json_sha256=readback_sha,
        report_md_sha256=md_sha,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    a = p.parse_args()
    work = a.work.resolve()
    source_meta, builds, config = prepare_and_build(work)
    run_stream_arm(work)
    summary = readback_and_publish(work, source_meta, builds, config)
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
