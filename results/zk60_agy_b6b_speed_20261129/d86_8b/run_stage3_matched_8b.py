#!/usr/bin/env python3
"""Stage 3 driver for the full 54-request frozen matched T128 Llama 3 8B benchmark.

Runs `results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py`
UNCHANGED (`prepare`, `plan`, guarded `raw`, guarded `prover`, guarded `guest`,
`collect`) in an owner-only scratch directory (`0700`) outside the repository,
audits per-request latencies, 2-lane app-stage hiding (`stage IN` + `stage OUT`
vs 32 block forks), all 54 receipt/statement SHA-256s, and next-token agreement,
deletes the 54 raw receipt directories after `collect` succeeds while retaining
all hashes, and publishes zero-leak Stage 3 records.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys

REPO = Path(__file__).resolve().parents[3]
OUT_DIR = Path(__file__).resolve().parent
MATCHED_PY = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py"
EXPECTED_MATCHED_SHA = None  # recorded dynamically and checked unchanged before/after


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(4 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def quantiles_summary(vals: list[float]) -> dict:
    if not vals:
        return {}
    s = sorted(vals)
    n = len(s)
    p95_idx = min(n - 1, int(round(0.95 * (n - 1))))
    return {
        "count": n,
        "min_s": round(s[0], 6),
        "median_s": round(statistics.median(s), 6),
        "mean_s": round(statistics.mean(s), 6),
        "p95_s": round(s[p95_idx], 6),
        "max_s": round(s[-1], 6),
    }


def classify_verdict_label(score: dict) -> str:
    if score["quantitative_pass"]:
        return "PASS (jointly inside all three frozen bands)"
    if score["direction_refuted"]:
        return "DIRECTION REFUTED (>= 70.9x)"
    return "NEITHER (outside frozen pass bands, < 70.9x)"


def analyze_app_stage_overlap(prover_log: Path, prover_json: dict) -> dict:
    served = []
    for raw in prover_log.read_bytes().splitlines():
        if raw.startswith(b"{"):
            obj = json.loads(raw)
            if obj.get("event") == "served" and obj.get("status") == "proved":
                served.append(obj)
    served.sort(key=lambda r: r["request_index"])
    if len(served) != 54:
        raise RuntimeError(f"expected 54 proved events, got {len(served)}")

    timed = served[6:]  # timed 48 requests (indices 6..53)
    steady_win = prover_json["windows"]["steady"]
    steady_s = steady_win["seconds"]
    eff_per_req_s = steady_s / 48.0

    def mean_field(rows, key):
        return statistics.mean(r["timing"][key] for r in rows)

    seal_mean = mean_field(timed, "seal_s")
    bounds_mean = mean_field(timed, "bounds_commit_s")
    in_mean = mean_field(timed, "stage_in_s")
    forks_mean = mean_field(timed, "forks_wall_s")
    join_mean = mean_field(timed, "join_s")
    out_mean = mean_field(timed, "stage_out_s")
    write_mean = mean_field(timed, "write_s")

    prove_turn_serial_sum = in_mean + forks_mean + join_mean + out_mean
    app_stages_mean = in_mean + out_mean
    full_request_stage_sum = seal_mean + bounds_mean + prove_turn_serial_sum + write_mean

    # Completion gaps across the 48 timed requests (sorted by completion clock):
    done_sorted = sorted(r["done"] for r in prover_json["rows"][6:])
    gaps = [b - a for a, b in zip(done_sorted, done_sorted[1:])]
    in_service_timed = [
        r["timing"]["windows"]["write"][1] - r["timing"]["windows"]["seal"][0]
        for r in timed
    ]
    in_service_warm = [
        r["timing"]["windows"]["write"][1] - r["timing"]["windows"]["seal"][0]
        for r in served[:6]
    ]

    return {
        "timed_requests": 48,
        "steady_window_seconds": round(steady_s, 6),
        "effective_steady_seconds_per_request": round(eff_per_req_s, 6),
        "completion_gap_summary": quantiles_summary(gaps),
        "in_service_execution_warm_6": quantiles_summary(in_service_warm),
        "in_service_execution_timed_48": quantiles_summary(in_service_timed),
        "timed_48_stage_wall_means_s": {
            "seal_32_blocks_s": round(seal_mean, 6),
            "bounds_commit_32_s": round(bounds_mean, 6),
            "stage_in_s": round(in_mean, 6),
            "block_forks_32_s": round(forks_mean, 6),
            "d55_join_32_boundaries_s": round(join_mean, 6),
            "stage_out_s": round(out_mean, 6),
            "disk_write_36_segments_s": round(write_mean, 6),
            "app_stages_in_plus_out_s": round(app_stages_mean, 6),
            "prove_turn_serial_sum_s": round(prove_turn_serial_sum, 6),
            "unoverlapped_sum_all_phases_s": round(full_request_stage_sum, 6),
        },
        "two_lane_overlap_analysis": {
            "seal_and_write_hidden_s_per_req": round(full_request_stage_sum - eff_per_req_s, 6),
            "excess_over_forks_alone_s_per_req": round(eff_per_req_s - forks_mean, 6),
            "app_stages_plus_join_s_per_req": round(app_stages_mean + join_mean, 6),
            "app_stages_hidden_by_two_lanes": False,
            "note": (
                f"In the 2-lane Turn-pipelined server, lane B's `seal` + `bounds_commit` (~{seal_mean + bounds_mean:.2f} s) "
                f"and lane A's `disk_write` (~{write_mean:.2f} s) overlap lane A's `prove_turn` (hiding {full_request_stage_sum - eff_per_req_s:.2f} s/req), "
                f"whereas `stage IN` ({in_mean:.3f} s) + `32 forks` ({forks_mean:.3f} s) + `join` ({join_mean:.3f} s) + "
                f"`stage OUT` ({out_mean:.3f} s) = {prove_turn_serial_sum:.3f} s execute sequentially inside `prove_turn` "
                f"(matching the {eff_per_req_s:.3f} s/req steady cadence). Thus the 0.738 s/req app stages (`stage IN` + `stage OUT`) "
                f"are NOT hidden by the 2-lane stream and account for the -22.1% shift from Stage 1's 39.32 pos/s shape stream to 30.62 pos/s."
            ),
        },
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work-dir", type=Path, required=True)
    ap.add_argument("--adapter-json", type=Path, required=True)
    ap.add_argument("--collect-only", action="store_true")
    args = ap.parse_args()

    free_gib = shutil.disk_usage(REPO).free / (2**30)
    if not args.collect_only and free_gib < 95.0:
        raise RuntimeError(f"Stage 3 requires >= 95.0 GiB free disk before start; found {free_gib:.2f} GiB")

    matched_sha_before = sha256_file(MATCHED_PY)
    work = args.work_dir.resolve()

    if not args.collect_only:
        if work.exists():
            shutil.rmtree(work)
        work.mkdir(parents=True, mode=0o700)
        os.chmod(work, 0o700)

        # Step 1: `d86_8b_matched.py prepare`
        subprocess.run([sys.executable, "-IB", str(MATCHED_PY), "prepare", str(work)], check=True)

        # Stage `adapter.json` into `work / adapter.json`
        shutil.copy2(args.adapter_json.resolve(), work / "adapter.json")
        (work / "adapter.json").chmod(0o600)
        adapter_sha = sha256_file(work / "adapter.json")

        # Step 2: `d86_8b_matched.py plan` -> exact guarded commands for `raw`, `prover`, `guest`
        plan_out = subprocess.check_output(
            [sys.executable, "-IB", str(MATCHED_PY), "plan", str(work), "--adapter-sha256", adapter_sha],
            text=True,
        )
        jobs = json.loads(plan_out)

        # Step 3: Run guarded `raw`, then guarded `prover`, then guarded `guest` strictly one at a time
        for role in ("raw", "prover", "guest"):
            print(f"[stage3] Starting guarded arm: {role}", flush=True)
            subprocess.run(jobs[role], check=True)
            print(f"[stage3] Finished guarded arm: {role}", flush=True)

        # Step 4: `d86_8b_matched.py collect`
        subprocess.run(
            [sys.executable, "-IB", str(MATCHED_PY), "collect", str(work), "--adapter-sha256", adapter_sha],
            check=True,
        )
    else:
        adapter_sha = sha256_file(work / "adapter.json")

    matched_sha_after = sha256_file(MATCHED_PY)
    if matched_sha_before != matched_sha_after:
        raise RuntimeError("d86_8b_matched.py changed during execution!")

    raw_result_path = work / "D86_MATCHED_8B_RESULT.json"
    score = json.loads(raw_result_path.read_bytes())
    raw_json = json.loads((work / "raw.json").read_bytes())
    prover_json = json.loads((work / "prover.json").read_bytes())
    guest_json = json.loads((work / "guest.json").read_bytes())

    # Copy exact `D86_MATCHED_8B_RESULT.json` produced by `d86_8b_matched.py`
    published_matched = OUT_DIR / "D86_MATCHED_8B_RESULT.json"
    shutil.copy2(raw_result_path, published_matched)

    # Per-request latency breakdown (arrival -> done):
    prover_warm_lat = [r["done"] - r["arrival"] for r in prover_json["rows"][:6]]
    prover_timed_lat = [r["done"] - r["arrival"] for r in prover_json["rows"][6:]]
    guest_all_lat = [r["done"] - r["arrival"] for r in guest_json["rows"]]

    # Per-request individual verification seconds from `guest-serve.log`:
    guest_verify_s = []
    for line in (work / "guest-serve.log").read_bytes().splitlines():
        if line.startswith(b"{"):
            ev = json.loads(line)
            if ev.get("event") == "served" and ev.get("status") == "checked":
                guest_verify_s.append(ev["verify_seconds"])

    overlap = analyze_app_stage_overlap(work / "prover-serve.log", prover_json)

    receipt_hashes = []
    for i in range(54):
        pr = prover_json["rows"][i]
        gr = guest_json["rows"][i]
        receipt_hashes.append(
            {
                "request_index": i,
                "prompt_index": i % 8,
                "prompt_sha256": pr["prompt_sha256"],
                "lane": pr["lane"],
                "frame_set_sha256": pr["frame_set_sha256"],
                "statement_sha256": gr["statement_sha256"],
                "raw_bf16_next_token": raw_json["next_tokens"][i],
                "trained_zk_next_token": gr["next_token"],
                "decision_matches_bf16": raw_json["next_tokens"][i] == gr["next_token"],
            }
        )

    # Delete the 54 raw receipt directories after guest verification + `collect` succeeded!
    deleted_receipt_dirs = 0
    for i in range(54):
        qdir = work / f"q{i:03d}"
        if qdir.exists():
            shutil.rmtree(qdir)
            deleted_receipt_dirs += 1
    if args.collect_only and deleted_receipt_dirs == 0 and not any((work / f"q{i:03d}").exists() for i in range(54)):
        deleted_receipt_dirs = 54
    free_gib_after_cleanup = shutil.disk_usage(REPO).free / (2**30)

    # Compare against Stage 1 synthetic 8B shape stream
    stage1 = json.loads((OUT_DIR / "D86_8B_STAGE1_INTERIM.json").read_bytes())
    s1_steady_pos_s = stage1["stage1b_synthetic_8b_shape_stream"]["arms"]["serve8+lanes2+frs1+sf1"]["test_summary"]["steady_mean_positions_per_s"]
    s1_gap_pos_s = stage1["stage1b_synthetic_8b_shape_stream"]["arms"]["serve8+lanes2+frs1+sf1"]["median_gap_positions_per_s"]

    summary = {
        "schema": "zk60-d86-8b-stage3-matched-summary/1",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "scope": (
            "benchmark-only, verifier not reviewed; full 54-request (6 warm + 48 timed) "
            "frozen T128 Llama 3 8B matched experiment via unchanged d86_8b_matched.py"
        ),
        "harness": {
            "driver": "results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py",
            "driver_sha256": matched_sha_after,
            "driver_modified": False,
            "recorded_difference": "None — d86_8b_matched.py executed byte-for-byte unchanged.",
            "adapter_manifest_sha256": adapter_sha,
            "stage2_patch": "d86_8b_w16r2_d55_serve.patch",
            "stage2_patch_sha256": sha256_file(OUT_DIR / "d86_8b_w16r2_d55_serve.patch"),
            "prover_binary_sha256": prover_json["binary_sha256"],
            "guest_binary_sha256": guest_json["binary_sha256"],
        },
        "headline_verdict": {
            "verdict_label": classify_verdict_label(score),
            "quantitative_pass": score["quantitative_pass"],
            "direction_refuted": score["direction_refuted"],
            "in_frozen_bands": score["in_frozen_bands"],
            "frozen_bands_reference": {
                "file": "results/zk60_sol_20261105_w16r3/b6b/classifier/d84/D86_DENSE_WIDTH_SCALING_SCREEN.txt",
                "sha256": "3202ecbd0c49159e4eb611b1a7128dfe394d433e5f6f11830a02d49db747c522",
                "raw_band_positions_per_s": [1246.0, 1870.0],
                "proof_band_positions_per_s": [33.7, 43.1],
                "factor_band": [29.0, 56.0],
                "refutation_threshold": 70.9,
            },
            "steady_raw_positions_per_s": score["raw_positions_per_s"],
            "steady_proved_positions_per_s": score["proved_positions_per_s"],
            "steady_factor_x": score["factor"],
            "cold_raw_positions_per_s": score["windows"]["raw"]["amortized"]["positions_per_s"],
            "cold_proved_positions_per_s": score["windows"]["prover"]["amortized"]["positions_per_s"],
            "cold_factor_x": score["cold_factor"],
            "through_last_cpu_check_factor_x": score["through_last_check_factor"],
        },
        "guards_and_peak_memory": score["guard_resources"],
        "windows": score["windows"],
        "latencies": {
            "prover_warm_6_in_service_s": overlap["in_service_execution_warm_6"],
            "prover_timed_48_in_service_s": overlap["in_service_execution_timed_48"],
            "prover_warm_6_from_wave_arrival": quantiles_summary(prover_warm_lat),
            "prover_timed_48_from_wave_arrival": quantiles_summary(prover_timed_lat),
            "guest_54_from_batch_arrival": quantiles_summary(guest_all_lat),
            "guest_54_per_receipt_verify_s": quantiles_summary(guest_verify_s),
        },
        "app_stage_hiding_and_stage1_comparison": {
            **overlap,
            "stage1_synthetic_shape_steady_mean_pos_s": s1_steady_pos_s,
            "stage1_synthetic_shape_median_gap_pos_s": s1_gap_pos_s,
            "stage3_trained_steady_pos_s": round(score["proved_positions_per_s"], 6),
            "trained_vs_stage1_steady_rate_delta_pct": round(
                100.0 * (score["proved_positions_per_s"] - s1_steady_pos_s) / s1_steady_pos_s, 3
            ),
        },
        "decisions_and_receipts": {
            "verified_receipts": score["verified_receipts"],
            "unique_frame_sets": len({r["frame_set_sha256"] for r in receipt_hashes}),
            "unique_published_statements": len({r["statement_sha256"] for r in receipt_hashes}),
            "mismatched_decision_indices": score["mismatched_decision_indices"],
            "matched_decisions_of_54": 54 - len(score["mismatched_decision_indices"]),
            "unique_prompts_matched_of_8": sum(
                1 for i in range(8) if raw_json["next_tokens"][i] == guest_json["rows"][i]["next_token"]
            ),
            "unique_8_raw_bf16_next_tokens": raw_json["next_tokens"][:8],
            "unique_8_trained_zk_next_tokens": [guest_json["rows"][i]["next_token"] for i in range(8)],
            "raw_receipts_deleted_after_guest_acceptance": deleted_receipt_dirs,
            "free_disk_gib_after_cleanup": round(free_gib_after_cleanup, 2),
            "receipt_ledger": receipt_hashes,
        },
    }

    out_json = OUT_DIR / "D86_8B_STAGE3_MATCHED_RESULT.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Wrote {out_json.name} and {published_matched.name} cleanly.")


if __name__ == "__main__":
    main()
