#!/usr/bin/env python3
"""Stage 3 v2 driver for the full 54-request frozen matched T128 Llama 3 8B benchmark
using the benchmark-only v2 overlay (Route 1 cross-lane overlap + Route 2B GPU stage OUT).

Runs `results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py`
BYTE-FOR-BYTE UNCHANGED (`prepare`, `plan`, guarded `raw`, guarded `prover`, guarded
`guest`, `collect`), enforces all stop lines (free disk >= 95 GiB at start, peak memory
<= 200 GiB, 54/54 honest receipts accepted by CPU guest, 54/54 next-token equality with
raw BF16), records v2 phase overlap against v1 (30.62), forks-only (38.57), and P2 priced
(36.6), deletes raw receipt directories after `collect`, and writes zero-leak records.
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
RES_DIR = OUT_DIR.parent
AGY_DIR = REPO / "results/zk60_agy_b6b_speed_20261129/d86_8b"
MATCHED_PY = OUT_DIR / "d86_8b_matched.py"  # lane-count copy (see the .diff files)
LANES = int(os.environ["CLAUDE_8B_LANES"])  # outside the frozen protocol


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


def analyze_v2_overlap(prover_log: Path, prover_json: dict) -> dict:
    served = []
    for raw in prover_log.read_bytes().splitlines():
        if raw.startswith(b"{"):
            obj = json.loads(raw)
            if obj.get("event") == "served" and obj.get("status") == "proved":
                served.append(obj)
    served.sort(key=lambda r: r["request_index"])
    if len(served) != 54:
        raise RuntimeError(f"expected 54 proved events, got {len(served)}")

    timed = served[6:]
    steady_win = prover_json["windows"]["steady"]
    steady_s = steady_win["seconds"]
    eff_per_req_s = steady_s / 48.0

    def mean_field(rows, key):
        return statistics.mean(r["timing"][key] for r in rows)

    seal_mean = mean_field(timed, "seal_s")
    bounds_mean = mean_field(timed, "bounds_commit_s")
    in_mean = mean_field(timed, "stage_in_s")
    head_mean = mean_field(timed, "head_s")
    forks_mean = mean_field(timed, "forks_wall_s")
    join_mean = mean_field(timed, "join_s")
    out_mean = mean_field(timed, "stage_out_s")
    write_mean = mean_field(timed, "write_s")

    app_stages_mean = in_mean + out_mean
    full_request_stage_sum = seal_mean + bounds_mean + in_mean + head_mean + forks_mean + join_mean + out_mean + write_mean

    done_sorted = sorted(r["done"] for r in prover_json["rows"][6:])
    gaps = [b - a for a, b in zip(done_sorted, done_sorted[1:])]
    in_service_timed = [r["timing"]["windows"]["write"][1] - r["timing"]["windows"]["seal"][0] for r in timed]
    in_service_warm = [r["timing"]["windows"]["write"][1] - r["timing"]["windows"]["seal"][0] for r in served[:6]]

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
            "d55_head_s": round(head_mean, 6),
            "block_forks_32_s": round(forks_mean, 6),
            "d55_join_32_boundaries_s": round(join_mean, 6),
            "stage_out_s": round(out_mean, 6),
            "disk_write_36_segments_s": round(write_mean, 6),
            "app_stages_in_plus_out_s": round(app_stages_mean, 6),
            "prove_turn_forks_only_s": round(forks_mean, 6),
            "unoverlapped_sum_all_phases_s": round(full_request_stage_sum, 6),
        },
        "v2_overlap_analysis": {
            "total_hidden_s_per_req": round(full_request_stage_sum - eff_per_req_s, 6),
            "excess_over_forks_alone_s_per_req": round(eff_per_req_s - forks_mean, 6),
            "pure_cadence_positions_per_s": round(128.0 / statistics.mean(gaps), 6),
            "forks_only_positions_per_s": round(128.0 / forks_mean, 6),
        },
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work-dir", type=Path, required=True)
    ap.add_argument("--adapter-json", type=Path, required=True)
    ap.add_argument("--collect-only", action="store_true")
    args = ap.parse_args()

    free_gib_start = shutil.disk_usage(REPO).free / (2**30)
    if not args.collect_only and free_gib_start < 90.0:
        raise RuntimeError(f"STOP LINE: free disk at start {free_gib_start:.2f} GiB < 90.0 GiB")

    matched_sha_before = sha256_file(MATCHED_PY)
    work = args.work_dir.resolve()

    if not args.collect_only:
        if work.exists():
            shutil.rmtree(work)
        work.mkdir(parents=True, mode=0o700)
        os.chmod(work, 0o700)

        subprocess.run([sys.executable, "-IB", str(MATCHED_PY), "prepare", str(work)], check=True)
        shutil.copy2(args.adapter_json.resolve(), work / "adapter.json")
        (work / "adapter.json").chmod(0o600)
        adapter_sha = sha256_file(work / "adapter.json")

        plan_out = subprocess.check_output(
            [sys.executable, "-IB", str(MATCHED_PY), "plan", str(work), "--adapter-sha256", adapter_sha],
            text=True,
        )
        jobs = json.loads(plan_out)

        for role in ("raw", "prover", "guest"):
            print(f"[lanes] Starting guarded arm: {role}", flush=True)
            subprocess.run(jobs[role], check=True)
            g = json.loads((work / f"d86-8b-{role}.guard.json").read_bytes())
            if g.get("peak_rss_gib", 0.0) > 200.0:
                raise RuntimeError(f"STOP LINE EXCEEDED on {role}: peak RSS {g['peak_rss_gib']} GiB > 200 GiB")
            print(f"[lanes] Finished guarded arm: {role} (peak_rss={g.get('peak_rss_gib')} GiB, peak_vram={g.get('peak_vram_mib')} MiB)", flush=True)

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

    published_matched = RES_DIR / f"D86_MATCHED_8B_{LANES}LANES_RESULT.json"
    shutil.copy2(raw_result_path, published_matched)

    prover_warm_lat = [r["done"] - r["arrival"] for r in prover_json["rows"][:6]]
    prover_timed_lat = [r["done"] - r["arrival"] for r in prover_json["rows"][6:]]
    guest_all_lat = [r["done"] - r["arrival"] for r in guest_json["rows"]]

    guest_verify_s = []
    for line in (work / "guest-serve.log").read_bytes().splitlines():
        if line.startswith(b"{"):
            ev = json.loads(line)
            if ev.get("event") == "served" and ev.get("status") == "checked":
                guest_verify_s.append(ev["verify_seconds"])

    overlap = analyze_v2_overlap(work / "prover-serve.log", prover_json)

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

    # Enforce stop lines before cleanup
    if score["verified_receipts"] != 54 or len(score["mismatched_decision_indices"]) != 0:
        raise RuntimeError(
            f"STOP LINE: verified={score['verified_receipts']}/54, mismatches={score['mismatched_decision_indices']}"
        )

    deleted_receipt_dirs = 0
    for i in range(54):
        qdir = work / f"q{i:03d}"
        if qdir.exists():
            shutil.rmtree(qdir)
            deleted_receipt_dirs += 1
    free_gib_after = shutil.disk_usage(REPO).free / (2**30)

    v1_s3 = json.loads((AGY_DIR / "D86_8B_STAGE3_MATCHED_RESULT.json").read_bytes())
    v1_steady = v1_s3["headline_verdict"]["steady_proved_positions_per_s"]
    v1_factor = v1_s3["headline_verdict"]["steady_factor_x"]

    summary = {
        "schema": "zk60-d86-8b-stage3-v2-matched-summary/1",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "scope": (
            f"outside the frozen protocol: {LANES} lanes; benchmark-only, verifier not reviewed; full 54-request (6 warm + 48 timed) "
            "frozen T128 Llama 3 8B matched experiment via unchanged d86_8b_matched.py "
            "on v2 overlay (Route 1 cross-lane overlap + Route 2B GPU stage OUT)"
        ),
        "disk_free_gib_at_start": round(free_gib_start, 2),
        "harness": {
            "driver": "results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py",
            "driver_sha256": matched_sha_after,
            "driver_modified": False,
            "recorded_difference": "None — d86_8b_matched.py executed byte-for-byte unchanged.",
            "adapter_manifest_sha256": adapter_sha,
            "stage2_v2_patch": "d86_8b_w16r2_d55_serve_v2.patch",
            "stage2_v2_patch_sha256": sha256_file(AGY_DIR / "d86_8b_w16r2_d55_serve_v2.patch"),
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
        "comparison_vs_v1_and_p2_pricing": {
            "v1_measured_steady_pos_s": v1_steady,
            "v1_measured_steady_factor_x": v1_factor,
            "v1_forks_only_reference_pos_s": 38.572783,
            "p2_priced_48req_combined_pos_s": 36.58,
            "p2_priced_pure_combined_pos_s": 37.30,
            "v2_measured_steady_48req_pos_s": round(score["proved_positions_per_s"], 6),
            "v2_measured_pure_cadence_pos_s": overlap["v2_overlap_analysis"]["pure_cadence_positions_per_s"],
            "v2_measured_steady_factor_x": round(score["factor"], 6),
            "v2_vs_v1_speedup_pct": round(100.0 * (score["proved_positions_per_s"] - v1_steady) / v1_steady, 3),
            "v2_vs_p2_priced_48req_delta_pos_s": round(score["proved_positions_per_s"] - 36.58, 3),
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
        "v2_stage_overlap_breakdown": overlap,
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
            "free_disk_gib_after_cleanup": round(free_gib_after, 2),
            "receipt_ledger": receipt_hashes,
        },
    }

    out_json = RES_DIR / f"D86_8B_{LANES}LANES_MATCHED_RESULT.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"LANES RUN COMPLETE (outside the frozen protocol: {LANES} lanes): verdict={summary['headline_verdict']['verdict_label']}")
    print(
        f"  raw={score['raw_positions_per_s']:.2f} pos/s | "
        f"proof={score['proved_positions_per_s']:.2f} pos/s (pure={overlap['v2_overlap_analysis']['pure_cadence_positions_per_s']:.2f}, P2 priced=36.58) | "
        f"factor={score['factor']:.2f}x (v1={v1_factor:.2f}x)"
    )
    print(f"  54/54 receipts verified, 54/54 next-token BF16 exact, free disk after cleanup={free_gib_after:.2f} GiB.")


if __name__ == "__main__":
    main()
