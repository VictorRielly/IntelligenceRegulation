#!/usr/bin/env python3
"""Frozen matched T128 Llama 3 8B run for the Route 1 (v2) prover.

Adapted from results/zk60_agy_b6b_speed_20261129/d86_8b/run_stage3_matched_8b.py
(unchanged). It runs Astra's results/zk60_astra_20261026/app_small_receipt_20261129/
d86_8b_matched.py byte-for-byte UNCHANGED (`prepare`, `plan`, guarded `raw`,
guarded `prover`, guarded `guest`, `collect`) in an owner-only work directory
outside the repository, with an adapter.json pinning the v2 Metal prover and the
rebuilt v1 CPU guest (the adapter written by qualify_route1_8b.py, receipt bytes
pinned). It then reads the per-request timings, deletes every receipt directory
once the guest has accepted it and `collect` has succeeded (keeping all hashes),
and writes D86_8B_ROUTE1_RESULT.json without local paths.

Differences from the Stage 3 driver: 90 GiB free-disk floor (the brief), the
adapter comes from the gate's work directory, the analysis adds the Route 1
fields (`prove_turn_s`, `prove_wait_s`), the comparison is against Stage 3 (v1)
and P2's priced Route 1 band, and published records are scanned for local paths.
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

sys.dont_write_bytecode = True
REPO = Path(__file__).resolve().parents[2]
OUT_DIR = Path(__file__).resolve().parent
MATCHED_PY = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py"
AGY_DIR = REPO / "results/zk60_agy_b6b_speed_20261129/d86_8b"
FREE_DISK_FLOOR_GIB = 90.0
P2_PRICED_48REQ = (34.7, 36.0)
P2_PRICED_PURE = (35.4, 36.8)
LOCAL_PATH_MARKERS = tuple("/" + m for m in ("Users/", "private/" + "tmp", "private/" + "var", "var/folders", "home/", "tmp/"))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(4 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def q(vals: list) -> dict:
    if not vals:
        return {}
    s = sorted(vals)
    n = len(s)
    return {
        "count": n,
        "min_s": round(s[0], 6),
        "median_s": round(statistics.median(s), 6),
        "mean_s": round(statistics.mean(s), 6),
        "p95_s": round(s[min(n - 1, int(round(0.95 * (n - 1))))], 6),
        "max_s": round(s[-1], 6),
    }


def verdict_label(score: dict) -> str:
    if score["quantitative_pass"]:
        return "PASS (jointly inside all three frozen bands)"
    if score["direction_refuted"]:
        return "DIRECTION REFUTED (>= 70.9x)"
    return "NEITHER (outside frozen pass bands, < 70.9x)"


def served_events(log: Path) -> list:
    rows = []
    for raw in log.read_bytes().splitlines():
        if raw.startswith(b"{"):
            obj = json.loads(raw)
            if obj.get("event") == "served" and obj.get("status") == "proved":
                rows.append(obj)
    rows.sort(key=lambda r: r["request_index"])
    if len(rows) != 54:
        raise RuntimeError(f"expected 54 proved events, got {len(rows)}")
    return rows


def stage_analysis(prover_log: Path, prover_json: dict) -> dict:
    served = served_events(prover_log)
    timed = served[6:]
    steady_s = prover_json["windows"]["steady"]["seconds"]

    def mean(key, rows=timed):
        return statistics.mean(r["timing"][key] for r in rows)

    means = {
        k: round(mean(k), 6)
        for k in (
            "seal_s", "bounds_commit_s", "stage_in_s", "head_s", "forks_wall_s", "fork_core_mean_s",
            "join_s", "stage_out_s", "write_s", "prove_turn_s", "prove_wait_s",
        )
    }
    seal_turn = means["seal_s"] + means["bounds_commit_s"]
    lane_front = seal_turn + means["stage_in_s"] + means["head_s"] + means["prove_wait_s"] + means["prove_turn_s"]
    done_sorted = sorted(r["done"] for r in prover_json["rows"][6:])
    gaps = [b - a for a, b in zip(done_sorted, done_sorted[1:])]
    in_service = [r["timing"]["windows"]["write"][1] - r["timing"]["windows"]["seal"][0] for r in timed]
    in_service_warm = [r["timing"]["windows"]["write"][1] - r["timing"]["windows"]["seal"][0] for r in served[:6]]
    # prove_turn occupancy over the steady window: sum of held prove_turn / window
    pt_windows = sorted(tuple(r["timing"]["windows"]["prove_turn"]) for r in served)
    st0 = prover_json["windows"]["steady"]["start"]
    st1 = prover_json["windows"]["steady"]["end"]
    pt_busy = sum(max(0.0, min(b, st1) - max(a, st0)) for a, b in pt_windows)
    return {
        "timed_48_stage_wall_means_s": means,
        "derived_s_per_request": {
            "seal_turn_serial_s": round(seal_turn, 6),
            "prove_turn_serial_s": means["prove_turn_s"],
            "lane_front_loop_s": round(lane_front, 6),
            "lane_front_loop_over_2_lanes_s": round(lane_front / 2.0, 6),
            "detached_stage_out_plus_write_s": round(means["stage_out_s"] + means["write_s"], 6),
            "unoverlapped_sum_all_phases_s": round(
                seal_turn + means["stage_in_s"] + means["head_s"] + means["prove_turn_s"] + means["stage_out_s"] + means["write_s"], 6
            ),
            "effective_steady_s_per_request": round(steady_s / 48.0, 6),
            "prove_turn_held_fraction_of_steady_window": round(pt_busy / (st1 - st0), 6),
        },
        "completion_gap_47": q(gaps),
        "pure_cadence_positions_per_s": round(128.0 / statistics.mean(gaps), 6),
        "in_service_seal_start_to_write_end_warm_6": q(in_service_warm),
        "in_service_seal_start_to_write_end_timed_48": q(in_service),
        "lanes_used": sorted({r["lane"] for r in served}),
    }


def scan_for_local_paths() -> list:
    hits = []
    for f in sorted(OUT_DIR.iterdir()):
        if f.is_file() and f.suffix in (".json", ".md", ".patch", ".txt"):
            txt = f.read_text(errors="replace")
            hits += [f"{f.name}: {mk}" for mk in LOCAL_PATH_MARKERS if mk in txt]
    return hits


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work-dir", type=Path, required=True)
    ap.add_argument("--adapter-json", type=Path, required=True)
    ap.add_argument("--collect-only", action="store_true")
    args = ap.parse_args()

    free_gib = shutil.disk_usage(args.work_dir.parent).free / (2**30)
    if not args.collect_only and free_gib < FREE_DISK_FLOOR_GIB:
        raise RuntimeError(f"needs >= {FREE_DISK_FLOOR_GIB} GiB free disk before start; found {free_gib:.2f} GiB")

    matched_sha_before = sha256_file(MATCHED_PY)
    work = args.work_dir.resolve()
    if not args.collect_only:
        if work.exists():
            raise RuntimeError(f"work directory already exists: {work.name}")
        work.mkdir(parents=True, mode=0o700)
        os.chmod(work, 0o700)
        subprocess.run([sys.executable, "-IB", str(MATCHED_PY), "prepare", str(work)], check=True)
        shutil.copy2(args.adapter_json.resolve(), work / "adapter.json")
        (work / "adapter.json").chmod(0o600)
        adapter_sha = sha256_file(work / "adapter.json")
        jobs = json.loads(
            subprocess.check_output(
                [sys.executable, "-IB", str(MATCHED_PY), "plan", str(work), "--adapter-sha256", adapter_sha], text=True
            )
        )
        for role in ("raw", "prover", "guest"):
            print(f"[route1] guarded arm: {role} start", flush=True)
            subprocess.run(jobs[role], check=True)
            print(f"[route1] guarded arm: {role} done", flush=True)
        subprocess.run(
            [sys.executable, "-IB", str(MATCHED_PY), "collect", str(work), "--adapter-sha256", adapter_sha], check=True
        )
    else:
        adapter_sha = sha256_file(work / "adapter.json")

    matched_sha_after = sha256_file(MATCHED_PY)
    if matched_sha_before != matched_sha_after:
        raise RuntimeError("d86_8b_matched.py changed during execution")

    score = json.loads((work / "D86_MATCHED_8B_RESULT.json").read_bytes())
    raw_json = json.loads((work / "raw.json").read_bytes())
    prover_json = json.loads((work / "prover.json").read_bytes())
    guest_json = json.loads((work / "guest.json").read_bytes())
    adapter = json.loads((work / "adapter.json").read_bytes())
    stage3 = json.loads((AGY_DIR / "D86_8B_STAGE3_MATCHED_RESULT.json").read_bytes())

    # copy collect's own output (no local paths in it; scanned below)
    shutil.copy2(work / "D86_MATCHED_8B_RESULT.json", OUT_DIR / "D86_MATCHED_8B_ROUTE1_COLLECT.json")

    stages = stage_analysis(work / "prover-serve.log", prover_json)
    guest_verify_s = []
    for line in (work / "guest-serve.log").read_bytes().splitlines():
        if line.startswith(b"{"):
            ev = json.loads(line)
            if ev.get("event") == "served" and ev.get("status") == "checked":
                guest_verify_s.append(ev["verify_seconds"])

    ledger = []
    for i in range(54):
        pr, gr = prover_json["rows"][i], guest_json["rows"][i]
        ledger.append(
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

    deleted = 0
    for i in range(54):
        qdir = work / f"q{i:03d}"
        if qdir.exists():
            shutil.rmtree(qdir)
            deleted += 1
    free_after = shutil.disk_usage(work).free / (2**30)

    w = score["windows"]
    raw_cold = w["raw"]["amortized"]["positions_per_s"]
    prover_cold = w["prover"]["amortized"]["positions_per_s"]
    through_s = w["guest"]["amortized"]["end"] - w["prover"]["amortized"]["start"]
    through_rate = 6912.0 / through_s
    s3h = stage3["headline_verdict"]
    steady_proof = score["proved_positions_per_s"]

    result = {
        "schema": "zk60-d86-8b-route1-matched/1",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "scope": (
            "benchmark-only, verifier not reviewed; Route 1 (v2, prover-side scheduling only) in the unmerged "
            "W16R2 D55 8B overlay; full 54-request (6 warm + 48 timed) frozen T128 Llama 3 8B matched run via "
            "unchanged d86_8b_matched.py; receipts checked by the rebuilt v1 CPU guest"
        ),
        "harness": {
            "driver": "results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py",
            "driver_sha256": matched_sha_after,
            "driver_modified": False,
            "adapter_sha256": adapter_sha,
            "schedule": adapter["schedule"],
            "v2_patch": "d86_8b_w16r2_d55_serve_v2.patch",
            "v2_patch_sha256": sha256_file(OUT_DIR / "d86_8b_w16r2_d55_serve_v2.patch"),
            "prover_binary_sha256": prover_json["binary_sha256"],
            "guest_binary_sha256": guest_json["binary_sha256"],
            "native_source_sha256": adapter["native_source_sha256"],
            "trained_statement_identity": adapter["trained_statement_identity"],
            "token_profile_digest": adapter["token_profile_digest"],
            "max_receipt_bytes": adapter["max_receipt_bytes"],
        },
        "headline": {
            "verdict_label": verdict_label(score),
            "quantitative_pass": score["quantitative_pass"],
            "direction_refuted": score["direction_refuted"],
            "in_frozen_bands": score["in_frozen_bands"],
            "frozen_bands": {
                "file": "results/zk60_sol_20261105_w16r3/b6b/classifier/d84/D86_DENSE_WIDTH_SCALING_SCREEN.txt",
                "sha256": "3202ecbd0c49159e4eb611b1a7128dfe394d433e5f6f11830a02d49db747c522",
                "raw_positions_per_s": [1246.0, 1870.0],
                "proof_positions_per_s": [33.7, 43.1],
                "factor_x": [29.0, 56.0],
                "refutation_x": 70.9,
            },
            "steady_raw_positions_per_s": score["raw_positions_per_s"],
            "steady_proved_positions_per_s": steady_proof,
            "steady_factor_x": score["factor"],
            "cold_raw_positions_per_s": raw_cold,
            "cold_proved_positions_per_s": prover_cold,
            "cold_factor_x": score["cold_factor"],
            "through_all_checks_seconds": round(through_s, 6),
            "through_all_checks_proved_positions_per_s": round(through_rate, 6),
            "through_all_checks_factor_x": score["through_last_check_factor"],
            "pure_cadence_positions_per_s": stages["pure_cadence_positions_per_s"],
        },
        "comparison": {
            "stage3_v1_steady_proved_positions_per_s": s3h["steady_proved_positions_per_s"],
            "stage3_v1_steady_raw_positions_per_s": s3h["steady_raw_positions_per_s"],
            "stage3_v1_steady_factor_x": s3h["steady_factor_x"],
            "v2_over_v1_steady_proof_rate": round(steady_proof / s3h["steady_proved_positions_per_s"], 6),
            "p2_priced_route1_48req_positions_per_s": list(P2_PRICED_48REQ),
            "p2_priced_route1_pure_positions_per_s": list(P2_PRICED_PURE),
            "steady_vs_p2_48req_band": (
                "inside" if P2_PRICED_48REQ[0] <= steady_proof <= P2_PRICED_48REQ[1]
                else ("above" if steady_proof > P2_PRICED_48REQ[1] else "below")
            ),
            "pure_cadence_vs_p2_pure_band": (
                "inside" if P2_PRICED_PURE[0] <= stages["pure_cadence_positions_per_s"] <= P2_PRICED_PURE[1]
                else ("above" if stages["pure_cadence_positions_per_s"] > P2_PRICED_PURE[1] else "below")
            ),
        },
        "busy_and_memory": {
            "prover_steady_gpu_busy": w["prover"]["steady"]["device_gpu_busy_fraction"],
            "prover_steady_cpu_busy": w["prover"]["steady"]["host_cpu_busy_fraction"],
            "prover_amortized_gpu_busy": w["prover"]["amortized"]["device_gpu_busy_fraction"],
            "prover_amortized_cpu_busy": w["prover"]["amortized"]["host_cpu_busy_fraction"],
            "prover_peak_sampled_gpu_mib": w["prover"]["steady"]["peak_sampled_gpu_mib"],
            "raw_steady_gpu_busy": w["raw"]["steady"]["device_gpu_busy_fraction"],
            "guest_amortized_cpu_busy": w["guest"]["amortized"]["host_cpu_busy_fraction"],
            "guards": score["guard_resources"],
            "peak_rss_under_200gib": all(
                (g["peak_rss_gib"] or 0) < 200.0 for g in score["guard_resources"].values()
            ),
        },
        "windows": w,
        "stages_and_latency": {
            **stages,
            "prover_from_wave_arrival_warm_6": q([r["done"] - r["arrival"] for r in prover_json["rows"][:6]]),
            "prover_from_wave_arrival_timed_48": q([r["done"] - r["arrival"] for r in prover_json["rows"][6:]]),
            "guest_from_batch_arrival_54": q([r["done"] - r["arrival"] for r in guest_json["rows"]]),
            "guest_per_receipt_verify_54": q(guest_verify_s),
        },
        "decisions_and_receipts": {
            "verified_receipts": score["verified_receipts"],
            "unique_frame_sets": len({r["frame_set_sha256"] for r in ledger}),
            "unique_published_statements": len({r["statement_sha256"] for r in ledger}),
            "mismatched_decision_indices": score["mismatched_decision_indices"],
            "matched_decisions_of_54": 54 - len(score["mismatched_decision_indices"]),
            "receipt_directories_deleted_after_guest_acceptance": deleted,
            "free_disk_gib_after_cleanup": round(free_after, 2),
            "receipt_ledger": ledger,
        },
    }
    out = OUT_DIR / "D86_8B_ROUTE1_RESULT.json"
    out.write_text(json.dumps(result, indent=2) + "\n")
    hits = scan_for_local_paths()
    if hits:
        raise RuntimeError(f"local paths in published records: {hits}")
    print(json.dumps(result["headline"], indent=2))


if __name__ == "__main__":
    main()
