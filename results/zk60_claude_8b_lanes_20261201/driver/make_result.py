#!/usr/bin/env python3
"""Combine the per-lane-count results into D86_8B_LANES_RESULT.json/.md (reads READING.txt for the prose)."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = HERE.parent
REPO = HERE.parents[2]
AGY = REPO / "results/zk60_agy_b6b_speed_20261129/d86_8b/D86_8B_STAGE3_V2_MATCHED_RESULT.json"
LABEL = "outside the frozen protocol"

def row(d, lanes, source):
    hv, w, g = d["headline_verdict"], d["windows"], d["guards_and_peak_memory"]
    p, ov, lat, dec = w["prover"], d["v2_stage_overlap_breakdown"], d["latencies"], d["decisions_and_receipts"]
    thru_s = w["guest"]["amortized"]["end"] - p["amortized"]["start"]
    st = ov["timed_48_stage_wall_means_s"]
    return {
        "lanes": lanes, "label": f"{LABEL}: {lanes} lanes" if lanes > 2 else "frozen two-lane reference (Antigravity v2 overlay)",
        "source": source,
        "raw_steady_positions_per_s": hv["steady_raw_positions_per_s"],
        "proof_steady_positions_per_s": hv["steady_proved_positions_per_s"],
        "factor_steady_x": hv["steady_factor_x"],
        "proof_cold_positions_per_s": hv["cold_proved_positions_per_s"],
        "factor_cold_x": hv["cold_factor_x"],
        "proof_through_all_checks_positions_per_s": 6912 / thru_s,
        "factor_through_all_checks_x": hv["through_last_cpu_check_factor_x"],
        "prover_gpu_busy_steady": p["steady"]["device_gpu_busy_fraction"],
        "prover_cpu_busy_steady": p["steady"]["host_cpu_busy_fraction"],
        "prover_gpu_busy_cold": p["amortized"]["device_gpu_busy_fraction"],
        "prover_cpu_busy_cold": p["amortized"]["host_cpu_busy_fraction"],
        "peak_prover_rss_gib": g["prover"]["peak_rss_gib"],
        "peak_prover_gpu_mib_guard": g["prover"]["peak_gpu_mib"],
        "peak_prover_gpu_mib_sampled": p["amortized"]["peak_sampled_gpu_mib"],
        "median_request_latency_in_service_s": lat["prover_timed_48_in_service_s"]["median_s"],
        "median_request_latency_from_wave_arrival_s": lat["prover_timed_48_from_wave_arrival"]["median_s"],
        "completion_gap_mean_s": ov["completion_gap_summary"]["mean_s"],
        "pure_cadence_positions_per_s": ov["v2_overlap_analysis"]["pure_cadence_positions_per_s"],
        "forks_only_positions_per_s": ov["v2_overlap_analysis"]["forks_only_positions_per_s"],
        "excess_over_forks_alone_s_per_req": ov["v2_overlap_analysis"]["excess_over_forks_alone_s_per_req"],
        "stage_means_s": {k: st[k] for k in ("seal_32_blocks_s", "bounds_commit_32_s", "stage_in_s", "block_forks_32_s", "d55_join_32_boundaries_s", "stage_out_s", "disk_write_36_segments_s")},
        "receipts_accepted_of_54": dec["verified_receipts"],
        "next_tokens_equal_to_bf16_of_54": dec["matched_decisions_of_54"],
        "unique_frame_sets": dec["unique_frame_sets"],
        "guard_run_ids": {k: g[k]["run_id"] for k in ("raw", "prover", "guest")},
        "prover_binary_sha256": d["harness"]["prover_binary_sha256"],
        "guest_binary_sha256": d["harness"]["guest_binary_sha256"],
        "receipt_ledger": dec["receipt_ledger"],
    }

rows = [row(json.loads(AGY.read_bytes()), 2, "two-lane reference result, published by Antigravity")]
for n in (3, 4):
    f = RES / f"D86_8B_{n}LANES_MATCHED_RESULT.json"
    if f.exists():
        rows.append(row(json.loads(f.read_bytes()), n, f.name))
reading = (HERE / "READING.txt").read_text().strip() if (HERE / "READING.txt").exists() else ""
out = {"schema": "zk60-claude-8b-lanes-result/1", "scope": f"{LABEL}; benchmark-only, verifier not reviewed; Antigravity's v2 overlay (Route 1 + Route 2B) rebuilt from the published patch, same trained 8B T128 stream (6 warm + 48 timed), only the prover lane count changed",
       "reading": reading, "runs": [{k: v for k, v in r.items() if k != "receipt_ledger"} for r in rows],
       "receipt_hashes": {str(r["lanes"]): r["receipt_ledger"] for r in rows if r["lanes"] > 2}}
(RES / "D86_8B_LANES_RESULT.json").write_text(json.dumps(out, indent=2) + "\n")

def pct(x): return f"{100 * x:.1f}%"
cols = [("Lanes", lambda r: str(r["lanes"])),
        ("Steady proof pos/s", lambda r: f"{r['proof_steady_positions_per_s']:.2f}"),
        ("Raw pos/s", lambda r: f"{r['raw_steady_positions_per_s']:.2f}"),
        ("Steady factor", lambda r: f"{r['factor_steady_x']:.2f}x"),
        ("Cold pos/s (factor)", lambda r: f"{r['proof_cold_positions_per_s']:.2f} ({r['factor_cold_x']:.2f}x)"),
        ("Through all checks pos/s (factor)", lambda r: f"{r['proof_through_all_checks_positions_per_s']:.2f} ({r['factor_through_all_checks_x']:.2f}x)"),
        ("GPU busy / CPU busy (steady)", lambda r: f"{pct(r['prover_gpu_busy_steady'])} / {pct(r['prover_cpu_busy_steady'])}"),
        ("Peak RSS GiB / GPU MiB", lambda r: f"{r['peak_prover_rss_gib']:.2f} / {r['peak_prover_gpu_mib_guard']}"),
        ("Median latency, in service / from wave (s)", lambda r: f"{r['median_request_latency_in_service_s']:.2f} / {r['median_request_latency_from_wave_arrival_s']:.1f}"),
        ("Receipts accepted / next token = BF16", lambda r: f"{r['receipts_accepted_of_54']}/54, {r['next_tokens_equal_to_bf16_of_54']}/54")]
md = [f"# D86 8B prover lanes, {LABEL}: 2, 3 and 4 lanes", "",
      f"Label on every number below: **{LABEL}: N lanes**. Benchmark-only, verifier not reviewed. Antigravity's v2 overlay (Route 1 + Route 2B), rebuilt from its published patch; the trained Llama 3 8B T128 stream (6 warm + 48 timed requests, 54 receipts, each checked by the CPU guest and compared with BF16's next token). Only the lane count changed (`--lanes` and the schedule pin); see the `.diff` files in this folder. The two-lane row is Antigravity's published run, not a new run.", "",
      "| " + " | ".join(c for c, _ in cols) + " |", "|" + "---|" * len(cols)]
for r in rows:
    md.append("| " + " | ".join(f(r) for _, f in cols) + " |")
md += ["", "Per-request stage means over the 48 timed requests (seconds):", "",
       "| Lanes | seal | bounds | stage IN | 32 forks | join | stage OUT | disk write | mean completion gap | pure cadence pos/s | forks-only pos/s |", "|---|---|---|---|---|---|---|---|---|---|---|"]
for r in rows:
    s = r["stage_means_s"]
    md.append(f"| {r['lanes']} | {s['seal_32_blocks_s']:.3f} | {s['bounds_commit_32_s']:.3f} | {s['stage_in_s']:.3f} | {s['block_forks_32_s']:.3f} | {s['d55_join_32_boundaries_s']:.3f} | {s['stage_out_s']:.3f} | {s['disk_write_36_segments_s']:.3f} | {r['completion_gap_mean_s']:.3f} | {r['pure_cadence_positions_per_s']:.2f} | {r['forks_only_positions_per_s']:.2f} |")
md += ["", "Guard run ids (raw / prover / guest): " + "; ".join(f"{r['lanes']} lanes: " + " / ".join(r["guard_run_ids"][k] for k in ("raw", "prover", "guest")) for r in rows) + ".", "",
       "## Reading", "", reading, ""]
(RES / "D86_8B_LANES_RESULT.md").write_text("\n".join(md))
print("\n".join(md))
