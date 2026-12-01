#!/usr/bin/env python3
"""Read back one terminal Batch 3 stream arm. Never launches native work."""

import argparse
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import readback_d65_arm as stream
import readback_d86_bf16 as d86

ROOT = HERE.parents[4]
ASTRA = ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129"
BUILD = HERE / "D84_3_STREAM_BUILD_RETAINED_READBACK.json"
BUILD_SHA = "31c57f577634fb2f4e11f701ea39350994c2a30003bc924e4a7296f0734909da"
PRIOR_SHA = "e38f6cff8103fabee65c3fcae73e19ccf53a33200702cd4231b5bf9ab468df22"
BF16_SHA = "8ebffa1c007b94992f509b2e7157214165591a22c30967b544b48370738a5a8a"
SHA = re.compile(r"[0-9a-f]{64}")
CLOCKS = ("arrival_s", "witness_start_s", "witness_ready_s", "prover_submit_s", "proved_s", "checked_s")
GUARD_FAILURES = ("guard_killed", "guard_error", "refused", "hard_killed", "gpu_drain_failed", "gpu_telemetry_lost")


def verify(group, arm, slots):
    prior_file = ASTRA / "D65_MATCHED_STREAM.json"
    raw_file = ASTRA / "D86_BF16_RESULT.json"
    assert d86.digest(prior_file) == PRIOR_SHA and d86.digest(raw_file) == BF16_SHA
    prior = d86.read(prior_file)["arms"][arm]
    raw = d86.read(raw_file)
    assert raw["posts_sha256"] == d86.POST_HASH and raw["all_54_verdicts_match"] is True
    source = d86.read(group / "source.json")
    config_path = group / "config.json"
    settings = d86.read(config_path)
    c = settings[arm]
    if slots is None:
        assert (source["commit"], source["original_inventory"], source["patched_inventory"]) == (
            d86.COMMIT, d86.SOURCE_INVENTORY, d86.STREAM_INVENTORY)
        assert "first_fold_slots" not in c
    else:
        assert group.name == f"stream-slots-{slots}" and d86.digest(BUILD) == BUILD_SHA
        b = d86.read(BUILD)
        assert (source["commit"], source["original_inventory"], source["patched_inventory"]) == (
            b["candidate_commit"], b["clean_source_sha256"], b["benchmark_source_sha256"])
        base_path = group.parent / "stream/config.json"
        assert d86.digest(base_path) == b["base_config_sha256"]
        assert settings == {k: row | {"first_fold_slots": slots} for k, row in d86.read(base_path).items()}
        for role in ("prover", "guest"):
            assert c[role]["sha256"] == b["builds"][role]["executable_sha256"]
    assert source["overlay_sha256"] == c["overlay_sha256"] == d86.STREAM_OVERLAY
    assert c["commit"] == source["commit"] and c["profile"] == d86.PROFILES[arm]
    assert c["prover"]["sha256"] != c["guest"]["sha256"]
    work = group / arm
    gp = group / f"stream-{arm}.guard.json"
    mp = work / "measurement.json"
    trace_path = work / "activity.json"
    g, m = d86.read(gp), d86.read(mp)
    assert g["exit"] == g["child_rc"] == 0 and not any(g.get(k) for k in GUARD_FAILURES)
    assert g["class"] == "gpu" and g["label"] == f"astra-b6b-stream-{arm}"
    assert any(a.endswith("/d65_stream.py") for a in g["cmd"]) and g["cmd"][-2:] == [arm, str(config_path)]
    assert all(d86.positive(g[k]) for k in ("child_wall_seconds", "peak_rss_gib", "peak_vram_mib"))
    assert m.get("first_fold_slots") == slots and (slots is None or type(m["first_fold_slots"]) is int)
    assert m["source_commit"] == c["commit"] and m["source_overlay_sha256"] == c["overlay_sha256"]
    assert (m["arm"], m["profile"], m["input_sha256"]) == (arm, c["profile"], d86.POST_HASH)
    dims = ("warm_requests", "timed_requests", "verified_receipts", "prover_lanes", "prover_threads_per_lane",
            "witness_workers", "checker_lanes", "checker_threads_per_lane")
    assert tuple(m[k] for k in dims) == tuple(prior[k] for k in dims) == (6, 48, 54, 6, 8, 2, 3, 4)
    assert len(m["requests"]) == len(prior["requests"]) == 54
    assert m["activity_trace_sha256"] == d86.digest(trace_path)
    rows = m["requests"]
    for i, (r, original) in enumerate(zip(rows, prior["requests"], strict=True)):
        assert (r["index"], r["post_index"], r["content_tokens"], r["phase"]) == (
            i, i % 8, d86.POST_LENGTHS[i % 8], "warm" if i < 6 else "steady")
        assert all(r[k] == original[k] for k in ("post_index", "content_tokens", "verdict"))
        clock = [r[k] for k in CLOCKS]
        assert all(d86.positive(v) for v in clock) and clock == sorted(clock)
        assert type(r["proof_bytes"]) is int and 0 < r["proof_bytes"] <= c["max_frame_bytes"]
        assert len(r["events_sha256"]) == 2 and all(SHA.fullmatch(h) for h in r["events_sha256"])
        assert all(SHA.fullmatch(r[k]) for k in ("statement_sha256", "frame_inventory_sha256"))
    assert len({r["statement_sha256"] for r in rows}) == len(rows)
    logs = {role: stream.read_responses(work / name, role, m, c)
            for role, name in (("prover", "serve.log"), ("guest", "check-serve.log"))}
    last_proof = max(r["proved_s"] for r in rows)
    last_check = max(r["checked_s"] for r in rows)
    second_wave = rows[6]["arrival_s"]
    assert min(r["checked_s"] for r in rows) >= last_proof and last_check <= g["child_wall_seconds"]
    assert max(r["proved_s"] for r in rows[:6]) <= second_wave
    assert all(row["arrival_s"] == second_wave for row in rows[6:])
    trace = d86.read(trace_path)
    rates = {}
    for key, start, end, count in (("amortized", 0, last_proof, 54), ("steady", second_wave, last_proof, 48),
                                   ("through_all_checks", 0, last_check, 54)):
        window = m["windows"][key]
        content = sum(row["content_tokens"] for row in rows[-count:])
        speed = d86.rate(window, count, content, end-start, "proved_positions", f"{arm}/{key}")
        stream.activity(trace, window, start, end)
        raw_window = raw["measurements"]["windows"]["amortized" if count == 54 else "steady"]
        assert (raw_window["padded_positions"], raw_window["content_positions"]) == (count * 128, content)
        rates[key] = dict(seconds=end-start, padded_positions_per_s=speed,
                          raw_bf16_over_proved=raw_window["padded_positions_per_second"]/speed,
                          host_cpu_busy_fraction=window["host_cpu_busy_fraction"],
                          device_gpu_busy_fraction=window["device_gpu_busy_fraction"])
    return dict(scope="Historical rehearsal" if slots is None else "One completed Batch 3 benchmark arm only",
                arm=arm, explicit_slots=slots, source_commit=c["commit"], guarded_terminal_id=g["run_id"],
                peak_rss_gib=g["peak_rss_gib"], peak_vram_mib=g["peak_vram_mib"], verified_receipts=len(rows),
                windows=rates, retained_prover_and_verifier_log_sha256=logs,
                guard_sha256=d86.digest(gp), measurement_sha256=d86.digest(mp),
                config_sha256=d86.digest(config_path), source_sha256=d86.digest(group / "source.json"),
                baseline_bf16_sha256=BF16_SHA)


if __name__ == "__main__":
    import json
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("group", type=Path)
    p.add_argument("arm", choices=tuple(d86.PROFILES))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--slots", type=int, choices=(1, 6))
    mode.add_argument("--historical", action="store_true")
    x = p.parse_args()
    print(json.dumps(verify(x.group.resolve(strict=True), x.arm, x.slots), indent=2, allow_nan=False))
