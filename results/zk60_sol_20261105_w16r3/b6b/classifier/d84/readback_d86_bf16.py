"""Recompute BF16 versus checked-proof throughput from completed evidence only."""

import argparse
from datetime import datetime
from hashlib import sha256
import json
import math
from pathlib import Path
import re


POST_HASH = "5bd96d7d3316144d59cd803a94dedaf2bc5f8405e542edcd1063529faa96647e"
WEIGHTS = "87753e30c8c321da478b83bbabebcd813cc9b3d0cee5c5b3d64349a8ee4172f7"
COMMIT = "806a0d64124d854cf018e0e58009fd701baf4ec3"
QUALIFIED_MERGE = "d46a0e5f72e0b516dbaf55fa1d9e8e70d51ed0f8"
NATIVE_GIT_TREE = "81983e1a0551810e6316e054e6885e7d6dbc1fba"
SOURCE_INVENTORY = "9d58a9dd385384a485d4598ebd0b73865e91c88fdb71e2872344150feb93d12b"
STREAM_INVENTORY = "854053c2a4cb288a31e829032d8a8e30d1e2b6b4ff1612990f4a58e2e467d361"
STREAM_OVERLAY = "6baa852cc7269f0938d722c7d9420ee8af51e414740d28b228541fb57413f3b7"
POST_LENGTHS = (14, 18, 18, 20, 18, 17, 15, 17)
PROFILE_ROOT = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-"
PROFILES = {"installed": PROFILE_ROOT + "w16r2-dev-only/2", "small": PROFILE_ROOT + "w16b6b-dev-only/2"}
COUNT = {"amortized": 54, "steady": 48, "through_all_checks": 54}
GUARD_FIELDS = ("run_id", "ts_end", "child_wall_seconds", "peak_rss_gib", "peak_vram_mib")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def stamp(value):
    parsed = datetime.fromisoformat(value)
    need(parsed.utcoffset() is not None, "guard timestamps must carry an offset")
    return parsed


def positive(value):
    return type(value) in (int, float) and math.isfinite(value) and value > 0


def close(got, expected, scope):
    need(type(got) in (int, float) and math.isfinite(got) and
         math.isclose(got, expected, rel_tol=2e-9, abs_tol=2e-7), scope)


def guard(path, claimed):
    raw = read(path)
    need(raw["exit"] == 0 and raw["guard_killed"] is None and
         all(claimed[k] == raw[k] for k in GUARD_FIELDS), f"terminal {path.name}")
    return raw


def rate(window, count, content, seconds, count_key, scope):
    need(positive(seconds) and window[count_key] == count * 128 and
         window["content_positions"] == content, f"matched workload for {scope}")
    close(window["seconds"], seconds, f"recounted elapsed interval for {scope}")
    n = "padded" if count_key == "padded_positions" else "proved"
    close(window[f"{n}_positions_per_second"], count * 128 / seconds, f"rate for {scope}")
    close(window["content_positions_per_second"], content / seconds, f"content rate for {scope}")
    for key in ("host_cpu_busy_fraction", "device_gpu_busy_fraction"):
        need(0 <= window[key] <= 1, f"bounded activity sample for {scope}")
    return count * 128 / seconds


def proof_arm(root, arm, combined):
    measured = read(root / arm / "measurement.json")
    g = guard(root / f"stream-{arm}.guard.json", combined["guard"])
    need(all(k in combined and combined[k] == v for k, v in measured.items()),
         f"collector preserves raw proof evidence for {arm}")
    need(measured["profile"] == PROFILES[arm] and measured["source_commit"] == COMMIT and
         measured["source_overlay_sha256"] == STREAM_OVERLAY and measured["input_sha256"] == POST_HASH and
         (measured["warm_requests"], measured["timed_requests"], measured["verified_receipts"]) == (6, 48, 54),
         f"registered proof source, profile and receipt count for {arm}")
    need(measured["activity_trace_sha256"] == digest(root / arm / "activity.json"),
         f"bind raw activity trace for {arm}")
    requests = measured["requests"]
    need(len(requests) == 54, f"one request record per receipt for {arm}")
    rows = []
    statement_hashes = set()
    for q, r in enumerate(requests):
        need((r["index"], r["post_index"], r["content_tokens"], r["phase"]) ==
             (q, q % 8, POST_LENGTHS[q % 8], "warm" if q < 6 else "steady"), f"arrival {arm}/{q}")
        times = [r[k] for k in ("arrival_s", "witness_start_s", "witness_ready_s", "prover_submit_s", "proved_s", "checked_s")]
        need(all(positive(v) for v in times) and times == sorted(times), f"ordered clocks for {arm}/{q}")
        need(type(r["proof_bytes"]) is int and r["proof_bytes"] > 0 and
             all(re.fullmatch(r"[0-9a-f]{64}", r[k]) for k in ("statement_sha256", "frame_inventory_sha256")) and
             len(r["events_sha256"]) == 2 and all(re.fullmatch(r"[0-9a-f]{64}", h) for h in r["events_sha256"]),
             f"bound proof and check evidence for {arm}/{q}")
        statement_hashes.add(r["statement_sha256"])
        rows.append((r["post_index"], r["content_tokens"], r["verdict"]))
    need(len(statement_hashes) == 54, f"unique checked receipts for {arm}")
    first_check = min(r["checked_s"] for r in requests)
    last_proof = max(r["proved_s"] for r in requests)
    steady_arrival = requests[6]["arrival_s"]
    need(first_check >= last_proof and max(r["proved_s"] for r in requests[:6]) <= steady_arrival and
         all(r["arrival_s"] == steady_arrival for r in requests[6:]), f"drained proof windows for {arm}")
    times = {"amortized": last_proof, "steady": last_proof - steady_arrival,
             "through_all_checks": max(r["checked_s"] for r in requests)}
    rates = {n: rate(measured["windows"][n], COUNT[n], sum(row[1] for row in rows[-COUNT[n]:]),
                     t, "proved_positions", f"{arm}/{n}") for n, t in times.items()}
    return rates, rows, g, measured


def bf16(root, result):
    g = guard(root / "inference-bf16.guard.json", result["guard"])
    ref_guard = read(root / "inference-reference.guard.json")
    need(ref_guard["exit"] == 0 and ref_guard["guard_killed"] is None and
         stamp(ref_guard["ts_end"]) >= stamp(g["ts_end"]), "completed separate original-model reference")
    clock, raw = read(root / "clock.json"), read(root / "mlx-output.json")
    ref, work = read(root / "reference.json"), read(root / "workload.json")
    trace_file = root / "activity.json"
    need(result["measurements"] == clock and result["reference_verdicts"] == ref and
         result["all_54_verdicts_match"] is True and result["weights_sha256"] == WEIGHTS and
         result["posts_sha256"] == work["posts_sha256"] == POST_HASH and
         clock["workload_sha256"] == digest(root / "workload.json") and
         clock["activity_sha256"] == digest(trace_file) and clock["batch_size"] == 6,
         "matched and pinned BF16 artifacts")
    need(all(clock[k]["exclusive_guard"] == g["run_id"] and clock[k]["native_prover_processes"] == 0
             for k in ("slot_before", "slot_after")), "exclusive BF16 baseline guard")
    need([p["content"] for p in work["prompts"]] == list(POST_LENGTHS) and
         all(len(p["tokens"]) == 128 and p["tokens"][p["verdict_row"]] == 4 and
             all(t == 11 for t in p["tokens"][p["verdict_row"] + 1:]) for p in work["prompts"]),
         "same full padded prompts and verdict positions")
    need(len(ref) == 8 and len(raw["answers"]) == 54, "eight reference and 54 measured verdicts")
    for q, r in enumerate(ref):
        need(r["post_index"] == q and all(math.isfinite(r[k]) for k in ("yes_logit", "no_logit")) and
             r["flagged"] is (r["yes_logit"] > r["no_logit"]), "reference verdict math")
    for q, r in enumerate(raw["answers"]):
        need((r["index"], r["post_index"]) == (q, q % 8) and
             all(math.isfinite(r[k]) for k in ("yes_logit", "no_logit")) and
             r["flagged"] is (r["yes_logit"] > r["no_logit"]) is ref[q % 8]["flagged"], "measured BF16 verdict math")
    batches = raw["batches"]
    origin = read(trace_file)["clock_origin_s"]
    need([b["first"] for b in batches] == list(range(0, 54, 6)) and origin < raw["ready"] <= batches[0]["start"] and
         all(a["end"] <= b["start"] for a, b in zip(batches, batches[1:])) and
         all(b["start"] < b["end"] for b in batches), "nine synchronized prefill batches")
    times = {"amortized": batches[-1]["end"] - origin, "steady": batches[-1]["end"] - batches[1]["start"]}
    rates = {n: rate(clock["windows"][n], COUNT[n], sum(POST_LENGTHS[q % 8] for q in range(54 - COUNT[n], 54)),
                     t, "padded_positions", f"BF16/{n}") for n, t in times.items()}
    return rates, stamp(clock["start_utc"])


def check(stream_root, inference_root):
    stream_file = stream_root / "D65_MATCHED_STREAM.json"
    baseline_file = inference_root / "D86_BF16_RESULT.json"
    stream, baseline = read(stream_file), read(baseline_file)
    source = stream["source"]
    need(source.get("qualified_merge") == QUALIFIED_MERGE and source.get("native_git_tree") == NATIVE_GIT_TREE and
         source.get("original_inventory") == SOURCE_INVENTORY and source.get("patched_inventory") == STREAM_INVENTORY,
         "published stream binds the exact merged Batch 2 native source and resident overlay result")
    need(source["commit"] == COMMIT and source["overlay_sha256"] == STREAM_OVERLAY and
         set(stream["arms"]) == set(PROFILES), "installed and small proof arms required from the exact stream source")
    raw, baseline_start = bf16(inference_root, baseline)
    result, control_rows, binaries, guards = {}, [], [], []
    for arm, v in stream["arms"].items():
        rates, rows, g, meas = proof_arm(stream_root, arm, v)
        need(stamp(g["ts_end"]) <= baseline_start, f"BF16 follows the closed {arm} proof guard")
        control_rows.append(rows)
        binaries.append((meas["prover_sha256"], meas["guest_sha256"]))
        guards.append(g["run_id"])
        result[arm] = {n: {"raw_positions_per_s": raw[n], "proved_positions_per_s": rates[n],
                           "raw_over_proved": raw[n] / rates[n]} for n in ("amortized", "steady")}
        result[arm]["raw_over_through_all_separate_checks"] = raw["amortized"] / rates["through_all_checks"]
    need(control_rows[0] == control_rows[1] and binaries[0] == binaries[1] and binaries[0][0] != binaries[0][1] and
         all(re.fullmatch(r"[0-9a-f]{64}", h) for h in binaries[0]) and
         len(set(guards + [baseline["guard"]["run_id"]])) == 3, "identical proof requests, independent guest and separate guards")
    failures = stream.get("excluded_attempts", [])
    for attempt in failures:
        need(attempt["arm"] == "installed" and attempt["guard_id"] not in guards and
             attempt["refused_warmups"] == 6 and attempt["completed_proofs"] == 0,
             "the displaced warm wave is a separate zero-proof refused attempt")
    factor_file = inference_root / "D86_3B_OVERHEAD.json"
    if factor_file.is_file():
        report = read(factor_file)
        need(report["stream_sha256"] == digest(stream_file) and report["baseline_sha256"] == digest(baseline_file) and
             report["thresholds"] == {"target": 1, "concern": 5, "too_slow": 10}, "pinned official factor inputs")
        for arm, v in result.items():
            ref = report["proof_profiles"][arm]
            for n in ("amortized", "steady"):
                close(ref["windows"][n]["raw_over_proved"], v[n]["raw_over_proved"], f"official factor {arm}/{n}")
            close(ref["raw_over_through_all_separate_checks"], v["raw_over_through_all_separate_checks"],
                  f"official through-all-checks factor for {arm}")
    return {"source_commit": COMMIT, "qualified_merge": QUALIFIED_MERGE, "native_git_tree": NATIVE_GIT_TREE,
            "stream_sha256": digest(stream_file), "baseline_sha256": digest(baseline_file),
            "position_counts": {"amortized": 6912, "steady": 6144}, "factors": result,
            "excluded_refused_warm_attempts": len(failures),
            "verified_receipts_per_profile": 54, "published_factor_recounted": factor_file.is_file(),
            "scope": "Saved completed 3B BF16 and candidate proof evidence. Proof timings exclude the separate checks."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream_root", type=Path)
    parser.add_argument("inference_root", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stream_root, args.inference_root), indent=2, allow_nan=False))
