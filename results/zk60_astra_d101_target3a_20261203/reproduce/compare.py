"""Report both crossover pairs, their observed spread, and the registered 3a decision."""
from statistics import median


def paired(values):
    if len(values) != 4:
        raise ValueError("Expected parent, candidate, candidate, parent")
    parent = [values[0], values[3]]
    candidate = [values[1], values[2]]
    savings = [before - after for before, after in zip(parent, candidate)]
    spread = max(abs(parent[0] - parent[1]), abs(candidate[0] - candidate[1]))
    return dict(parent=parent, candidate=candidate, savings=savings,
                reductions=[s / b if b else None for s, b in zip(savings, parent)],
                mean_saving=sum(savings) / 2, max_within_setting_spread=spread,
                both_savings_exceed_spread=min(savings) > spread,
                both_regress_beyond_spread=max(savings) < -spread,
                paired_regressions_beyond_spread=[s < -spread for s in savings],
                candidate_range_below_parent=max(candidate) < min(parent))


def compare_serial(rows):
    if [r["setting"] for r in rows] != ["parent", "candidate", "candidate", "parent"]:
        raise ValueError("Unexpected crossover order")
    profile = rows[0]["profile"]
    assert len({x["profile"] for x in rows}) == 1
    result = {"profile": profile, "sides": {}}
    for side in ("prove", "check"):
        out = {}
        for metric in ("request_wall_s", "request_cpu_core_s", "source_commit_wall_s", "source_commit_cpu_core_s"):
            if not all(metric in row["sides"][side]["medians"] for row in rows):
                continue
            entry = paired([row["sides"][side]["medians"][metric] for row in rows])
            entry["within_window_ranges"] = [
                max(values) - min(values) for values in ([r[metric] for r in row["sides"][side]["repetitions"]] for row in rows)]
            out[metric] = entry
        out["reference_request_wall_s"] = paired([row["sides"][side]["reference_wall_median_s"] for row in rows])
        result["sides"][side] = out
    host = {}
    first = rows[0]["sides"]["prove"]["repetitions"][0]["host_outputs"]
    for k in first:
        host[k] = paired([median(r["host_outputs"][k] for r in row["sides"]["prove"]["repetitions"]) for row in rows])
    result["native_output_and_vm_counters"] = host
    if profile != "W16R2":
        phase = result["sides"]["prove"]["source_commit_wall_s"]
        result["both_orders_save_at_least_150ms"] = min(phase["savings"]) >= .15
        result["both_orders_save_more_than_observed_order_spread"] = phase["both_savings_exceed_spread"]
    return result


def compare_stream(rows):
    if [r["setting"] for r in rows] != ["parent", "candidate", "candidate", "parent"]:
        raise ValueError("Unexpected crossover order")
    answer = {}
    for window in ("queue_to_last_proof", "first_to_last_proof", "queue_through_last_check"):
        times = [row["windows"][window]["seconds"] for row in rows]
        rates = [row["windows"][window]["positions_per_second"] for row in rows]
        answer[window] = dict(wall=paired(times), positions_per_second=rates,
                              paired_throughput_gains=[rates[1]/rates[0]-1, rates[2]/rates[3]-1])
    answer["peak_rss_gib"] = [row["peak_rss_gib"] for row in rows]
    answer["peak_gpu_gib"] = [row["peak_gpu_gib"] for row in rows]
    for k in ("session_hold_ns", "session_wait_ns", "pre_faults", "hold_faults", "wait_faults"):
        answer[k] = paired([row["host_outputs"]["steady"][k]/6 for row in rows])
    return answer
