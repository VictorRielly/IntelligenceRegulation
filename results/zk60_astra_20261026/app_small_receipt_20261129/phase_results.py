"""Read the public timing counters from verified classifier benchmark runs."""

import argparse
from collections import defaultdict
import json
from pathlib import Path

COUNTERS = ("metal_commits", "metal_fused_rs", "metal_sparse_folds", "metal_batches",
            "metal_batched_rounds", "metal_round_ns")


def group(kind, name):
    if kind == "slot":
        return "slot_arguments"
    labels = (("A: commit (", "source_A_commit"), ("H: commit (", "source_H_commit"),
              ("M: mask commit (", "mask_commit"), ("open M (", "mask_open"),
              ("open A (", "legacy_A_open"), ("open H (", "legacy_H_open"),
              ("run: boundary B_k commitment", "boundary_commit"),
              ("run: boundary B_(k-1) opening", "boundary_open"),
              ("frame:", "block_framing"), ("sink:", "block_framing"),
              ("frame+sink:", "block_framing"))
    return next((phase for start, phase in labels if name.startswith(start)), "other_block")


def totals(items):
    return {"seconds": sum(t[0] for t in items), "intervals": len(items),
            **{name: sum(t[i+1] for t in items) for i,name in enumerate(COUNTERS)}}


def result(work, profile):
    def read(s):
        return json.loads((work / s).read_bytes())
    folder = work / (profile + "-request")
    phases, stages, names, edges = defaultdict(list), {}, defaultdict(list), {}
    for line in (folder / "prove.native.log").read_text().splitlines():
        if not line.startswith("ASTRA-PHASE|"):
            continue
        _, kind, name, seconds, *counters = line.split("|")
        assert len(counters) == len(COUNTERS)
        entry = (float(seconds), *map(int, counters))
        if kind == "stage":
            assert name not in stages
            stages[name] = entry
        elif kind == "edge":
            assert name not in edges
            edges[name] = entry
        else:
            assert kind in {"slot","block"}
            phases[group(kind, name)].append(entry)
            names[(kind, name)].append(entry)
    guards = {step:read(f"{profile}-{step}.guard.json") for step in ("build","prove","verify")}
    assert all(g["exit"] == 0 and g["guard_killed"] is None for g in guards.values())
    assert set(stages) == {str(i) for i in range(28)}
    for phase in ("source_A_commit","source_H_commit","legacy_A_open","legacy_H_open","boundary_open","boundary_commit"):
        assert len(phases[phase]) == 26, (phase, len(phases[phase]))
    prove, verify = read(f"{profile}-prove.log"), read(f"{profile}-verify.log")
    assert prove["receipt_bytes"] == sum((folder/"public/receipt"/f"segment-{i:03}.bin").stat().st_size for i in range(28))
    assert prove["whole_run_floor_bits"] == verify["whole_run_floor_bits"] == 97
    assert prove["verdict"] == verify["verdict"] == "not-flagged"
    measured = {phase:totals(entries) for phase,entries in phases.items()}
    # Block phase marks measure exclusive time. The enclosing block clock also
    # includes recorder overhead and work following the last mark.
    inner = sum(v["seconds"] for v in measured.values())
    blocks = sum(stages[str(i)][0] for i in range(1,27))
    assert blocks >= inner - 0.0001
    measured["block_time_outside_marks"] = {"seconds": blocks-inner}
    measured["input_endpoint"] = totals([stages["0"]])
    measured["output_endpoint"] = totals([stages["27"]])
    assert set(edges) == {"boundary_commit","boundary_open"}
    for endpoint, edge in (("input_endpoint","boundary_commit"), ("output_endpoint","boundary_open")):
        edge_data = totals([edges[edge]])
        phases[edge].append(edges[edge])
        measured[edge] = totals(phases[edge])
        for key in ("seconds", *COUNTERS):
            measured[endpoint][key] -= edge_data[key]
            assert measured[endpoint][key] >= 0
    outside = prove["prove_seconds"] - sum(s[0] for s in stages.values())
    assert outside >= -0.001
    measured["run_outside_stages"] = {"seconds":outside}
    return {"profile":profile,"proof_bytes":prove["receipt_bytes"],"reported_floor":verify["whole_run_floor_bits"],
            "prove_seconds":prove["prove_seconds"],"native_total_seconds":prove["total_seconds"],
            "verify_seconds":verify["verify_seconds"],"settings":prove["settings"],
            "prover_binary_sha256":prove["binary_sha256"],"verifier_binary_sha256":verify["binary_sha256"],
            "guard_records":{k:{f:v[f] for f in ("run_id","ts_end","child_wall_seconds","peak_rss_gib","peak_vram_mib")}
                             for k,v in guards.items()},
            "phases":measured,"stage_counters":totals(stages.values()),
            "native_phase_details":{f"{kind}/{name}":totals(entries) for (kind,name),entries in sorted(names.items())}}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    args=parser.parse_args()
    out=[result(args.work, profile) for profile in ("r2","b1")]
    assert out[0]["settings"] == out[1]["settings"]
    print(json.dumps(out, indent=2))
