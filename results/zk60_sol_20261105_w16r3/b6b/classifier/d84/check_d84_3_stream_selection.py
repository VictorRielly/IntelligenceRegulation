#!/usr/bin/env python3
"""Independently recompute the Batch 3 slot choice from completed stream evidence."""

import argparse
from datetime import timedelta
from fractions import Fraction
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_d84_3_stream_retained import verify
import readback_d86_bf16 as d86

PLAN = [(slot, arm) for slot in (1, 6) for arm in ("installed", "small")]


def choose(compact):
    assert set(compact) == {1, 6}
    elapsed = {slot: Fraction(str(row["windows"]["steady"]["seconds"])) for slot, row in compact.items()}
    assert all(t > 0 for t in elapsed.values())
    best = min(elapsed.values())
    headroom = {slot: best/t for slot,t in elapsed.items()}
    eligible = sorted(slot for slot,r in headroom.items() if r >= Fraction(49, 50))
    for row in compact.values():
        assert d86.positive(row["peak_rss_gib"]) and d86.positive(row["peak_vram_mib"])
    selected = min(eligible, key=lambda slot: (compact[slot]["peak_rss_gib"],
                                                compact[slot]["peak_vram_mib"], elapsed[slot], slot))
    return dict(selected_slots=selected, within_two_percent=eligible, fastest_positions_per_s=float(6144/best),
                compact_speed_relative_to_fastest={slot:float(r) for slot,r in headroom.items()})


def verify_all(work, require_terminal, published):
    arms, pending, seen = {}, [], set()
    latest_end = None
    for slot, arm in PLAN:
        group = work/f"stream-slots-{slot}"
        label = f"{slot}-{arm}"
        gp = group/f"stream-{arm}.guard.json"
        if not gp.is_file():
            pending.append(label)
            continue
        assert not pending, "a later guard is terminal before an earlier scheduled arm"
        row = verify(group, arm, slot)
        g = d86.read(gp)
        assert row["guarded_terminal_id"] == g["run_id"] and g["run_id"] not in seen
        seen.add(g["run_id"])
        end = d86.stamp(g["ts_end"])
        start = end - timedelta(seconds=g["child_wall_seconds"])
        # Guard timestamps have whole-second precision.
        assert latest_end is None or latest_end <= start + timedelta(seconds=2)
        latest_end = end
        arms[label] = row
    assert not require_terminal or not pending, "both profiles must finish at both slot limits"
    decision = choose({n:arms[f"{n}-small"] for n in (1, 6)}) if not pending else None
    gate_sha = None
    if published is not None:
        assert decision is not None
        gate = d86.read(published)
        assert gate["status"] == "passed"
        declared = gate["slot_selection"]
        assert all(declared[k] == decision[k] for k in ("selected_slots", "within_two_percent"))
        d86.close(declared["fastest_positions_per_s"],decision["fastest_positions_per_s"],"fastest compact arm")
        assert set(gate["slot_comparisons"]) == {"1", "6"}
        for slots, arm in PLAN:
            row = arms[f"{slots}-{arm}"]
            assert row["source_commit"] == gate["commit"]
            comp = gate["slot_comparisons"][str(slots)]
            pair = work/f"stream-slots-{slots}"/"D65_MATCHED_STREAM.json"
            assert d86.digest(pair) == comp["stream_sha256"]
            measured = d86.read(pair)["arms"][arm]
            assert measured["guard"]["run_id"] == row["guarded_terminal_id"]
            assert comp["baseline_bf16_sha256"] == row["baseline_bf16_sha256"]
            for n in ("peak_rss_gib","peak_vram_mib"):
                assert comp["profile_memory"][arm][n] == row[n]
            factors = comp["factors"]["proof_profiles"][arm]
            for n in ("steady","amortized"):
                v = factors["windows"][n]
                d86.close(v["raw_over_proved"],row["windows"][n]["raw_bf16_over_proved"],f"{slots}/{arm}/{n} factor")
                d86.close(v["proved_padded_positions_per_s"],row["windows"][n]["padded_positions_per_s"],
                          f"{slots}/{arm}/{n} rate")
            d86.close(factors["raw_over_through_all_separate_checks"],row["windows"]["through_all_checks"]["raw_bf16_over_proved"],
                      f"{slots}/{arm} checked factor")
        gate_sha = d86.digest(published)
    return dict(scope="Retained matched-stream evidence only. A recommendation does not change a native default or approve a merge.",
                verified_arms=arms, awaiting=pending, decision=decision, matching_published_gate_sha256=gate_sha)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path)
    ap.add_argument("--require-terminal", action="store_true")
    ap.add_argument("--published", type=Path)
    args = ap.parse_args()
    print(json.dumps(verify_all(args.work.resolve(strict=True),args.require_terminal,args.published),
                     indent=2,allow_nan=False,sort_keys=True))
