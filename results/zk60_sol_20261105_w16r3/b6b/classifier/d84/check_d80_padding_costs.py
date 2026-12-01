#!/usr/bin/env python3
"""Count installed 3B padding and reproduce conditional D80/D86 prices.

Optional --phase-json reprices an admitted resident trace. Supply it only
after the independent clean guest has accepted that request. No native work.
"""

import argparse
import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
T, W, BLOCKS = 128, 16384, 26
# A and H numbers are base-field planes; each H extension plane takes two.
DOM = {
    "L": (9 * T, W, 2, 2, 2),
    "D": (3072 * T, 4096 * T, 19, 20, 19),
    "Q": (4096 * T, 4096 * T, 6, 6, 6),
    "Kv": (1024 * T, 1024 * T, 6, 6, 6),
    "S": (32 * T * T, 32 * T * T, 8, 10, 8),  # one exp tuple
    "F": (9216 * T, 16384 * T, 9, 10, 8),    # one activation tuple
}


def borrowed_phases(gpu):
    w = (.028 + .264 / 2) / 2.649  # historical overlap split equally
    p = gpu * (1 - w)
    return (dict(a=p * .193, h=p * .149, d=p * .495 * 13.6 / 49.1,
                 f=p * .495 * 20.6 / 49.1, wit=gpu * w), None)


def resident_phases(path, gpu):
    report = json.loads(path.read_bytes())
    svc = report["service_summary"]
    assert report["expected_blocks"] == report["measured_blocks"] == BLOCKS
    assert (svc["mode"], svc["lanes"], svc["lane_threads"], svc["requests"], svc["accepted"]) == (
        "resident-serve", 1, 8, 1, 1)
    assert svc["witness_cache_bytes"] == 16 * 2**30 and report["guard_summary"]["guard_class"] == "gpu"
    assert report["untagged_buffers"] == 0
    window = report["full_request_window"]
    buckets = report["full_request_buckets"]["breakdown"]
    t = window["gpu_busy_union_s"]
    assert math.isfinite(t) and t > 0

    def group(name):
        return window["breakdown"][name]["equal_split_ms"] / 1000

    def index(i):
        return sum(x["equal_split_ms"] for k, x in buckets.items() if k.startswith(f"slot_{i:02d}_")) / 1000

    measured = dict(a=group("commit_a"), h=group("commit_h"), d=index(14), f=index(18),
                    wit=group("witness_wprod"))
    assert all(math.isfinite(v) and v > 0 for v in measured.values()) and sum(measured.values()) <= t + .001
    return ({k: v * gpu / t for k, v in measured.items()},
            dict(request_gpu_s=t, raw_equal_split_s=measured, trace_sha256=report["trace_sha256"]))


def main(phase_path):
    d65 = json.loads((HERE / "D65_MATCHED_STREAM_READBACK.json").read_bytes())
    d86 = json.loads((ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129"
                      / "D86_BF16_RESULT.json").read_bytes())
    steady = d65["arms"]["installed"]["proof_windows"]["steady"]
    requests = steady["proved_positions"] // T
    assert requests == 48 and requests * T == steady["proved_positions"]
    wall = steady["seconds"] / requests
    gpu = wall * steady["device_gpu_busy_fraction"]
    rate = d86["measurements"]["windows"]["steady"]["padded_positions_per_second"] / T
    phase, measured = resident_phases(phase_path, gpu) if phase_path else borrowed_phases(gpu)

    counts = {k: dict(live=live, cube=cube, pad=cube-live, a_base_rows=(cube//W)*a,
                      h_base_rows=(cube//W)*h, lookup_cap=cube*q, lookup_outside_live=(cube-live)*q)
              for k, (live, cube, a, h, q) in DOM.items()}
    ra = 4 + 2 + sum(z["a_base_rows"] for z in counts.values()) + 16 + 224
    rh = sum(z["h_base_rows"] for z in counts.values()) + 34 + 90
    assert (ra, rh) == (2504, 2606)
    p_d, p_f = (counts[k]["pad"] / counts[k]["cube"] for k in ("D", "F"))
    a_d, a_f = (counts[k]["pad"] // W * DOM[k][2] for k in ("D", "F"))
    h_d, h_f = (counts[k]["pad"] // W * DOM[k][3] for k in ("D", "F"))
    commit_d = phase["a"] * a_d / ra + phase["h"] * h_d / rh
    commit_f = phase["a"] * a_f / ra + phase["h"] * h_f / rh
    slot_d, slot_f = phase["d"] * p_d, phase["f"] * p_f
    live_mac = 3072 * (2 * 4096 + 2 * 1024 + 3 * 9216)
    padded_mac = 4096 * (2 * 4096 + 2 * 1024 + 3 * 16384)
    wit = phase["wit"] * (1 - live_mac / padded_mac)
    wit_d_only = phase["wit"] * p_d
    # Tick 28 window weights. Not measured within the new 3B command buffer.
    slot_skip_lo = .6 * (slot_d * (3.546 + 5.345) / 14.007 + slot_f * (6.377 + 9.020) / 21.339)
    slot_skip_hi = slot_d * (.995 + 3.546 + 5.345) / 14.007 + slot_f * (1.701 + 6.377 + 9.020) / 21.339

    def price(lo, hi=None):
        if hi is None:
            hi = lo
        return dict(gross_gpu_s_per_request=[lo, hi], share_of_sampled_gpu_budget=[lo/gpu, hi/gpu],
                    bf16_overhead_factor_at_full_pass_through=[(wall-hi)*rate, (wall-lo)*rate])

    ranges = (3, 4, 5, 6, 7, 12, 13, 15, 16)
    assert sum(max(1, (1 << k) // W) for k in ranges) == 13
    tab_genuine = 3 * 256 + sum(1 << k for k in ranges)
    pad_n = sum(counts[k]["lookup_outside_live"] for k in counts)
    cap_n = sum(counts[k]["lookup_cap"] for k in counts)
    assert (pad_n, cap_n) == (9_860_864, 34_897_920)
    p = 0xFFFFFFFF00000001
    assert (p - 1) % 3 == 0 and (p - 1) % 9 != 0
    assert (a_d, h_d, a_f, h_f) == (152, 160, 504, 560)
    print(json.dumps(dict(
        scope="Read-only geometry plus time scenarios. No new native work.",
        phase_basis="ASSUMED transfer from admitted 1-lane 3B" if measured else "ASSUMED older 8B transfer",
        full_d65_gpu_busy_equivalent_s=gpu, full_d65_wall_s=wall, current_bf16_overhead=wall*rate,
        direct_resident_measurement=measured, transferred_phase_s=phase, per_block=counts,
        baseline_a_h_rows=(ra,rh), repacked_d_and_f_a_h_rows=(ra-a_d-a_f,rh-h_d-h_f),
        raw_codeword_storage_saving_bytes_per_request=(a_d+h_d+a_f+h_f)*2*W*8*BLOCKS,
        special_domains=dict(t_ht_a_row_slack_words=4*(W-T)+2*(W-32*T),
                             tab_table_positions=16*W,tab_unpadded_table_positions=tab_genuine),
        padded_queries_including_tuples=pad_n,total_queries_including_tuples=cap_n,
        witness_macs_per_position_layer=dict(padded=padded_mac,live=live_mac),
        attribution_scenarios=dict(commit_d=commit_d,commit_f=commit_f,
                                   full_slots_volume_only=slot_d+slot_f,full_witness_volume_only=wit),
        remedies=dict(same_proof_drop_commitment_rows=price(0),
                      same_proof_h157_pairs=price(slot_skip_lo,slot_skip_hi),
                      same_proof_trim_integer_witness_products=price(0,wit),
                      new_profile_d_only_geometry=price(commit_d,commit_d+slot_d+wit_d_only),
                      new_profile_repack_d_f_commitments_only=price(commit_d+commit_f),
                      new_profile_full_d_f_geometry_stretch=price(commit_d+commit_f+slot_d+slot_f+wit))
    ), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase-json", type=Path)
    main(parser.parse_args().phase_json)
