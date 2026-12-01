#!/usr/bin/env python3
"""Source-only D83/D55 byte and timing transfer. Optional receipt readback, no native work."""

import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
SOL = HERE.parents[2]
ASTRA = ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129"
PINS = {
    "D55_census": (SOL / "b6_interaction/RESULT.json", "9fec16782b2c6a7ad1ee5e33e70ba0b51da890dbc9349db57a7884fedc91903e"),
    "batch2": (ASTRA / "D84_BATCH2_TRAINED_RESULT.json", "d9d9561385b2156aab43843a55e4dfc92d71ac025e0c460d1e3a23e6f74588d0"),
    "batch3": (ASTRA / "D84_BATCH3_TRAINED_RESULT.json", "cddb92d993bb5d661a48c011c84552047dcdc2ecde5751168098bde1e7772b21"),
    "first_fold": (ASTRA / "D84_BATCH3_MATCHED_TOWER.json", "a116741b899b9478b3a0b0da5869232883abbcddb67a8ca051cb995d5a02f42e"),
    "stream_cpu": (ASTRA / "D65_RESIDENT_LOAD_READBACK.json", "436ae39900d7f7604c43429ac85ac6397552a1c9ebb75b15d027913618101a61"),
    "J3": (HERE.parent / "joint_boundary/JOINT_J3_INSTRUMENTED_RESULT.json", "73b99fff35ce1b26d65f54e4d3d1f18d72f6863864b21c8311c9de10e8213831"),
}


def read(path, expected):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == expected, path
    return json.loads(raw)


def ligero(groups, rows):
    return (groups + 1) * (16384 + 280) * 16 + 280 * (8 + 8 * rows + 32 + 15 * 32)


def frontier(q, depth):
    return max(2 - u + sum(min(u, 1 << i) for i in range(1, depth)) for u in range(1, q + 1))


def joint(planes):
    # Reuse the approved J3 19/20, 15/18, 10/14, 11/15 rates.
    # The tail rungs still fit in 33/17/1 logical rows at 31/33 planes.
    rounds = planes.bit_length()
    def switch_rows(src_log, pads, k, dst_log):
        return ((1 << src_log) + 2*pads + 2*k + (1 << dst_log)) >> dst_log
    assert switch_rows(19,275,rounds,14) == 33
    assert switch_rows(14,120,6,10) == 17
    assert switch_rows(10,120,5,11) == 1
    def rung(k, q, depth, lanes):
        return 32 + 16 * (2*k + 1) + q * (8 + 32 + 8*lanes + 32*depth)
    base = 32 + 16 + 16*(2048+120) + 120*(8 + 2*(32 + 16 + 32*15))
    return 32 + 8 + rung(rounds, 275, 20, planes+3) + rung(6, 120, 18, 68) + rung(5, 120, 14, 36) + base


def model(receipt=None):
    p = {k: read(*v) for k,v in PINS.items()}
    v = p["D55_census"]["variants"][1]
    g = v["source_census_CODE"]
    n, src_width = 32, 1 << 20
    wide = [(g[f"{name}_data"]*16384+2*g[f"{name}_sites"]+src_width-1)//src_width for name in ("a","h")]
    assert wide == [36,40]
    old_a, old_h = (ligero(g[name.lower()+"_groups"], g[name]) for name in ("A","H"))
    endpoints, boundaries = 2*ligero(1,37), 31*ligero(2,38)
    fork_fixed = 216 + g["slot_bytes"]
    mask_old = 2*1024*16 + 256*(8+g["m_rows"]*8+32+32*12)
    mask_cap = mask_old - 32*(256*12-frontier(256,12)) + 4
    head, tail = 80, 112
    old = head + 31*32 + tail + boundaries + endpoints + n*(fork_fixed+mask_old+old_a+old_h)
    assert old == v["W16R2_codec_MODEL"]["total"] == 818728672
    b3 = p["batch3"]["receipt"]
    # Block-only M sizes measured by parsing all 26 archived /2 frames.
    # Keep the public census tied to the complete frame digest list. Optional
    # --receipt replays the byte-level census instead of using this readback.
    masks = (164868, 4371000, 170404)
    if receipt is not None:
        sys.path.insert(0,str(ASTRA))
        from trained_receipt import inspect_frame, read_candidate
        from replay_revision2 import SPEC
        spec = read_candidate(SPEC)
        items = [inspect_frame(receipt/f"segment-{i:03}.bin", i, spec) for i in range(1,27)]
        assert [row[4] for row in items] == b3["segment_sha256"][1:-1]
        sizes = [row[0]["M"] for row in items]
        assert (min(sizes),sum(sizes),max(sizes)) == masks
    tower_lo = min(b3["tower_bytes"]) + 4
    tower_avg = F(b3["components"]["block_AH_tower"],26)
    tower_cap = b3["tower_wire_limit"] + 4
    mask_avg = F(masks[1],26)
    assert joint(27) == p["J3"]["runs"]["joint"]["bytes"] == 648432
    def total(tower, mask, retired=31):
        return head + tail + 4 + joint(retired) + (endpoints if retired == 31 else 0) + n*(fork_fixed+tower+mask)
    L = F(n,26)
    cpu = p["stream_cpu"]["arms"]["small"]["steady_prover_cpu_s_per_request"]
    m = re.search(r"cpu_proc_s=([0-9.]+).*metal_warm_proc_s=([0-9.]+)",p["first_fold"]["installed_geometry"])
    cpu_saved = float(m[1])-float(m[2])
    w2, w3 = (p[name]["prove"]["prove_seconds"]*L for name in ("batch2","batch3"))
    c2, c3 = cpu*L, cpu*L-n*cpu_saved
    return {
        "scope": "MODELED D55 hidden-plane T128 envelope on measured synthetic 8B W16R2 geometry, not a proved 8B B6b/J result.",
        "inputs_sha256": {k:pin for k,(_,pin) in PINS.items()},
        "counted": dict(measured_legacy_reconciled_bytes=old, legacy_A_H_per_block=[old_a,old_h], wide_A_H_rows=wide,
                        A_H_physical_lanes=78, legacy_boundaries_bytes=boundaries, legacy_endpoints_bytes=endpoints,
                        legacy_M_bytes_per_block=mask_old, fork_slot_and_header_bytes=fork_fixed),
        "classifier_measured": dict(tower_bytes_mean_including_length=float(tower_avg), M_bytes_mean=float(mask_avg),
                                    block_frame_bytes_mean=sum(b3["segment_bytes"][1:-1])/26, J3_bytes=joint(27)),
        "model_bytes": dict(compact_M_J31_mean=round(total(tower_avg,mask_avg)),
                            compact_M_J31_low_observed_transfer=round(total(tower_lo,masks[0])),
                            compact_M_J31_conditioned_ceiling=round(total(tower_cap,mask_cap)),
                            old_M_J31_mean=round(total(tower_avg,mask_old)), old_M_J31_conditioned_ceiling=round(total(tower_cap,mask_old)),
                            same_statement_J31_root_payload_and_retained_endpoints=joint(31)+endpoints,
                            J31_root_plus_payload=joint(31), J33_root_plus_payload=joint(33),
                            revised_statement_J33_compact_M_mean=round(total(tower_avg,mask_avg,33)),
                            compact_M_unmodified_join_mean=round(old+n*(tower_avg+mask_avg-old_a-old_h-mask_old))),
        "timing_assumed": dict(batch2_proof_wall_s=float(w2), batch3_proof_wall_s=float(w3),
                               batch2_process_cpu_s=float(c2), batch3_process_cpu_s=float(c3),
                               J31_analogy_extra_wall_s=p["J3"]["added_prove_ns"]*1e-9*31/27,
                               J31_analogy_extra_cpu_s=p["J3"]["added_exact_child_cpu_us"]*1e-6*31/27,
                               batch3_plus_J_wall_s_scenario=[float(w3)*.8,float(w3)*1.2+1],
                               batch3_plus_J_cpu_s_scenario=[float(c3)*.8,float(c3)*1.2+4]),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    print(json.dumps(model(args.receipt),sort_keys=True,indent=2,allow_nan=False))
