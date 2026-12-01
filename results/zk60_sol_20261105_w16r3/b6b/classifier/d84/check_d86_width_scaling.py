#!/usr/bin/env python3
"""Read retained D65/D86 metrics and compute a T128 width-scaling scenario."""

import json
from dataclasses import dataclass
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
T, W, OPEN = 128, 1 << 14, 280
G8, CAD8 = 2.649, 3.668  # Batch 7 serve4, test weights, whole-device union
WIT_SHARE = (.028 + .264 / 2) / G8  # equally assign prover/writer overlap


def p2(x):
    return 1 << (x - 1).bit_length()


@dataclass(frozen=True)
class Model:
    d: int
    f: int
    h: int
    k: int
    layers: int
    vocab: int
    head: int = 128

    def count(self, tokens=T):
        t, d, f, h = map(p2, (tokens, self.d, self.f, self.h))
        q, k = self.h * self.head, self.k * self.head
        qp = h * self.head
        l = self.layers
        dims = (t, h * t) + tuple(max(W, x) for x in (
            16 * t, t * d, t * qp, t * k, h * t * t, t * f, 256))
        rr = [max(1, n // W) for n in dims]
        ar = sum(a * r for a, r in zip((4, 2, 2, 19, 6, 6, 8, 9, 16), rr)) + 224
        hr = sum(a * r for a, r in zip((0, 0, 2, 20, 6, 6, 10, 10, 34), rr)) + 90
        lookups = sum(n * c for n, c in zip(dims[2:8], (2, 19, 6, 6, 8, 8)))
        # 8B's measured four-per-thousand small-commit category roughly
        # covers these. Two app stages are counted but have no measured share.
        bound_r = max(1, (t * d + W - 1) // W) + 6
        vocab_rows = max(1, p2(self.vocab) // 4096)
        do_rows = max(1, d // 4096)
        ti_rows = max(1, t // 4096)
        stage_in = (ti_rows + vocab_rows + 8, 2 * (ti_rows + vocab_rows + 1) + 8)
        stage_out = (4 + 12 * do_rows + 60, 2 * (3 + 6 * do_rows) + 20)
        stage_code = (sum(stage_in) + sum(stage_out)) * 16384
        # input token endpoint: one data row at T128 plus five mask rows
        stage_code += ((t + 255) // 256 + 5) * 2048
        stage_gather = (sum(stage_in) + sum(stage_out) + (t + 255) // 256 + 5) * 256
        mat = self.d * (2 * q + 2 * k + 3 * self.f)
        pmat = d * (2 * qp + 2 * k + 3 * f)
        # Two FLOPs/MAC. QK + PV each visits (T+1)/2 keys on average.
        raw = 2 * l * (mat + q * (tokens + 1)) + 2 * self.d * self.vocab / tokens
        return {
            "layers": l, "dims": dims, "a_rows": ar, "h_rows": hr,
            "boundary_rows": bound_r, "in_stage_a_h_rows": stage_in,
            "out_stage_a_h_rows": stage_out, "queries_including_tuples": lookups,
            "logical_a_h_code_words_per_position": l * (ar + hr) * 2 * W / tokens,
            "core_commit": l * (ar + hr) * 2 * W,
            "bound_stage_commit": (l + 1) * bound_r * 2 * W + stage_code,
            "gathers": (l * (ar + hr) + (l + 1) * bound_r) * OPEN + stage_gather,
            "witness_macs_per_position": l * pmat,
            "weight_fold_scan_cells_per_request": l * pmat,
            "raw_flops_per_position": raw,
        }


def main():
    stream = json.loads((HERE / "D65_MATCHED_STREAM_READBACK.json").read_text())
    d86_dir = ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129"
    bf16 = json.loads((d86_dir / "D86_BF16_RESULT.json").read_text())
    steady = stream["arms"]["installed"]["proof_windows"]["steady"]
    wall3 = steady["seconds"] * T / steady["proved_positions"]
    g3 = wall3 * steady["device_gpu_busy_fraction"]
    raw3 = bf16["measurements"]["windows"]["steady"]["padded_positions_per_second"]
    dims = json.loads((d86_dir / "../a7_model_recovery_20261104/evidence/config.json").read_text())
    models = {
        "3B": Model(3072, 9216, 32, 8, 26, 131072),
        "8B": Model(dims["hidden_size"], dims["intermediate_size"], dims["num_attention_heads"],
                    dims["num_key_value_heads"], dims["num_hidden_layers"], dims["vocab_size"]),
        # Meta llama-models sku_list.py (BF16-mp8), with the MLP rounding
        # in models/llama3/model.py. Hypothetical W16R2 extensions only.
        "70B": Model(8192, 28672, 64, 8, 80, 128256),
        "405B": Model(16384, 53248, 128, 8, 126, 128256),
    }
    m = {key: val.count() for key, val in models.items()}
    assert (m["8B"]["a_rows"], m["8B"]["h_rows"], m["8B"]["boundary_rows"]) == (2504, 2606, 38)
    assert (m["3B"]["a_rows"], m["3B"]["h_rows"], m["3B"]["boundary_rows"]) == (2504, 2606, 38)
    assert (m["3B"]["in_stage_a_h_rows"], m["3B"]["out_stage_a_h_rows"]) == ((41, 76), (76, 38))
    a, b = m["3B"], m["8B"]

    def gpu_index(key):
        v = m[key]
        z, ref = v["dims"], b["dims"]
        l = v["layers"] / b["layers"]
        dom = [l * ai / bi for ai, bi in zip(z, ref)]
        # Isolated profile traces count one extra D support table in 3B.
        d_factor = 37 / 36 if key == "3B" else 1
        # Slot 14-18 weights normalized to the Batch 7 aggregate 49.5%.
        core_zc = .495 * sum(w * r for w, r in zip(
            (13.6, 4.7, 2.7, 7.5, 20.6),
            (dom[3] * d_factor, dom[4], dom[5], dom[6], dom[7]))) / 49.1
        prover = (.342 * v["core_commit"] / b["core_commit"] + core_zc
                  + .037 * dom[8] + .072 * dom[3] + .014 * dom[2] + .026 * dom[6]
                  + .004 * v["bound_stage_commit"] / b["bound_stage_commit"]
                  + .004 * v["gathers"] / b["gathers"] + .001 * l) / .995
        w = v["witness_macs_per_position"] / b["witness_macs_per_position"]
        return (1 - WIT_SHARE) * prover, WIT_SHARE * w

    model_index = {k: gpu_index(k) for k in m}
    g_index = {k: sum(v) for k, v in model_index.items()}
    assert abs(g_index["8B"] - 1) < 1e-9
    for key, v in m.items():
        r = v["raw_flops_per_position"] / a["raw_flops_per_position"]
        raw = raw3 / r
        g_3 = g3 * g_index[key] / g_index["3B"]
        g_8 = G8 * g_index[key]
        if key == "3B":
            wall_lo = wall_hi = wall3
            raw_lo = raw_hi = raw3
        else:
            # Not a CI. Band centers use arithmetic midpoints of residual/anchor.
            # The two observed horizon clocks contain different implementations.
            host_lo = (wall3 - g3) * model_index[key][0] / model_index["3B"][0]
            host_hi = (CAD8 - G8) * max(model_index[key][0] / model_index["8B"][0],
                                       v["weight_fold_scan_cells_per_request"] / b["weight_fold_scan_cells_per_request"])
            wall_lo, wall_hi = min(g_3, g_8) + host_lo, max(g_3, g_8) + host_hi
            raw_lo, raw_hi = .8 * raw, 1.2 * raw
        v.update(gpu_s_per_request_calibration_3b=g_3, gpu_s_per_request_calibration_8b=g_8,
                 dense_witness_share_of_gpu_index=model_index[key][1] / g_index[key],
                 raw_positions_per_second_center=raw,
                 raw_positions_per_second_band=[raw_lo, raw_hi],
                 proof_wall_s_per_request_band=[wall_lo, wall_hi],
                 proof_positions_per_second_band=[T / wall_hi, T / wall_lo],
                 overhead_center=raw * (wall_lo + wall_hi) / (2 * T),
                 overhead_band=[raw_lo * wall_lo / T, raw_hi * wall_hi / T])
    print(json.dumps(m, indent=2))


if __name__ == "__main__":
    main()
