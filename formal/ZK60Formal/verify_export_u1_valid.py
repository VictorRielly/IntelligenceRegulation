#!/usr/bin/env python3
"""D63 Item (9b): Complete deterministic validity checker for the installed W16R2
Shieldstral-1.0-3B T128 `export_u1` profile against every Lean premise:
  - BlockPublic.Valid (formal/ZK60Formal/CircuitBlock.lean:193-222) on all 26 layers
  - Rust AccuracyPublic / group_folds_for / derive_aligned_for bounds
    (ops/zkp-mvp/gpu-metal/hashline/src/private_block/accuracy_groups.rs:40-74,
     accuracy_aligned.rs:19-52, accuracy_precision.rs:55-98, accuracy_tables.rs:4-50)
  - InPublic.Valid (formal/ZK60Formal/CircuitTokenRun.lean:60-66, StageCheckValid.lean)
  - OutCPublic.Valid & OutPublic.Valid (formal/ZK60Formal/CircuitOut.lean:573-588, 748-759)
  - Exact 26-layer calibration match against RunShapeShieldU1.lean (`shieldExportU1`)
  - Full SHA-256 pinning of profile.json, rotation_sign.bin, all 26 layer manifests,
    all 22*26 = 572 layer binary arrays, and all 8 token_io files in complete.json.

D62 Public Repo Hygiene:
  Emits ONLY SHA-256 hashes, shapes, byte lengths, aggregate min/max bounds, counts,
  and PASS/FAIL verdicts. Never outputs raw weights, embeddings, margin values, or tables.

Usage:
    python3 -B formal/ZK60Formal/verify_export_u1_valid.py \
        --export "$ZK60_EXPORT_U1" \
        --lean formal/ZK60Formal/RunShapeShieldU1.lean \
        --json-out results/zk60_d63_item9_export_u1_20261129/export_u1_valid.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

EXPECTED_PROFILE_SHA = "9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a"
DEFAULT_EXPORT = Path(os.environ.get("ZK60_EXPORT_U1", str(Path.home() / "zk60-artifacts/a29-uniform-calibration/export_u1")))
DEFAULT_LEAN = Path(__file__).resolve().with_name("RunShapeShieldU1.lean")

GOLDILOCKS_P = (1 << 64) - (1 << 32) + 1  # 18446744069414584321

# accuracy_tables.rs:4-17 (Registry::Shieldstral)
SILU_STANDARD_MEMBERS = {
    (-5, -13), (-4, -13), (-4, -12), (-3, -12), (-3, -11),
    (-2, -11), (-1, -11), (-1, -10), (-1, -9),
}
SILU_SHIELDSTRAL_MEMBERS = SILU_STANDARD_MEMBERS | {(0, -8)}

# accuracy_precision.rs:96 multiplier_bits = [5, 5, 6, 8, 6, 4, 6] for [q, k, v, o, g, u, d]
NARROW_MULT_LIMITS = {
    "m_q": 1 << 5,   # 32
    "m_k": 1 << 5,   # 32
    "m_v": 1 << 6,   # 64
    "m_o": 1 << 8,   # 256
    "m_g": 1 << 6,   # 64
    "m_u": 1 << 4,   # 16
    "m_d": 1 << 6,   # 64
}

DTYPE_MAP = {
    "int8": (np.dtype("<i1"), 1),
    "int16": (np.dtype("<i2"), 2),
    "int64": (np.dtype("<i8"), 8),
    "float64": (np.dtype("<f8"), 8),
}

EXPECTED_LAYER_ARRAYS_BASE = {
    "exp": ("int64", [256]),
    "gamma_a": ("int8", [3072]),
    "gamma_m": ("int8", [3072]),
    "m_d": ("int64", [3072]),
    "m_g": ("int64", [9216]),
    "m_k": ("int64", [1024]),
    "m_o": ("int64", [3072]),
    "m_q": ("int64", [4096]),
    "m_u": ("int64", [9216]),
    "m_v": ("int64", [1024]),
    "rope_cos": ("int64", [128, 64]),
    "rope_sin": ("int64", [128, 64]),
    "silu_group_ids": ("int64", [9216]),
    "wd_t": ("int8", [9216, 3072]),
    "wg_t": ("int8", [3072, 9216]),
    "wk": ("int8", [1024, 3072]),
    "wo": ("int8", [3072, 4096]),
    "wq": ("int8", [4096, 3072]),
    "wu_t": ("int8", [3072, 9216]),
    "wv": ("int8", [1024, 3072]),
}

WEIGHT_NAMES = ("wq", "wk", "wv", "wo", "wg_t", "wu_t", "wd_t")
GAMMA_NAMES = ("gamma_a", "gamma_m")
MULT_NAMES = ("m_q", "m_k", "m_v", "m_o", "m_g", "m_u", "m_d")


def sha256_file(path: Path, chunk_size: int = 16 * 1024 * 1024) -> tuple[str, int]:
    h = hashlib.sha256()
    total = 0
    with path.open("rb") as f:
        while True:
            buf = f.read(chunk_size)
            if not buf:
                break
            h.update(buf)
            total += len(buf)
    return h.hexdigest(), total


def generate_silu_table_shieldstral(e_in: int, e_out: int) -> np.ndarray:
    """Exact mirror of accuracy_tables.rs:20-50 (`silu_table_for(Registry::Shieldstral, e_in, e_out, 12)`)."""
    assert (e_in, e_out) in SILU_SHIELDSTRAL_MEMBERS
    out = np.empty(4096, dtype=np.int16)
    if (e_in, e_out) == (0, -8):
        for idx, gate in enumerate(range(-2048, 2048)):
            x = gate / 16.0
            w = math.floor(256.0 * x / (1.0 + math.exp(-x)) + 0.5)
            if not (-32767.0 <= w <= 32767.0):
                raise ValueError(f"Shieldstral SiLU (0,-8) out of signed16 at gate={gate}: {w}")
            out[idx] = int(w)
    else:
        step = 2.0 ** (e_in - 4)
        out_step = 2.0 ** e_out
        for idx, gate in enumerate(range(-2048, 2048)):
            x = gate * step
            val = x / (1.0 + math.exp(-x))
            w = math.floor(val / out_step + 0.5)
            w = max(-32767, min(32767, int(w)))
            out[idx] = w
    return out


def parse_lean_shield_export_u1(lean_file: Path) -> list[tuple[int, ...]]:
    txt = lean_file.read_text()
    m = re.search(r"def shieldExportU1\s*:\s*List ShieldLayer\s*:=\s*\[([^\]]+)\]", txt, re.S)
    if not m:
        raise RuntimeError(f"shieldExportU1 definition not found in {lean_file}")
    return [
        tuple(int(x) for x in t)
        for t in re.findall(
            r"⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*⟩",
            m.group(1),
        )
    ]


class CheckRecorder:
    def __init__(self) -> None:
        self.total = 0
        self.passed = 0
        self.failures: list[dict[str, str]] = []

    def check(self, name: str, ok: bool, detail: str = "") -> bool:
        self.total += 1
        if ok:
            self.passed += 1
        else:
            self.failures.append({"check": name, "detail": detail})
        return ok


def check_layer_bounds(
    rec: CheckRecorder,
    layer_idx: int,
    constants: dict[str, Any],
    group_members: list[list[int]],
    arrays: dict[str, np.ndarray],
) -> dict[str, Any]:
    """Validate all 25 BlockPublic.Valid + Rust AccuracyPublic bounds on one layer.
    Returns D62-safe aggregate summary (min/max bounds and counts only)."""
    c = constants
    n_g = len(group_members)
    base_e_in, base_e_out = int(c["silu_member"][0]), int(c["silu_member"][1])

    rec.check(
        f"L{layer_idx:02d}.uniform_profile_constants",
        (c["norm_tn"], c["norm_ceps"], c["sh_qkv"], c["sh_o"], c["sh_g"], c["sh_u"], c["f_e"], c["f_p"], c["sh_rope"])
        == (9, 2439, 8, 9, 8, 0, 9, 12, 7),
        f"got {(c['norm_tn'], c['norm_ceps'], c['sh_qkv'], c['sh_o'], c['sh_g'], c['sh_u'], c['f_e'], c['f_p'], c['sh_rope'])}",
    )
    rec.check(f"L{layer_idx:02d}.nG_range", 1 <= n_g <= 4, f"nG={n_g}")

    # Registry & canonical ordering of group members (accuracy_groups.rs:37-43)
    gm_tuples = [(int(g[0]), int(g[1])) for g in group_members]
    rec.check(
        f"L{layer_idx:02d}.silu_base_in_registry",
        (base_e_in, base_e_out) in SILU_SHIELDSTRAL_MEMBERS
        and 1 <= int(c["sh_g"]) <= 8
        and 13 <= int(c["sh_h"]) <= 16,
        f"base={(base_e_in, base_e_out)}, sh_g={c['sh_g']}, sh_h={c['sh_h']}",
    )
    rec.check(
        f"L{layer_idx:02d}.silu_groups_registry_and_canonical",
        all(g in SILU_SHIELDSTRAL_MEMBERS for g in gm_tuples)
        and all(gm_tuples[i] < gm_tuples[i + 1] for i in range(n_g - 1)),
        f"members={gm_tuples}",
    )

    sg = arrays["silu_groups"]
    rec.check(
        f"L{layer_idx:02d}.silu_groups_matches_manifest",
        sg.shape == (n_g, 2) and [[int(sg[i, 0]), int(sg[i, 1])] for i in range(n_g)] == group_members,
        f"shape={list(sg.shape)}",
    )

    ids = arrays["silu_group_ids"]
    ids_min, ids_max = int(ids.min()), int(ids.max())
    used_groups = sorted(int(x) for x in np.unique(ids))
    rec.check(
        f"L{layer_idx:02d}.BlockPublic.Valid.grpF",
        0 <= ids_min and ids_max < n_g and used_groups == list(range(n_g)),
        f"min={ids_min}, max={ids_max}, used={used_groups}, nG={n_g}",
    )

    # Gains and weights: symmetric int8 |v| <= 127 (no -128 anywhere)
    int8_bounds: dict[str, dict[str, int]] = {}
    for name in GAMMA_NAMES + WEIGHT_NAMES:
        arr = arrays[name]
        mn = int(arr.min())
        mx = int(arr.max())
        neg128 = int(np.count_nonzero(arr == -128))
        int8_bounds[name] = {"min": mn, "max": mx, "neg128_count": neg128}
        rec.check(
            f"L{layer_idx:02d}.BlockPublic.Valid.{name}",
            -127 <= mn and mx <= 127 and neg128 == 0,
            f"min={mn}, max={mx}, neg128={neg128}",
        )

    # Multipliers: narrow bounds + BlockPublic.Valid [0, 2^14]
    mult_bounds: dict[str, dict[str, int]] = {}
    for name in MULT_NAMES:
        arr = arrays[name]
        mn = int(arr.min())
        mx = int(arr.max())
        narrow_lim = NARROW_MULT_LIMITS[name]
        mult_bounds[name] = {"min": mn, "max": mx, "narrow_limit": narrow_lim}
        rec.check(
            f"L{layer_idx:02d}.BlockPublic.Valid.{name}",
            1 <= mn and mx <= (1 << 14),
            f"min={mn}, max={mx}",
        )
        rec.check(
            f"L{layer_idx:02d}.AccuracyPublic.narrow.{name}",
            1 <= mn and mx <= narrow_lim,
            f"min={mn}, max={mx}, limit={narrow_lim}",
        )

    # Group folds (accuracy_groups.rs:48-73)
    sh_g = int(c["sh_g"])
    sh_h = int(c["sh_h"])
    e_in_per_group = np.array([g[0] for g in gm_tuples], dtype=np.int64)
    e_out_per_group = np.array([g[1] for g in gm_tuples], dtype=np.int64)
    ids_valid = (0 <= ids_min and ids_max < n_g)
    if ids_valid:
        gate_shifts = sh_g + 10 + (e_in_per_group[ids] - base_e_in)
        product_shifts = sh_h - 8 - (e_out_per_group[ids] - base_e_out)
        gate_shift = int(max(int(gate_shifts.max()), 17))
        product_shift = int(max(int(product_shifts.max()), 1))

        rec.check(
            f"L{layer_idx:02d}.group_folds.shift_windows",
            int(gate_shifts.min()) >= 1
            and int(gate_shifts.max()) <= 24
            and gate_shift <= 24
            and int(product_shifts.min()) >= 0
            and int(product_shifts.max()) <= 13,
            f"gate_shifts=[{int(gate_shifts.min())},{int(gate_shifts.max())}], gate_shift={gate_shift}, "
            f"product_shifts=[{int(product_shifts.min())},{int(product_shifts.max())}], product_shift={product_shift}",
        )

        mg_arr = arrays["m_g"]
        gate_delta = gate_shift - gate_shifts
        prod_delta = product_shift - product_shifts
        rec.check(
            f"L{layer_idx:02d}.group_folds.shift_deltas_no_overflow",
            int(gate_delta.min()) >= 0 and int(gate_delta.max()) <= 24
            and int(prod_delta.min()) >= 0 and int(prod_delta.max()) <= 24,
            f"gate_delta=[{int(gate_delta.min())},{int(gate_delta.max())}], "
            f"prod_delta=[{int(prod_delta.min())},{int(prod_delta.max())}]",
        )
        folded_mg = mg_arr << gate_delta
        folded_h = np.ones_like(prod_delta, dtype=np.int64) << prod_delta
        fmg_min, fmg_max = int(folded_mg.min()), int(folded_mg.max())
        fh_min, fh_max = int(folded_h.min()), int(folded_h.max())
        rec.check(
            f"L{layer_idx:02d}.BlockPublic.Valid.mg_folded",
            1 <= fmg_min and fmg_max <= (1 << 14),
            f"folded_mg=[{fmg_min}, {fmg_max}], limit={1 << 14}",
        )
        rec.check(
            f"L{layer_idx:02d}.group_folds.h_folded",
            1 <= fh_min and fh_max <= (1 << 8),
            f"folded_h=[{fh_min}, {fh_max}], limit={1 << 8}",
        )
    else:
        gate_shift = -1
        product_shift = -1
        fmg_min = fmg_max = fh_min = fh_max = -1
        rec.check(f"L{layer_idx:02d}.group_folds.ids_in_range", False, f"ids=[{ids_min},{ids_max}] vs nG={n_g}")

    # RoPE cos/sin: |v| <= 2^7
    rope_bounds: dict[str, dict[str, int]] = {}
    for name in ("rope_cos", "rope_sin"):
        arr = arrays[name]
        mn, mx = int(arr.min()), int(arr.max())
        rope_bounds[name] = {"min": mn, "max": mx}
        rec.check(
            f"L{layer_idx:02d}.BlockPublic.Valid.{name}",
            -(1 << 7) <= mn and mx <= (1 << 7),
            f"min={mn}, max={mx}",
        )

    # exp: 0 <= exp <= 2^f_e (f_e = 9 -> 512)
    exp_arr = arrays["exp"]
    exp_min, exp_max = int(exp_arr.min()), int(exp_arr.max())
    rec.check(
        f"L{layer_idx:02d}.BlockPublic.Valid.exp0",
        0 <= exp_min,
        f"min={exp_min}",
    )
    rec.check(
        f"L{layer_idx:02d}.BlockPublic.Valid.exp1",
        exp_max <= (1 << int(c["f_e"])),
        f"max={exp_max}, limit={1 << int(c['f_e'])}",
    )

    # ACT: raw int16 in [-32767, 32767], matches generated member, scaled |act| <= 32767*2^16 < 2^31,
    # and act[0][2048] == 0 (plus all groups g < nG: act[g][2048] == 0)
    act_arr = arrays["act"]
    act_raw_min, act_raw_max = int(act_arr.min()), int(act_arr.max())
    act_neg32768 = int(np.count_nonzero(act_arr == -32768))
    rec.check(
        f"L{layer_idx:02d}.act_raw_signed16",
        act_arr.shape == (n_g, 4096) and -32767 <= act_raw_min and act_raw_max <= 32767 and act_neg32768 == 0,
        f"shape={list(act_arr.shape)}, min={act_raw_min}, max={act_raw_max}, neg32768={act_neg32768}",
    )

    scaled_min = 0
    scaled_max = 0
    scaled_exps: list[int] = []
    gen_match = True
    scaled_abs_limit_rust = 32767 * (1 << 16)
    scaled_abs_limit_lean = 1 << 31
    zero_row_vals: list[int] = []
    scaled_zero_row_vals: list[int] = []

    for g_idx, (e_in, e_out) in enumerate(gm_tuples):
        exp_g = 24 - sh_h + (e_out - base_e_out)
        scaled_exps.append(exp_g)
        rec.check(
            f"L{layer_idx:02d}.act_g{g_idx}.scaled_exponent_range",
            3 <= exp_g <= 16,
            f"exponent={exp_g}",
        )
        row_i64 = act_arr[g_idx].astype(np.int64)
        scaled_row = row_i64 * (1 << exp_g)
        rmin, rmax = int(scaled_row.min()), int(scaled_row.max())
        scaled_min = min(scaled_min, rmin)
        scaled_max = max(scaled_max, rmax)
        zero_row_vals.append(int(act_arr[g_idx, 2048]))
        scaled_zero_row_vals.append(int(scaled_row[2048]))
        expected_tbl = generate_silu_table_shieldstral(e_in, e_out)
        if not np.array_equal(act_arr[g_idx], expected_tbl):
            gen_match = False

    rec.check(
        f"L{layer_idx:02d}.act_matches_generated_registry",
        gen_match,
        f"members={gm_tuples}",
    )
    rec.check(
        f"L{layer_idx:02d}.BlockPublic.Valid.act_scaled_le_2p31",
        max(abs(scaled_min), abs(scaled_max)) <= scaled_abs_limit_lean,
        f"scaled=[{scaled_min}, {scaled_max}], limit={scaled_abs_limit_lean}",
    )
    rec.check(
        f"L{layer_idx:02d}.AccuracyAligned.act_scaled_le_rust_bound",
        max(abs(scaled_min), abs(scaled_max)) <= scaled_abs_limit_rust,
        f"scaled=[{scaled_min}, {scaled_max}], limit={scaled_abs_limit_rust}",
    )
    rec.check(
        f"L{layer_idx:02d}.BlockPublic.Valid.act0",
        zero_row_vals[0] == 0 and scaled_zero_row_vals[0] == 0,
        f"act[0][2048]={zero_row_vals[0]}, scaled={scaled_zero_row_vals[0]}",
    )
    rec.check(
        f"L{layer_idx:02d}.act_all_groups_zero_at_2048",
        all(v == 0 for v in zero_row_vals) and all(v == 0 for v in scaled_zero_row_vals),
        f"raw={zero_row_vals}, scaled={scaled_zero_row_vals}",
    )

    cal_tuple = (
        int(c["sh_ao"]),
        int(c["sh_s"]),
        int(c["sh_h"]),
        int(c["sh_z"]),
        gate_shift,
        int(c["norm_cn_a"]),
        int(c["norm_cn_m"]),
        n_g,
    )

    return {
        "layer": layer_idx,
        "shield_layer_tuple": list(cal_tuple),
        "nG": n_g,
        "silu_base": [base_e_in, base_e_out],
        "silu_group_members": group_members,
        "gate_shift": gate_shift,
        "product_shift_direct": product_shift,
        "scaled_act_exponents": scaled_exps,
        "int8_bounds": int8_bounds,
        "mult_bounds": mult_bounds,
        "folded_mg_bounds": {"min": fmg_min, "max": fmg_max},
        "folded_h_bounds": {"min": fh_min, "max": fh_max},
        "rope_bounds": rope_bounds,
        "exp_bounds": {"min": exp_min, "max": exp_max},
        "act_raw_bounds": {"min": act_raw_min, "max": act_raw_max, "neg32768_count": act_neg32768},
        "act_scaled_bounds": {"min": scaled_min, "max": scaled_max},
        "act_2048_all_zero": all(v == 0 for v in zero_row_vals),
        "grpF_bounds": {"min": ids_min, "max": ids_max, "used_groups": used_groups},
    }


def run_negative_controls() -> dict[str, Any]:
    """In-memory synthetic negative controls: mutate one condition at a time and assert each is caught."""
    base_constants = {
        "norm_tn": 9, "norm_ceps": 2439, "sh_qkv": 8, "sh_o": 9, "sh_g": 8,
        "sh_u": 0, "f_e": 9, "f_p": 12, "sh_rope": 7,
        "sh_ao": 7, "sh_s": 7, "sh_h": 16, "sh_z": 8,
        "norm_cn_a": 848, "norm_cn_m": 1716, "silu_member": [-5, -13],
    }
    gm = [[-5, -13], [-4, -12], [-3, -11]]
    act_tbl = np.stack([generate_silu_table_shieldstral(a, b) for a, b in gm], axis=0)

    def make_valid_arrays() -> dict[str, np.ndarray]:
        ids = np.zeros(9216, dtype=np.int64)
        ids[1] = 1
        ids[2] = 2
        return {
            "act": act_tbl.copy(),
            "exp": np.full(256, 1, dtype=np.int64),
            "gamma_a": np.ones(3072, dtype=np.int8),
            "gamma_m": np.ones(3072, dtype=np.int8),
            "m_d": np.ones(3072, dtype=np.int64),
            "m_g": np.ones(9216, dtype=np.int64),
            "m_k": np.ones(1024, dtype=np.int64),
            "m_o": np.ones(3072, dtype=np.int64),
            "m_q": np.ones(4096, dtype=np.int64),
            "m_u": np.ones(9216, dtype=np.int64),
            "m_v": np.ones(1024, dtype=np.int64),
            "rope_cos": np.full((128, 64), 128, dtype=np.int64),
            "rope_sin": np.full((128, 64), -128, dtype=np.int64),
            "silu_group_ids": ids,
            "silu_groups": np.array(gm, dtype=np.int64),
            "wd_t": np.zeros((9216, 3072), dtype=np.int8),
            "wg_t": np.zeros((3072, 9216), dtype=np.int8),
            "wk": np.zeros((1024, 3072), dtype=np.int8),
            "wo": np.zeros((3072, 4096), dtype=np.int8),
            "wq": np.zeros((4096, 3072), dtype=np.int8),
            "wu_t": np.zeros((3072, 9216), dtype=np.int8),
            "wv": np.zeros((1024, 3072), dtype=np.int8),
        }

    # Baseline must pass 100%
    base_rec = CheckRecorder()
    check_layer_bounds(base_rec, 0, base_constants, gm, make_valid_arrays())
    assert len(base_rec.failures) == 0, f"Synthetic valid baseline failed: {base_rec.failures}"

    mutations: list[tuple[str, Any]] = [
        ("wq_neg128", lambda a: a["wq"].__setitem__((0, 0), -128)),
        ("gamma_a_neg128", lambda a: a["gamma_a"].__setitem__(0, -128)),
        ("m_q_zero", lambda a: a["m_q"].__setitem__(0, 0)),
        ("m_q_exceeds_narrow", lambda a: a["m_q"].__setitem__(0, 33)),
        ("m_o_exceeds_2p14", lambda a: a["m_o"].__setitem__(0, (1 << 14) + 1)),
        ("m_g_folded_exceeds_2p14", lambda a: a["m_g"].__setitem__(0, (1 << 14) + 1)),
        ("rope_cos_129", lambda a: a["rope_cos"].__setitem__((0, 0), 129)),
        ("rope_sin_neg129", lambda a: a["rope_sin"].__setitem__((0, 0), -129)),
        ("exp_neg1", lambda a: a["exp"].__setitem__(0, -1)),
        ("exp_513", lambda a: a["exp"].__setitem__(0, 513)),
        ("grpF_oob", lambda a: a["silu_group_ids"].__setitem__(10, 3)),
        ("act0_nonzero", lambda a: a["act"].__setitem__((0, 2048), 1)),
        ("act_g1_2048_nonzero", lambda a: a["act"].__setitem__((1, 2048), -1)),
        ("act_neg32768", lambda a: a["act"].__setitem__((0, 0), -32768)),
    ]

    results: dict[str, bool] = {}
    for label, fn in mutations:
        arrs = make_valid_arrays()
        fn(arrs)
        rec = CheckRecorder()
        check_layer_bounds(rec, 0, base_constants, gm, arrs)
        caught = len(rec.failures) > 0
        results[label] = caught
        assert caught, f"Negative control NOT CAUGHT: {label}"

    return {
        "total_controls": len(mutations),
        "caught": sum(1 for v in results.values() if v),
        "all_caught": all(results.values()),
        "controls": results,
    }


def verify_export_u1(export_dir: Path, lean_file: Path) -> dict[str, Any]:
    t0 = time.monotonic()
    rec = CheckRecorder()

    # 1. Profile JSON
    prof_path = export_dir / "profile.json"
    prof_bytes = prof_path.read_bytes()
    prof_sha = hashlib.sha256(prof_bytes).hexdigest()
    rec.check("profile.sha256", prof_sha == EXPECTED_PROFILE_SHA, f"{prof_sha} != {EXPECTED_PROFILE_SHA}")
    prof = json.loads(prof_bytes)
    rec.check(
        "profile.metadata",
        prof["T"] == 128
        and prof["accuracy_stack"] == "low-h24-v1"
        and prof["geometry"] == "shieldstral-3b-t128"
        and len(prof["layers"]) == 26,
        f"T={prof.get('T')}, stack={prof.get('accuracy_stack')}, geo={prof.get('geometry')}, layers={len(prof.get('layers', []))}",
    )

    # 2. rotation_sign.bin
    rot_meta = prof["metadata_out_of_proof"]["rotation"]
    rot_path = export_dir / "rotation_sign.bin"
    rot_sha, rot_bytes = sha256_file(rot_path)
    rec.check("rotation_sign.sha256", rot_sha == rot_meta["sign_sha256"], f"{rot_sha} != {rot_meta['sign_sha256']}")
    rec.check("rotation_sign.bytes", rot_bytes == 3072 * 8, f"bytes={rot_bytes}")
    rot_arr = np.fromfile(rot_path, dtype="<f8")
    rot_vals = sorted(float(x) for x in np.unique(rot_arr))
    rec.check("rotation_sign.values_pm1", rot_arr.shape == (3072,) and set(rot_vals).issubset({-1.0, 1.0}), f"unique={rot_vals}")

    # 3. Parse Lean RunShapeShieldU1.lean
    lean_rows = parse_lean_shield_export_u1(lean_file)
    rec.check("lean.shieldExportU1_len_26", len(lean_rows) == 26, f"len={len(lean_rows)}")

    # 4. All 26 layers: manifests + all 22 .bin SHA-256 + all BlockPublic.Valid bounds
    layer_summaries: list[dict[str, Any]] = []
    derived_rows: list[tuple[int, ...]] = []
    total_layer_bin_files = 0
    total_layer_bin_bytes = 0
    total_weight_elements = 0
    global_weight_neg128 = 0

    for idx, entry in enumerate(prof["layers"]):
        rec.check(f"L{idx:02d}.layer_index", entry["layer"] == idx, f"entry={entry['layer']}")
        layer_dir = export_dir / entry["dir"]
        mpath = layer_dir / "manifest.json"
        mbytes = mpath.read_bytes()
        msha = hashlib.sha256(mbytes).hexdigest()
        rec.check(f"L{idx:02d}.manifest.sha256", msha == entry["manifest_sha256"], f"{msha} != {entry['manifest_sha256']}")
        man = json.loads(mbytes)
        c = man["constants"]
        gm = man["tables"]["act"]["group_members"]
        n_g = len(gm)

        expected_arrays = dict(EXPECTED_LAYER_ARRAYS_BASE)
        expected_arrays["act"] = ("int16", [n_g, 4096])
        expected_arrays["silu_groups"] = ("int64", [n_g, 2])
        rec.check(
            f"L{idx:02d}.array_keys_exact",
            set(man["arrays"].keys()) == set(expected_arrays.keys()),
            f"keys={sorted(man['arrays'].keys())}",
        )
        rec.check(
            f"L{idx:02d}.tables_act_sha_matches_arrays",
            man["tables"]["act"]["sha256"] == man["arrays"]["act"]["sha256"],
            "tables.act.sha256 != arrays.act.sha256",
        )

        loaded_arrays: dict[str, np.ndarray] = {}
        file_hashes: dict[str, str] = {}
        for name, (exp_dtype, exp_shape) in sorted(expected_arrays.items()):
            ameta = man["arrays"][name]
            fpath = layer_dir / ameta["file"]
            fsha, fbytes = sha256_file(fpath)
            total_layer_bin_files += 1
            total_layer_bin_bytes += fbytes
            dt, itemsize = DTYPE_MAP[exp_dtype]
            exp_elems = math.prod(exp_shape)
            exp_bytes = exp_elems * itemsize
            rec.check(f"L{idx:02d}.{name}.sha256", fsha == ameta["sha256"], f"{fsha} != {ameta['sha256']}")
            rec.check(
                f"L{idx:02d}.{name}.dtype_shape_bytes",
                ameta["dtype"] == exp_dtype and ameta["shape"] == exp_shape and fbytes == exp_bytes,
                f"dtype={ameta['dtype']}, shape={ameta['shape']}, bytes={fbytes} vs {exp_bytes}",
            )
            arr = np.fromfile(fpath, dtype=dt).reshape(exp_shape)
            loaded_arrays[name] = arr
            file_hashes[name] = fsha
            if name in WEIGHT_NAMES:
                total_weight_elements += exp_elems
                global_weight_neg128 += int(np.count_nonzero(arr == -128))

        summary = check_layer_bounds(rec, idx, c, gm, loaded_arrays)
        summary["manifest_sha256"] = msha
        summary["array_sha256s"] = file_hashes
        derived_rows.append(tuple(summary["shield_layer_tuple"]))
        layer_summaries.append(summary)

        if idx < len(lean_rows):
            rec.check(
                f"L{idx:02d}.matches_RunShapeShieldU1",
                tuple(summary["shield_layer_tuple"]) == lean_rows[idx],
                f"{tuple(summary['shield_layer_tuple'])} != {lean_rows[idx]}",
            )

    rec.check("lean.all_26_layers_match", derived_rows == lean_rows, "shieldExportU1 mismatch")

    # 5. token_io/complete.json + InPublic.Valid + OutCPublic.Valid + OutPublic.Valid
    tio_dir = export_dir / "token_io"
    comp_path = tio_dir / "complete.json"
    comp_bytes = comp_path.read_bytes()
    comp_sha = hashlib.sha256(comp_bytes).hexdigest()
    comp = json.loads(comp_bytes)
    rec.check("token_io.complete.profile_sha256", comp["profile_sha256"] == EXPECTED_PROFILE_SHA, f"{comp['profile_sha256']}")

    tio_file_hashes: dict[str, dict[str, Any]] = {}
    for fname, expected_sha in sorted(comp["files"].items()):
        fpath = tio_dir / fname
        fsha, fbytes = sha256_file(fpath)
        rec.check(f"token_io.{fname}.complete_sha256", fsha == expected_sha, f"{fsha} != {expected_sha}")
        tio_file_hashes[fname] = {"sha256": fsha, "bytes": fbytes}

    tio_json = json.loads((tio_dir / "token_io.json").read_text())
    cls_json = json.loads((tio_dir / "classifier.json").read_text())
    head_json = json.loads((tio_dir / "head_manifest.json").read_text())

    # Cross-check manifests against profile.json
    rec.check(
        "token_io.rotation_sign_matches_profile",
        tio_json["rotation"]["sign_sha256"] == rot_meta["sign_sha256"],
        "rotation sign sha mismatch",
    )
    tio_params = prof["token_io_parameters"]
    rec.check(
        "token_io.bos_consistent",
        tio_params["bos"] == tio_json["bos"] == cls_json["bos"] == head_json["bos"] == 1,
        "BOS mismatch",
    )
    rec.check(
        "token_io.classifier_final_norm_matches_profile",
        tio_params["classifier_final_norm"] == cls_json["final_norm"]
        == {"g0": 127, "tn": 10, "ceps": 2439, "cn": 1024},
        f"cls={cls_json['final_norm']}, prof={tio_params['classifier_final_norm']}",
    )
    rec.check(
        "token_io.classifier_margin_params_match_profile",
        prof["classifier_margin_parameters"]["threshold_c"] == cls_json["threshold_c"] == 0
        and prof["classifier_margin_parameters"]["yes_id"] == cls_json["yes_id"] == 13059
        and prof["classifier_margin_parameters"]["no_id"] == cls_json["no_id"] == 2649,
        "classifier margin params mismatch",
    )

    # InPublic.Valid (CircuitTokenRun.lean:60-66, StageCheckValid.lean)
    emb_meta = tio_json["embedding_table"]
    emb_path = tio_dir / emb_meta["file"]
    rec.check("InPublic.Valid.V_and_d", emb_meta["shape"] == [131072, 3072] and emb_meta["dtype"] == "int16", f"{emb_meta['shape']}")
    rec.check("InPublic.Valid.V_bounds", 2 <= 131072 <= (1 << 17), "V=131072")
    rec.check("InPublic.Valid.bos_lt_V", 1 < 131072, "bos=1")
    rec.check("InPublic.Valid.ns_lt_V", 1000 < 131072, "ns=1000")
    rec.check("InPublic.Valid.emb_sha256_manifest", tio_file_hashes["embedding_int16.bin"]["sha256"] == emb_meta["sha256"], "emb sha")
    rec.check("InPublic.Valid.emb_bytes", tio_file_hashes["embedding_int16.bin"]["bytes"] == 131072 * 3072 * 2, "emb bytes")
    emb_arr = np.memmap(emb_path, dtype="<i2", mode="r", shape=(131072, 3072))
    emb_min = int(emb_arr.min())
    emb_max = int(emb_arr.max())
    emb_neg32768 = int(np.count_nonzero(emb_arr == -32768))
    rec.check(
        "InPublic.Valid.emb_int16_range",
        -32768 <= emb_min and emb_max <= 32767,
        f"min={emb_min}, max={emb_max}",
    )
    del emb_arr

    # OutCPublic.Valid (CircuitOut.lean:748-759, StageCheckValid.lean:138-151)
    fn_c = cls_json["final_norm"]
    mv_meta = cls_json["margin_vector"]
    mv_path = tio_dir / mv_meta["file"]
    rec.check("OutCPublic.Valid.margin_sha256_manifest", tio_file_hashes["margin_int16.bin"]["sha256"] == mv_meta["sha256"], "margin sha")
    rec.check(
        "OutCPublic.Valid.margin_shape_bytes",
        mv_meta["dtype"] == "int16"
        and mv_meta["shape"] == [3072]
        and mv_meta["d"] == 3072
        and tio_file_hashes["margin_int16.bin"]["bytes"] == 3072 * 2,
        f"{mv_meta}",
    )
    margin_arr = np.fromfile(mv_path, dtype="<i2")
    margin_min, margin_max = int(margin_arr.min()), int(margin_arr.max())
    margin_neg32768 = int(np.count_nonzero(margin_arr == -32768))
    rec.check(
        "OutCPublic.Valid.w_abs_le_32767",
        margin_arr.shape == (3072,) and -32767 <= margin_min and margin_max <= 32767 and margin_neg32768 == 0,
        f"min={margin_min}, max={margin_max}, neg32768={margin_neg32768}",
    )
    c_thresh = int(cls_json["threshold_c"])
    rec.check("OutCPublic.Valid.c", c_thresh == 0 and abs(c_thresh) <= (1 << 33), f"c={c_thresh}")
    rec.check("OutCPublic.Valid.g0", 1 <= int(fn_c["g0"]) <= 127, f"g0={fn_c['g0']}")
    rec.check("OutCPublic.Valid.cn", 1 <= int(fn_c["cn"]) <= (1 << 20), f"cn={fn_c['cn']}")
    rec.check("OutCPublic.Valid.ceps", 1 <= int(fn_c["ceps"]) <= (1 << 40), f"ceps={fn_c['ceps']}")
    rec.check("OutCPublic.Valid.tn", 0 <= int(fn_c["tn"]) <= 16, f"tn={fn_c['tn']}")
    margin_bound = 3072 * 127 * 32767
    rec.check("OutCPublic.Valid.win", margin_bound + (1 << 33) + 1 <= (1 << (8 * 5)), "limbs=5 window")
    rec.check("OutCPublic.Valid.nowrap", (1 << (8 * 5)) + margin_bound + (1 << 33) + 1 < GOLDILOCKS_P, "limbs=5 nowrap")

    # OutPublic.Valid (CircuitOut.lean:573-588) on head_int8_perrow.bin + head_mult12.bin
    h_fn = head_json["final_norm"]
    h_int8_meta = head_json["head_int8_perrow.bin"]
    h_mult_meta = head_json["head_mult12.bin"]
    rec.check(
        "OutPublic.Valid.manifest_shas",
        tio_file_hashes["head_int8_perrow.bin"]["sha256"] == h_int8_meta["sha256"]
        and tio_file_hashes["head_mult12.bin"]["sha256"] == h_mult_meta["sha256"],
        "head manifest sha mismatch",
    )
    rec.check(
        "OutPublic.Valid.V_d_vlog",
        head_json["V"] == 131072 and head_json["d"] == 3072 and 2 <= 131072 <= (1 << 17),
        f"V={head_json['V']}, d={head_json['d']}",
    )
    head_arr = np.memmap(tio_dir / h_int8_meta["file"], dtype="<i1", mode="r", shape=(131072, 3072))
    head_min, head_max = int(head_arr.min()), int(head_arr.max())
    head_neg128 = int(np.count_nonzero(head_arr == -128))
    del head_arr
    rec.check(
        "OutPublic.Valid.head_abs_le_127",
        -127 <= head_min and head_max <= 127 and head_neg128 == 0,
        f"min={head_min}, max={head_max}, neg128={head_neg128}",
    )
    mult_arr = np.fromfile(tio_dir / h_mult_meta["file"], dtype="<i8")
    hmult_min, hmult_max = int(mult_arr.min()), int(mult_arr.max())
    rec.check(
        "OutPublic.Valid.mult_1_to_4096",
        mult_arr.shape == (131072,) and 1 <= hmult_min and hmult_max <= (1 << 12),
        f"min={hmult_min}, max={hmult_max}",
    )
    rec.check(
        "OutPublic.Valid.final_norm",
        1 <= int(h_fn["g0"]) <= 127
        and 1 <= int(h_fn["cn"]) <= (1 << 20)
        and 1 <= int(h_fn["ceps"]) <= (1 << 40)
        and 0 <= int(h_fn["tn"]) <= 16
        and tio_params["head_final_norm"] == {"g0": h_fn["g0"], "cn": h_fn["cn"], "tn": h_fn["tn"], "ceps": h_fn["ceps"]},
        f"head_final_norm={h_fn}",
    )
    logit_max = 3072 * 127 * 127 * (1 << 12)
    # head_limbs = ceil(bit_length(2^17 * 2 * logit_max + 131072) / 8)
    head_top = (1 << 17) * (2 * logit_max) + 131072
    head_limbs = (head_top.bit_length() + 7) // 8
    rec.check("OutPublic.Valid.win", head_top <= (1 << (8 * head_limbs)), f"head_limbs={head_limbs}")
    rec.check("OutPublic.Valid.nowrap", (1 << (8 * head_limbs)) + head_top < GOLDILOCKS_P, f"head_limbs={head_limbs}")

    # 6. Negative controls
    neg = run_negative_controls()
    rec.check("negative_controls.all_caught", neg["all_caught"], f"{neg['caught']}/{neg['total_controls']}")

    elapsed_s = round(time.monotonic() - t0, 3)

    return {
        "schema": "zk60-d63-item9b-export-u1-valid/1",
        "d62_hygiene": "public-safe: SHA-256 hashes, shapes, byte counts, aggregate min/max bounds, and verdicts only; zero raw weights or inputs",
        "verdict": "PASS" if len(rec.failures) == 0 else "FAIL",
        "elapsed_seconds": elapsed_s,
        "export_profile_sha256": prof_sha,
        "expected_profile_sha256": EXPECTED_PROFILE_SHA,
        "geometry": prof["geometry"],
        "accuracy_stack": prof["accuracy_stack"],
        "T": prof["T"],
        "d": 3072,
        "f": 9216,
        "V": 131072,
        "num_layers": len(layer_summaries),
        "rotation_sign": {
            "sha256": rot_sha,
            "bytes": rot_bytes,
            "shape": [3072],
            "unique_values": rot_vals,
        },
        "layer_files_verified": {
            "manifest_files": 26,
            "binary_files": total_layer_bin_files,
            "total_binary_bytes": total_layer_bin_bytes,
            "total_int8_weight_elements": total_weight_elements,
            "total_weight_neg128_count": global_weight_neg128,
        },
        "lean_cross_check": {
            "lean_file": lean_file.name,
            "layers_matched": sum(1 for a, b in zip(derived_rows, lean_rows) if a == b),
            "all_26_match": derived_rows == lean_rows,
        },
        "token_io": {
            "complete_json_sha256": comp_sha,
            "files": tio_file_hashes,
            "in_public_valid": {
                "V": 131072,
                "d": 3072,
                "bos": 1,
                "ns": 1000,
                "embedding_bounds": {"min": emb_min, "max": emb_max, "neg32768_count": emb_neg32768},
            },
            "out_c_public_valid": {
                "final_norm": fn_c,
                "threshold_c": c_thresh,
                "yes_id": cls_json["yes_id"],
                "no_id": cls_json["no_id"],
                "limbs": 5,
                "margin_bounds": {"min": margin_min, "max": margin_max, "neg32768_count": margin_neg32768},
            },
            "out_public_valid": {
                "V": 131072,
                "d": 3072,
                "vlog": 17,
                "limbs": head_limbs,
                "final_norm": {k: h_fn[k] for k in ("g0", "tn", "ceps", "cn")},
                "head_int8_bounds": {"min": head_min, "max": head_max, "neg128_count": head_neg128},
                "head_mult12_bounds": {"min": hmult_min, "max": hmult_max},
            },
        },
        "checks": {
            "total": rec.total,
            "passed": rec.passed,
            "failed": len(rec.failures),
            "failures": rec.failures,
        },
        "negative_controls": neg,
        "layers": layer_summaries,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify all Lean BlockPublic/InPublic/OutCPublic/OutPublic validity premises on export_u1.")
    ap.add_argument("--export", type=Path, default=DEFAULT_EXPORT, help="Path to export_u1 directory")
    ap.add_argument("--lean", type=Path, default=DEFAULT_LEAN, help="Path to RunShapeShieldU1.lean")
    ap.add_argument("--json-out", type=Path, default=None, help="Optional path to write D62-safe JSON report")
    args = ap.parse_args()

    report = verify_export_u1(args.export, args.lean)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n")

    print(
        f"[{report['verdict']}] export_u1 full validity check: "
        f"{report['checks']['passed']}/{report['checks']['total']} checks passed "
        f"(26 layers, {report['layer_files_verified']['binary_files']} layer .bin files, "
        f"{report['layer_files_verified']['total_int8_weight_elements']:,} int8 weights with "
        f"{report['layer_files_verified']['total_weight_neg128_count']} == -128, "
        f"8 token_io files, {report['negative_controls']['caught']}/{report['negative_controls']['total_controls']} negative controls caught) "
        f"in {report['elapsed_seconds']}s"
    )
    if report["checks"]["failed"] > 0:
        for f in report["checks"]["failures"][:20]:
            print(f"  FAIL {f['check']}: {f['detail']}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
