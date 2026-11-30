#!/usr/bin/env python3
"""D63 Item (9c) Part 2: Independent Python mirror of Lean's exact integer model
(`CircuitBlock.lean`, `ModelInt.lean`, `ModelOut.lean`, `CircuitTokenRun.lean`,
`CircuitOut.lean`, `RunShapeShieldU1.lean`) verified value-for-value against Rust's
actual `export_u1` 26-layer witness builder (`stage_in_c::honest_inputs`,
`witness::build_for_block`, `stage_out_c::out_values`) on 2 deterministic synthetic prompts.

Lean line citations for every stage mirrored here:
  - Stage IN-C (`inSpec`, `embedL`):
      formal/ZK60Formal/CircuitTokenRun.lean:92-95
      formal/ZK60Formal/ModelOut.lean:90-95
      formal/ZK60Formal/StageCheckValid.lean:40-99
  - Requantization (`requant`, `requantIn`, `rq`):
      formal/ZK60Formal/ModelInt.lean:35-42
      formal/ZK60Formal/CircuitStage.lean:75
  - Residual (`residual`, `x1Spec`, `x2Spec`):
      formal/ZK60Formal/ModelInt.lean:51-52
      formal/ZK60Formal/CircuitBlock.lean:286, 306
  - RMSNorm (`isqrtWitness`, `inIsqrtWindow`, `normElem`, `normRow`, `normA`, `normM`):
      formal/ZK60Formal/ModelInt.lean:57-85
      formal/ZK60Formal/CircuitBlock.lean:242-243, 288-289
  - Q/K/V projections (`qSpec`, `kSpec`, `vSpec`):
      formal/ZK60Formal/CircuitBlock.lean:249-254
  - RoPE (`flipQ`, `flipK`, `ropeQ`, `ropeK`, `qrSpec`, `krSpec`, `ropeSgn`):
      formal/ZK60Formal/CircuitBlock.lean:257-268
      formal/ZK60Formal/CircuitRopeAct.lean:53-81
  - Scores (`sSpec`):
      formal/ZK60Formal/CircuitBlock.lean:271-272
  - Softmax (`maskScore`, `softmaxRow`, `smSpec`):
      formal/ZK60Formal/ModelInt.lean:90-121
      formal/ZK60Formal/CircuitBlock.lean:275-277
  - PV & Output projection (`oSpec`, `aoSpec`):
      formal/ZK60Formal/CircuitBlock.lean:280-284
  - Gate + scaled ACT + Up + 24-bit SiLU Product + Down (`gSpec`, `actOf`, `uSpec`, `hSpec`, `zSpec`):
      formal/ZK60Formal/CircuitBlock.lean:291-304
  - Block composition (`blockSpec`):
      formal/ZK60Formal/CircuitBlock.lean:309-326
  - Stage OUT-C (`fnormElem`, `fnormRowL`, `marginL`, `verdictOf`, `outCSpec`):
      formal/ZK60Formal/ModelOut.lean:34-55, 80-83
      formal/ZK60Formal/CircuitOut.lean:762-767
  - export_u1 calibrations (`shieldExportU1`, `shieldCal`):
      formal/ZK60Formal/RunShapeShieldU1.lean:48-74
      formal/ZK60Formal/RunShapeShield.lean:89-117

D62 Public Repo Hygiene:
  Emits ONLY SHA-256 digests, mismatch counts, margins, verdicts, layout counts, and
  deterministic synthetic test token IDs. Never writes raw weights or activations.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

DEFAULT_EXPORT = Path(os.environ.get("ZK60_EXPORT_U1", str(Path.home() / "zk60-artifacts/a29-uniform-calibration/export_u1")))

# StageCheckValid.lean:40-63 (registered Shieldstral category policies)
HEAD_IDS = [
    1, 17, 1074, 45463, 5627, 1278, 23762, 37005, 1278, 13795, 4057, 1408, 1278, 27356, 1321,
    1278, 83779, 5662, 1046, 13708, 1455, 1278, 4832, 1710, 2342, 1402, 1429, 13059, 1034, 1505,
    1429, 2649, 3871, 18, 3, 1060, 1785, 8166, 72067, 3213, 1584, 1261, 12216, 11673, 2412, 1046,
    63882, 1261, 21680, 27710, 13472, 1338, 1060, 7087, 72067, 20525, 1593, 4701,
]
TAIL_IDS = [2634, 1060, 16060, 72067, 1766, 4019, 1093]
SUFFIX_IDS = [4]
POLICY_QUERIES = {
    "shieldstral-1.0-3b-moderate-sexual/1": [4231, 10703, 70351, 1505, 61522, 14960, 4318],
    "shieldstral-1.0-3b-moderate-violence/1": [17767, 47223, 16988, 1505, 17438, 8137, 16988],
    "shieldstral-1.0-3b-moderate-hate/1": [4231, 31483, 16181, 27491, 1261, 8949, 3204, 1044, 1505, 84083, 1505, 7357, 19447],
}
SHIELD_V = 131072
SHIELD_BOS = 1
SHIELD_NS = 1000
SHIELD_PAD = 11


def sha256_i16(arr: np.ndarray) -> str:
    a = np.ascontiguousarray(arr, dtype="<i2")
    return hashlib.sha256(a.tobytes()).hexdigest()


def exact_matmul_i64(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Exact integer matrix multiplication via float64 BLAS when max possible |sum| < 2^52.
    Every partial sum in any order is an exact IEEE-754 float64 integer (<= 2^44 << 2^53),
    so IEEE-754 guarantees zero rounding error; verified with a hard bound check and
    an explicit exact int64 spot-check test."""
    k = a.shape[-1]
    a_max = int(np.max(np.abs(a))) if a.size else 0
    b_max = int(np.max(np.abs(b))) if b.size else 0
    worst = k * a_max * b_max
    if worst >= (1 << 52):
        # Fallback to exact int64 loop if ever near float64 precision boundary.
        return a.astype(np.int64) @ b.astype(np.int64)
    res_f = a.astype(np.float64) @ b.astype(np.float64)
    # Assert exact integer values.
    assert np.all(res_f == np.trunc(res_f)), "non-integer result in exact_matmul_i64"
    return res_f.astype(np.int64)


def rq_lean(lo: int, hi: int, acc: np.ndarray, m: np.ndarray | int, s: int, site: str) -> np.ndarray:
    """Mirror of ModelInt.lean:35-42 (`requant`, `requantIn`) and CircuitStage.lean:75 (`rq`)."""
    assert 1 <= s <= 24
    acc_i64 = acc.astype(np.int64, copy=False)
    m_i64 = np.asarray(m, dtype=np.int64)
    half_pow = 1 << (s - 1)
    # Guard against int64 overflow before multiplying
    max_acc = int(np.max(np.abs(acc_i64))) if acc_i64.size else 0
    max_m = int(np.max(np.abs(m_i64))) if m_i64.size else 0
    assert max_acc * max_m + half_pow < (1 << 62), f"int64 overflow guard at {site}"
    n = acc_i64 * m_i64 + half_pow
    q = n >> s  # Arithmetic right shift == Euclidean floor division by 2^s
    r = n - (q << s)
    assert int(r.min()) >= 0 and int(r.max()) < (1 << s), f"remainder range at {site}"
    qmin, qmax = int(q.min()), int(q.max())
    if qmin < lo or qmax > hi:
        raise ValueError(f"Lean rq refusal at {site}: [{qmin}, {qmax}] outside [{lo}, {hi}]")
    return q


def residual_lean(x: np.ndarray, y: np.ndarray, site: str) -> np.ndarray:
    """Mirror of ModelInt.lean:51-52 (`residual`) and CircuitBlock.lean:286, 306."""
    out = x.astype(np.int64) + y.astype(np.int64)
    if int(out.min()) < -32768 or int(out.max()) > 32767:
        raise ValueError(f"Lean residual refusal at {site}")
    return out


def norm_block_lean(
    x: np.ndarray, gamma: np.ndarray, ceps: int, cn: int, tn: int, site: str
) -> np.ndarray:
    """Mirror of ModelInt.lean:57-85 (`isqrtWitness`, `normElem`, `normRow`)
    and CircuitBlock.lean:242-243, 288-289 (`normA`, `normM`)."""
    T, d = x.shape
    x64 = x.astype(np.int64, copy=False)
    g64 = gamma.astype(np.int64, copy=False)
    out = np.empty((T, d), dtype=np.int64)
    for t in range(T):
        row = x64[t]
        ss = ceps + int(np.sum(row * row, dtype=np.int64))
        assert ss >= 0, f"{site} t={t}: negative ss"
        d_isqrt = math.isqrt(ss)
        a1 = ss - d_isqrt * d_isqrt
        a2 = 2 * d_isqrt - a1
        if not (1 <= d_isqrt < (1 << 24) and 0 <= a1 < (1 << 24) and 0 <= a2 < (1 << 24)):
            raise ValueError(f"Lean norm isqrt window refusal at {site} t={t}: d={d_isqrt}, a1={a1}, a2={a2}")
        dv = d_isqrt << tn
        den = 2 * dv
        num = 2 * row * g64 * cn + dv
        q = np.floor_divide(num, den)
        r = num - q * den
        s = den - 1 - r
        assert int(r.min()) >= 0 and int(r.max()) < den
        if int(q.min()) < -32768 or int(q.max()) > 32767 or int(r.max()) >= (1 << 24) or int(s.max()) >= (1 << 24):
            raise ValueError(f"Lean normElem refusal at {site} t={t}")
        out[t] = q
    return out


def rope_lean(x: np.ndarray, cos: np.ndarray, sin: np.ndarray, heads: int, site: str) -> np.ndarray:
    """Mirror of CircuitBlock.lean:257-268 (`flipQ`, `flipK`, `ropeQ`, `ropeK`, `qrSpec`, `krSpec`)
    and CircuitRopeAct.lean:53-81 (`ropeSgn`, `rope_pair`)."""
    T = x.shape[0]
    half = cos.shape[1]
    assert x.shape == (T, heads * 2 * half)
    xr = x.reshape(T, heads, 2, half)
    a = xr[:, :, 0, :]  # first half (Bool.false -> ropeSgn = -1)
    b = xr[:, :, 1, :]  # second half (Bool.true -> ropeSgn = +1)
    c = cos[:, None, :]
    s = sin[:, None, :]
    out = np.empty_like(xr)
    out[:, :, 0, :] = c * a - s * b
    out[:, :, 1, :] = c * b + s * a
    return rq_lean(-32768, 32767, out.reshape(T, heads * 2 * half), 1, 7, site)


def softmax_lean(sc: np.ndarray, exp_tbl: np.ndarray, fp: int, wrho: int) -> np.ndarray:
    """Mirror of ModelInt.lean:90-121 (`maskScore`, `softmaxRow`) and CircuitBlock.lean:275-277 (`smSpec`)."""
    H, T, T2 = sc.shape
    assert T == T2
    pr = np.zeros((H, T, T), dtype=np.int64)
    wrho_lim = 1 << wrho
    for h in range(H):
        for t in range(T):
            row = sc[h, t]
            live = row[: t + 1]
            best = int(live.max())
            # Masked row: j <= t keeps sc[h, t, j], j > t uses MASK_SCORE = -127
            deltas_live = best - live
            assert int(deltas_live.min()) >= 0 and int(deltas_live.max()) < 256
            e_live = exp_tbl[deltas_live]
            total = int(e_live.sum())
            if total <= 0:
                raise ValueError(f"Lean softmax refusal: total={total} at h={h}, t={t}")
            # Also verify masked future delta = best - (-127) in [0, 256)
            if t + 1 < T:
                delta_masked = best - (-127)
                if not (0 <= delta_masked < 256):
                    raise ValueError(f"Lean softmax refusal: masked delta={delta_masked}")
            nums = e_live << fp
            p_live = nums // total
            sr_live = nums % total
            sg_live = total - 1 - sr_live
            if int(sg_live.max()) >= wrho_lim or (total - 1) >= wrho_lim:
                raise ValueError(f"Lean softmax sg window refusal at h={h}, t={t}")
            pr[h, t, : t + 1] = p_live
    return pr


def stage_in_c_lean(
    policy_id: str,
    content_ids: list[int],
    tokens: list[int],
    emb_mmap: np.ndarray,
) -> np.ndarray:
    """Mirror of CircuitTokenRun.lean:92-95 (`inSpec`), ModelOut.lean:90-95 (`embedL`),
    and StageCheckValid.lean:69-99 (`kapOf`, `isTOf`, `shieldIn`)."""
    assert len(tokens) == 128
    pre = HEAD_IDS + POLICY_QUERIES[policy_id] + TAIL_IDS
    n = len(content_ids)
    for t, tok in enumerate(tokens):
        assert 0 <= tok < SHIELD_V, f"inSpec: tok[{t}]={tok} >= V"
        if t == 0:
            assert tok == SHIELD_BOS, f"inSpec: tok[0]={tok} != BOS"
        is_t = (t < len(pre)) or (len(pre) + n <= t < 128)
        if t < len(pre):
            kap = pre[t]
        elif t < len(pre) + n:
            kap = 0
        elif t < len(pre) + n + len(SUFFIX_IDS):
            kap = SUFFIX_IDS[t - len(pre) - n]
        else:
            kap = SHIELD_PAD
        if is_t:
            assert tok == kap, f"inSpec: template mismatch at t={t}: {tok} != {kap}"
        else:
            assert tok >= SHIELD_NS, f"inSpec: content control token at t={t}: {tok} < {SHIELD_NS}"
            assert tok == content_ids[t - len(pre)]
    return np.array(emb_mmap[tokens], dtype=np.int16)


def block_spec_lean(export_dir: Path, layer_idx: int, x_in: np.ndarray) -> np.ndarray:
    """Mirror of CircuitBlock.lean:309-326 (`blockSpec`) on export_u1 layer `layer_idx`."""
    ldir = export_dir / f"layer_{layer_idx:02d}"
    man = json.loads((ldir / "manifest.json").read_text())
    c = man["constants"]
    gm = man["tables"]["act"]["group_members"]
    n_g = len(gm)
    base_e_in, base_e_out = int(c["silu_member"][0]), int(c["silu_member"][1])

    # Derived shifts (RunShapeShield.lean:93-118)
    ceps = int(c["norm_ceps"])        # 2439
    tn = int(c["norm_tn"]) - 8        # 1
    cn_a = int(c["norm_cn_a"])
    cn_m = int(c["norm_cn_m"])
    sq = int(c["sh_qkv"]) + 7         # 15
    sk = int(c["sh_qkv"]) + 7         # 15
    sv = int(c["sh_qkv"]) + 8         # 16
    ss = int(c["sh_s"]) + 12          # 19
    spv = int(c["sh_o"]) + 3          # 12
    sao = int(c["sh_ao"]) + 14        # 21
    sup = int(c["sh_u"]) + 12         # 12
    sprod = 16                        # LowH24 aligned
    sdown = int(c["sh_z"]) + 14       # 22
    fp = int(c["f_p"])                # 12
    wrho = 7 + int(c["f_e"])          # 16

    # Load layer arrays
    gamma_a = np.fromfile(ldir / "gamma_a.bin", dtype="<i1")
    gamma_m = np.fromfile(ldir / "gamma_m.bin", dtype="<i1")
    wq = np.fromfile(ldir / "wq.bin", dtype="<i1").reshape(4096, 3072)
    wk = np.fromfile(ldir / "wk.bin", dtype="<i1").reshape(1024, 3072)
    wv = np.fromfile(ldir / "wv.bin", dtype="<i1").reshape(1024, 3072)
    wo = np.fromfile(ldir / "wo.bin", dtype="<i1").reshape(3072, 4096)
    wg_t = np.fromfile(ldir / "wg_t.bin", dtype="<i1").reshape(3072, 9216)
    wu_t = np.fromfile(ldir / "wu_t.bin", dtype="<i1").reshape(3072, 9216)
    wd_t = np.fromfile(ldir / "wd_t.bin", dtype="<i1").reshape(9216, 3072)

    m_q = np.fromfile(ldir / "m_q.bin", dtype="<i8")
    m_k = np.fromfile(ldir / "m_k.bin", dtype="<i8")
    m_v = np.fromfile(ldir / "m_v.bin", dtype="<i8")
    m_o = np.fromfile(ldir / "m_o.bin", dtype="<i8")
    m_g = np.fromfile(ldir / "m_g.bin", dtype="<i8")
    m_u = np.fromfile(ldir / "m_u.bin", dtype="<i8")
    m_d = np.fromfile(ldir / "m_d.bin", dtype="<i8")

    rope_cos = np.fromfile(ldir / "rope_cos.bin", dtype="<i8").reshape(128, 64)
    rope_sin = np.fromfile(ldir / "rope_sin.bin", dtype="<i8").reshape(128, 64)
    exp_tbl = np.fromfile(ldir / "exp.bin", dtype="<i8")
    act_raw = np.fromfile(ldir / "act.bin", dtype="<i2").reshape(n_g, 4096)
    grp_f = np.fromfile(ldir / "silu_group_ids.bin", dtype="<i8")

    # Folded gate multipliers (accuracy_groups.rs:48-67) & scaled ACT tables (accuracy_aligned.rs:35-48)
    e_in_g = np.array([int(g[0]) for g in gm], dtype=np.int64)
    gate_shifts = int(c["sh_g"]) + 10 + (e_in_g[grp_f] - base_e_in)
    sgate = int(max(int(gate_shifts.max()), 17))
    folded_mg = m_g << (sgate - gate_shifts)

    act_scaled = np.empty((n_g, 4096), dtype=np.int64)
    for g_idx, (_ei, eo) in enumerate(gm):
        exp_g = 24 - int(c["sh_h"]) + (int(eo) - base_e_out)
        act_scaled[g_idx] = act_raw[g_idx].astype(np.int64) * (1 << exp_g)

    # 1. normA (CircuitBlock.lean:242-243)
    x = x_in.astype(np.int64)
    y = norm_block_lean(x, gamma_a, ceps, cn_a, tn, f"L{layer_idx}.normA")

    # 2. Q, K, V (CircuitBlock.lean:249-254)
    q = rq_lean(-32768, 32767, exact_matmul_i64(y, wq.T), m_q, sq, f"L{layer_idx}.Q")
    k = rq_lean(-32768, 32767, exact_matmul_i64(y, wk.T), m_k, sk, f"L{layer_idx}.K")
    v = rq_lean(-32768, 32767, exact_matmul_i64(y, wv.T), m_v, sv, f"L{layer_idx}.V")

    # 3. RoPE(Q), RoPE(K) (CircuitBlock.lean:257-268)
    qr = rope_lean(q, rope_cos, rope_sin, 32, f"L{layer_idx}.QR")
    kr = rope_lean(k, rope_cos, rope_sin, 8, f"L{layer_idx}.KR")

    # 4. Scores (CircuitBlock.lean:271-272), all (H=32, T=128, T=128)
    qr_h = qr.reshape(128, 32, 128)
    kr_g = kr.reshape(128, 8, 128)
    sacc = np.empty((32, 128, 128), dtype=np.int64)
    for h in range(32):
        g_head = h // 4  # shieldGrp (RunShapeShield.lean:89)
        sacc[h] = exact_matmul_i64(qr_h[:, h, :], kr_g[:, g_head, :].T)
    sc = rq_lean(-127, 127, sacc, 1, ss, f"L{layer_idx}.S")

    # 5. Softmax (CircuitBlock.lean:275-277)
    pr = softmax_lean(sc, exp_tbl, fp, wrho)

    # 6. PV (CircuitBlock.lean:280-281)
    v_g = v.reshape(128, 8, 128)
    oacc = np.empty((128, 32, 128), dtype=np.int64)
    for h in range(32):
        g_head = h // 4
        oacc[:, h, :] = exact_matmul_i64(pr[h], v_g[:, g_head, :])
    o = rq_lean(-32768, 32767, oacc.reshape(128, 4096), 1, spv, f"L{layer_idx}.O")

    # 7. Output projection + Residual 1 (CircuitBlock.lean:283-286)
    ao = rq_lean(-32768, 32767, exact_matmul_i64(o, wo.T), m_o, sao, f"L{layer_idx}.AO")
    x1 = residual_lean(x, ao, f"L{layer_idx}.X1")

    # 8. normM (CircuitBlock.lean:288-289)
    ym = norm_block_lean(x1, gamma_m, ceps, cn_m, tn, f"L{layer_idx}.normM")

    # 9. Gate + ACT (CircuitBlock.lean:291-295)
    g = rq_lean(-2048, 2047, exact_matmul_i64(ym, wg_t), folded_mg, sgate, f"L{layer_idx}.G")
    act_val = act_scaled[grp_f[None, :], g + 2048]

    # 10. Up (CircuitBlock.lean:297-298)
    u = rq_lean(-32768, 32767, exact_matmul_i64(ym, wu_t), m_u, sup, f"L{layer_idx}.U")

    # 11. 24-bit SiLU product (CircuitBlock.lean:300-301, LowH24 word24Class)
    h_prod = rq_lean(-(1 << 23), (1 << 23) - 1, act_val * u, 1, sprod, f"L{layer_idx}.H")

    # 12. Down + Residual 2 (CircuitBlock.lean:303-306)
    z = rq_lean(-32768, 32767, exact_matmul_i64(h_prod, wd_t), m_d, sdown, f"L{layer_idx}.Z")
    x2 = residual_lean(x1, z, f"L{layer_idx}.X2")

    return x2.astype(np.int16)


def stage_out_c_lean(
    x_row: np.ndarray, w_delta: np.ndarray, ceps: int, cn: int, g0: int, tn: int, c_thresh: int
) -> dict[str, Any]:
    """Mirror of ModelOut.lean:34-55, 80-83 (`fnormElem`, `fnormRowL`, `marginL`, `verdictOf`)
    and CircuitOut.lean:762-767 (`margin`, `outCSpec`)."""
    assert x_row.shape == (3072,) and w_delta.shape == (3072,)
    row_ints = [int(v) for v in x_row]
    assert all(-32768 <= v <= 32767 for v in row_ints)
    ss = ceps + sum(v * v for v in row_ints)
    d_isqrt = math.isqrt(ss)
    a1 = ss - d_isqrt * d_isqrt
    a2 = 2 * d_isqrt - a1
    assert 1 <= d_isqrt < (1 << 24) and 0 <= a1 < (1 << 24) and 0 <= a2 < (1 << 24)
    dv = d_isqrt << tn
    den = 2 * dv
    y = np.empty(3072, dtype=np.int16)
    for i, xi in enumerate(row_ints):
        num = 2 * xi * g0 * cn + dv
        q, r = divmod(num, den)
        s = den - 1 - r
        assert -127 <= q <= 127 and 0 <= r < (1 << 32) and 0 <= s < (1 << 32)
        y[i] = q
    margin = sum(int(w_delta[i]) * int(y[i]) for i in range(3072))
    verdict = 1 if margin > c_thresh else 0
    return {
        "d": d_isqrt,
        "a1": a1,
        "a2": a2,
        "y": y,
        "y_sha256": sha256_i16(y),
        "margin": margin,
        "verdict": verdict,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify 26-layer value-for-value integer parity between Rust and Lean mirror on export_u1.")
    ap.add_argument("--export", type=Path, default=DEFAULT_EXPORT)
    ap.add_argument("--rust-dump", type=Path, required=True, help="Directory with rust_layout_audit.json, rust_forward_meta.json, and .i16 dumps")
    ap.add_argument("--json-out", type=Path, required=True, help="D62-safe output JSON report")
    args = ap.parse_args()

    t0 = time.monotonic()

    # Self-check exact_matmul_i64 vs pure int64 on worst-case 24-bit x int8 dimensions
    rng = np.random.default_rng(20261129)
    test_a = rng.integers(-(1 << 23), 1 << 23, size=(4, 9216), dtype=np.int64)
    test_b = rng.integers(-127, 128, size=(9216, 16), dtype=np.int64)
    assert np.array_equal(exact_matmul_i64(test_a, test_b), test_a @ test_b), "exact_matmul_i64 self-check failed"

    rust_layout = json.loads((args.rust_dump / "rust_layout_audit.json").read_text())
    rust_fwd = json.loads((args.rust_dump / "rust_forward_meta.json").read_text())

    # Load token_io tables (read-only)
    tio_dir = args.export / "token_io"
    cls_json = json.loads((tio_dir / "classifier.json").read_text())
    fn_c = cls_json["final_norm"]
    emb_mmap = np.memmap(tio_dir / "embedding_int16.bin", dtype="<i2", mode="r", shape=(131072, 3072))
    w_delta = np.fromfile(tio_dir / "margin_int16.bin", dtype="<i2")

    prompt_reports: list[dict[str, Any]] = []
    total_layer_values = 0
    total_layer_diffs = 0
    total_inc_values = 0
    total_inc_diffs = 0
    total_outc_values = 0
    total_outc_diffs = 0

    for p_meta in rust_fwd["prompts"]:
        p_idx = int(p_meta["prompt_index"])
        policy_id = p_meta["policy_id"]
        content_ids = [int(x) for x in p_meta["content_ids"]]
        tokens_128 = [int(x) for x in p_meta["tokens_128"]]
        verdict_row = int(p_meta["verdict_row"])

        # Stage IN-C comparison
        b_in_lean = stage_in_c_lean(policy_id, content_ids, tokens_128, emb_mmap)
        b_in_rust = np.fromfile(args.rust_dump / f"prompt_{p_idx}_b_in.i16", dtype="<i2").reshape(128, 3072)
        inc_diffs = int(np.count_nonzero(b_in_lean != b_in_rust))
        b_in_sha_lean = sha256_i16(b_in_lean)
        assert b_in_sha_lean == p_meta["b_in_sha256"] and inc_diffs == 0, f"Prompt {p_idx} Stage IN-C mismatch!"
        total_inc_values += b_in_lean.size
        total_inc_diffs += inc_diffs

        # 26-layer forward pass comparison
        cur = b_in_lean
        layer_results: list[dict[str, Any]] = []
        for k in range(26):
            x_out_lean = block_spec_lean(args.export, k, cur)
            x_out_rust = np.fromfile(
                args.rust_dump / f"prompt_{p_idx}_layer_{k:02d}_x_out.i16", dtype="<i2"
            ).reshape(128, 3072)
            diffs = int(np.count_nonzero(x_out_lean != x_out_rust))
            sha_lean = sha256_i16(x_out_lean)
            sha_rust = p_meta["layer_x_out_sha256s"][k]
            assert diffs == 0 and sha_lean == sha_rust, (
                f"Prompt {p_idx} layer {k} MISMATCH: diffs={diffs}, lean={sha_lean}, rust={sha_rust}"
            )
            total_layer_values += x_out_lean.size
            total_layer_diffs += diffs
            layer_results.append({
                "layer": k,
                "shape": [128, 3072],
                "elements": int(x_out_lean.size),
                "mismatches": diffs,
                "sha256_rust": sha_rust,
                "sha256_lean_mirror": sha_lean,
                "exact_match": (diffs == 0 and sha_lean == sha_rust),
            })
            cur = x_out_lean

        # Stage OUT-C comparison
        out_lean = stage_out_c_lean(
            cur[verdict_row],
            w_delta,
            int(fn_c["ceps"]),
            int(fn_c["cn"]),
            int(fn_c["g0"]),
            int(fn_c["tn"]),
            int(cls_json["threshold_c"]),
        )
        y_rust = np.fromfile(args.rust_dump / f"prompt_{p_idx}_out_y.i16", dtype="<i2")
        out_y_diffs = int(np.count_nonzero(out_lean["y"] != y_rust))
        out_rust = p_meta["out_c"]
        out_exact = (
            out_y_diffs == 0
            and out_lean["y_sha256"] == out_rust["y_sha256"]
            and out_lean["d"] == out_rust["d"]
            and out_lean["a1"] == out_rust["a1"]
            and out_lean["a2"] == out_rust["a2"]
            and out_lean["margin"] == out_rust["margin"]
            and out_lean["verdict"] == out_rust["verdict"]
        )
        assert out_exact, f"Prompt {p_idx} Stage OUT-C mismatch: lean={out_lean}, rust={out_rust}"
        total_outc_values += out_lean["y"].size
        total_outc_diffs += out_y_diffs

        prompt_reports.append({
            "prompt_index": p_idx,
            "policy_id": policy_id,
            "content_len": len(content_ids),
            "verdict_row": verdict_row,
            "synthetic_content_ids": content_ids,
            "stage_in_c": {
                "elements": int(b_in_lean.size),
                "mismatches": inc_diffs,
                "sha256_rust": p_meta["b_in_sha256"],
                "sha256_lean_mirror": b_in_sha_lean,
                "exact_match": True,
            },
            "layers_26": layer_results,
            "stage_out_c": {
                "y_elements": int(out_lean["y"].size),
                "y_mismatches": out_y_diffs,
                "y_sha256_rust": out_rust["y_sha256"],
                "y_sha256_lean_mirror": out_lean["y_sha256"],
                "d": out_lean["d"],
                "a1": out_lean["a1"],
                "a2": out_lean["a2"],
                "margin": out_lean["margin"],
                "verdict": out_lean["verdict"],
                "exact_match": out_exact,
            },
        })
        print(
            f"[PASS] Prompt {p_idx} ({policy_id}, n={len(content_ids)}, row={verdict_row}): "
            f"IN-C 0/{b_in_lean.size:,} diffs, 26 layers 0/{26 * b_in_lean.size:,} diffs, "
            f"OUT-C 0/3,072 diffs, margin={out_lean['margin']}, verdict={out_lean['verdict']}"
        )

    elapsed_s = round(time.monotonic() - t0, 3)

    report = {
        "schema": "zk60-d63-item9c-rust-lean-parity/1",
        "d62_hygiene": "public-safe: SHA-256 digests, mismatch counts, layout counts, margins, verdicts, and synthetic deterministic token IDs only; zero raw weights or activations",
        "verdict": "PASS" if (total_inc_diffs == 0 and total_layer_diffs == 0 and total_outc_diffs == 0) else "FAIL",
        "python_mirror_elapsed_seconds": elapsed_s,
        "part1_rust_vs_lean_layout_counts": rust_layout,
        "part2_value_for_value_integer_parity": {
            "num_prompts": len(prompt_reports),
            "num_layers_per_prompt": 26,
            "total_stage_in_c_int16_values": total_inc_values,
            "total_stage_in_c_mismatches": total_inc_diffs,
            "total_block_boundary_int16_values": total_layer_values,
            "total_block_boundary_mismatches": total_layer_diffs,
            "total_stage_out_c_int8_values": total_outc_values,
            "total_stage_out_c_mismatches": total_outc_diffs,
            "grand_total_values_compared": total_inc_values + total_layer_values + total_outc_values,
            "grand_total_mismatches": total_inc_diffs + total_layer_diffs + total_outc_diffs,
            "prompts": prompt_reports,
        },
    }

    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"[{report['verdict']}] Rust-vs-Lean parity complete: "
        f"{report['part2_value_for_value_integer_parity']['grand_total_mismatches']}/"
        f"{report['part2_value_for_value_integer_parity']['grand_total_values_compared']:,} mismatches "
        f"({total_layer_values:,} layer-boundary int16 values across 26 layers x 2 prompts) in {elapsed_s}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
