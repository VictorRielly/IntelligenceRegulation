#!/usr/bin/env python3
"""External certificate checker for the J v2 production export (D113 (3)).

The Lean seal for protocol J v2 proves its statements for every model run that meets
the "class rules" (BlockPublic.Valid, InPublic.Valid, OutCPublic.Valid).  The production
weights are far too large for Lean's kernel, so this deterministic script ties the
production export files to the Lean proof from outside:

  1. re-hashes every input file (SHA-256) and pins profile.json;
  2. recomputes, from the files and an independent restatement of the Rust framing, the
     28 Rust digests (emb_digest, w_digest, 26 BlockPublic::digest values) and compares
     them byte for byte with jP0EmbeddingDigestBytes / jP0WeightsDigestBytes /
     jP0BlockDigestsBytes in JDeployedConstsJ.lean;
  3. checks every clause of BlockPublic.Valid (26 blocks), InPublic.Valid and
     OutCPublic.Valid on the data;
  4. emits a certificate JSON (input hashes, digests, clauses with counts and extreme
     values, this script's own SHA-256).

Only the BLAKE3 primitive comes from the hashline crate, through the example
`zk60_b3sum` (reads framed bytes on stdin, prints hex digest and byte count).  All
framing (domains, length prefixes, padding, field order, encodings) lives in this file.

`--self-test` runs the negative controls in memory only (no data file is ever written).

Exit status 0 only if every check passes.  The certificate holds hashes, counts and
extreme values only: no weight, table or embedding value beyond min/max.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import time
from pathlib import Path

import numpy as np

REPO = Path(__file__).resolve().parent.parent
DEFAULT_EXPORT = Path.home() / "zk60-artifacts/astra-merged-w16r2-slget05j/verifier-export-w16r2-94643880"
DEFAULT_LEAN = REPO / "formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean"
DEFAULT_CONFIG = REPO / "results/zk60_claude_d113_prof_20261217/j_v2prod_config.json"
DEFAULT_CLASSIFY_RS = REPO / "ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify.rs"
DEFAULT_B3 = REPO / "ops/zkp-mvp/gpu-metal/hashline/target/release/examples/zk60_b3sum"  # cargo's default; else --b3

EXPECTED_PROFILE_SHA = "9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a"
GOLDILOCKS_P = (1 << 64) - (1 << 32) + 1  # CircuitField.lean: gP

# ---- geometry of the production export (profile.json: geometry shieldstral-3b-t128) ----
WIDTH, QW, KVW, HIDDEN, TOKENS, HALF = 3072, 4096, 1024, 9216, 128, 64
NUM_LAYERS = 26
V_EXPECTED = 131072

# ---- the framing, restated here (Rust: private_block.rs BlockPublic::digest / a21_pieces,
#      accuracy_public.rs AccuracyPublic::encode, token_io/classify.rs ClassifierTables) ----
BLOCK_DOMAIN = b"hashline/private-block-public/1"
ACCURACY_TAG = b"R13-accuracy"
ACCURACY_DOMAIN = b"zk60-low-public/v2\x00"
REGISTRY_NAME = b"shieldstral-int12-v1"
STACK_NAME = b"low-h24-v1"
EMB_DOMAIN = b"hashline/classify/embedding-int16/v1"
W_DOMAIN = b"hashline/classify/margin-vector-int16/v1"

# accuracy_precision.rs: multiplier_bits = [5, 5, 6, 8, 6, 4, 6] for [q, k, v, o, g, u, d]
MULT_ORDER = ("m_q", "m_k", "m_v", "m_o", "m_g", "m_u", "m_d")
MULT_BITS = {"m_q": 5, "m_k": 5, "m_v": 6, "m_o": 8, "m_g": 6, "m_u": 4, "m_d": 6}
LEAN_MULT = {"m_q": "mq", "m_k": "mK", "m_v": "mv", "m_o": "mo", "m_g": "mg", "m_u": "mu", "m_d": "md"}
WEIGHT_NAMES = ("wq", "wk", "wv", "wo", "wg_t", "wu_t", "wd_t")
LEAN_WEIGHT = {"wq": "wq", "wk": "wk", "wv": "wv", "wo": "wo", "wg_t": "wg", "wu_t": "wu", "wd_t": "wd"}
GAMMA_NAMES = ("gamma_a", "gamma_m")
LEAN_GAMMA = {"gamma_a": "gA", "gamma_m": "gM"}

SILU_STANDARD = {(-5, -13), (-4, -13), (-4, -12), (-3, -12), (-3, -11), (-2, -11), (-1, -11), (-1, -10), (-1, -9)}
SILU_SHIELDSTRAL = SILU_STANDARD | {(0, -8)}  # accuracy_tables.rs Registry::Shieldstral

DTYPES = {"int8": "<i1", "int16": "<i2", "int64": "<i8"}


# ------------------------------------------------------------------------------------
# small helpers
# ------------------------------------------------------------------------------------
def sha256_bytes(buf) -> str:
    return hashlib.sha256(buf).hexdigest()


def sha256_file(path: Path) -> tuple[str, int]:
    h = hashlib.sha256()
    n = 0
    with path.open("rb") as f:
        while True:
            b = f.read(16 << 20)
            if not b:
                break
            h.update(b)
            n += len(b)
    return h.hexdigest(), n


def u64(n: int) -> bytes:
    return int(n).to_bytes(8, "little")


def u32(n: int) -> bytes:
    return int(n).to_bytes(4, "little")


def i32(n: int) -> bytes:
    return int(n).to_bytes(4, "little", signed=True)


def next_pow2(n: int) -> int:
    return 1 << (n - 1).bit_length()


class B3:
    """BLAKE3 through the zk60_b3sum example (framed bytes in, hex digest out)."""

    def __init__(self, exe: Path):
        self.exe = str(exe)

    def digest(self, chunks) -> tuple[str, int]:
        p = subprocess.Popen([self.exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        assert p.stdin is not None and p.stdout is not None
        try:
            for c in chunks:
                p.stdin.write(c)
        finally:
            p.stdin.close()
        out = p.stdout.read().split()
        rc = p.wait()
        if rc != 0 or len(out) != 2:
            raise RuntimeError(f"zk60_b3sum failed (rc={rc})")
        return out[0].decode(), int(out[1])


def padded_chunks(a: np.ndarray, pr: int, pc: int, rows_per: int = 256):
    """Bytes of `a` (R x C, row-major) embedded at the top-left of a zero (pr x pc) matrix.

    Rust: trained_block.rs `pad_matrix` (identity row and column maps: the head slot map is
    the identity at 32 query heads over 8 key-value heads, and the model axis is padded to
    the next power of two)."""
    if a.ndim == 1:
        a = a.reshape(1, -1)
    r, c = a.shape
    assert r <= pr and c <= pc
    for r0 in range(0, pr, rows_per):
        r1 = min(pr, r0 + rows_per)
        buf = np.zeros((r1 - r0, pc), dtype=a.dtype)
        if r0 < r:
            rr = min(r1, r)
            buf[: rr - r0, :c] = a[r0:rr]
        yield buf.tobytes()


def silu_int16out_member(e_in: int, e_out: int) -> np.ndarray:
    """zkp-core tables.rs `int16out_generate(Silu, e_in, e_out)`: 256 words, g = i - 128."""
    out = np.zeros(256, dtype="<i2")
    for i in range(256):
        g = i - 128
        x = g * (2.0 ** e_in)
        y = x / (1.0 + math.exp(-x))
        v = math.floor(y / (2.0 ** e_out) + 0.5)
        out[i] = max(-32767, min(32767, v))
    return out


def silu_table_shieldstral(e_in: int, e_out: int) -> np.ndarray:
    """accuracy_tables.rs `silu_table_for(Shieldstral, e_in, e_out, 12)`: 4096 int16 words."""
    out = np.zeros(4096, dtype="<i2")
    if (e_in, e_out) == (0, -8):
        for idx, gate in enumerate(range(-2048, 2048)):
            x = gate / 16.0
            w = math.floor(256.0 * x / (1.0 + math.exp(-x)) + 0.5)
            if not (-32767.0 <= w <= 32767.0):
                raise ValueError("Shieldstral SiLU (0,-8) word exceeds signed16")
            out[idx] = int(w)
        return out
    step = 2.0 ** (e_in - 4)
    ostep = 2.0 ** e_out
    for idx, gate in enumerate(range(-2048, 2048)):
        x = gate * step
        val = x / (1.0 + math.exp(-x))
        out[idx] = max(-32767, min(32767, math.floor(val / ostep + 0.5)))
    return out


# ------------------------------------------------------------------------------------
# clause recorder
# ------------------------------------------------------------------------------------
class Clauses:
    """Aggregates clause results by Lean field name over all blocks."""

    def __init__(self):
        self.items: dict[str, dict] = {}

    def add(self, key: str, ok: bool, count: int, mn, mx, bound: str, layer=None, lean: str = "", rust: str = "", on: str = ""):
        it = self.items.setdefault(
            key,
            {"lean": lean, "bound": bound, "checked_on": on, "pass": True, "count": 0, "min": None, "max": None, "failing_layers": [], "per_layer_minmax": []},
        )
        it["pass"] = bool(it["pass"] and ok)
        it["count"] += int(count)
        if mn is not None:
            it["min"] = int(mn) if it["min"] is None else min(it["min"], int(mn))
            it["max"] = int(mx) if it["max"] is None else max(it["max"], int(mx))
        if layer is not None:
            it["per_layer_minmax"].append([layer, None if mn is None else int(mn), None if mx is None else int(mx)])
            if not ok:
                it["failing_layers"].append(layer)

    def all_pass(self) -> bool:
        return all(v["pass"] for v in self.items.values())

    def failed(self) -> list[str]:
        return [k for k, v in self.items.items() if not v["pass"]]


# ------------------------------------------------------------------------------------
# Lean constants
# ------------------------------------------------------------------------------------
def _bracket_span(text: str, start: int) -> str:
    depth = 0
    for i in range(start, len(text)):
        if text[i] == "[":
            depth += 1
        elif text[i] == "]":
            depth -= 1
            if depth == 0:
                return text[start : i + 1]
    raise ValueError("unbalanced brackets in Lean file")


def parse_lean_constants(path: Path) -> dict:
    text = path.read_text()

    def after(defname: str) -> str:
        m = re.search(r"def\s+" + re.escape(defname) + r"\s*:[^:=]*:=\s*", text)
        if not m:
            raise ValueError(f"{defname} not found in {path.name}")
        start = text.index("[", m.end())
        return _bracket_span(text, start)

    def hexbytes(span: str) -> bytes:
        return bytes(int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]{2})", span))

    emb = hexbytes(after("jP0EmbeddingDigestBytes"))
    wdg = hexbytes(after("jP0WeightsDigestBytes"))
    blocks_span = after("jP0BlockDigestsBytes")
    inner = re.findall(r"\[[^\[\]]*\]", blocks_span[1:-1])
    blocks = [hexbytes(s) for s in inner]
    assert len(emb) == 32 and len(wdg) == 32 and len(blocks) == NUM_LAYERS and all(len(b) == 32 for b in blocks), "Lean digest lists malformed"
    return {"emb": emb, "w": wdg, "blocks": blocks, "sha256": sha256_bytes(path.read_bytes())}


# ------------------------------------------------------------------------------------
# per-block work
# ------------------------------------------------------------------------------------
def load_layer(export: Path, entry: dict, files: dict, manifest_ok: list, quiet=True):
    """Read one layer: manifest + its arrays; hash every file; return (man, arrays)."""
    layer_dir = export / entry["dir"]
    mpath = layer_dir / "manifest.json"
    mbytes = mpath.read_bytes()
    msha = sha256_bytes(mbytes)
    files[f"{entry['dir']}/manifest.json"] = [msha, len(mbytes)]
    manifest_ok.append((entry["dir"] + ".manifest_sha256", msha == entry["manifest_sha256"]))
    man = json.loads(mbytes)
    arrays: dict[str, np.ndarray] = {}
    for name, meta in sorted(man["arrays"].items()):
        fpath = layer_dir / meta["file"]
        dt = DTYPES[meta["dtype"]]
        a = np.fromfile(fpath, dtype=dt)
        sha = sha256_bytes(memoryview(a).cast("B"))
        files[f"{entry['dir']}/{meta['file']}"] = [sha, a.nbytes]
        manifest_ok.append((f"{entry['dir']}/{meta['file']}.sha256", sha == meta["sha256"]))
        manifest_ok.append((f"{entry['dir']}/{meta['file']}.shape_dtype", meta["dtype"] in DTYPES and a.size == math.prod(meta["shape"])))
        arrays[name] = a.reshape(meta["shape"])
    listed = {m["file"] for m in man["arrays"].values()} | {"manifest.json"}
    manifest_ok.append((entry["dir"] + ".dir_files_exact", set(os.listdir(layer_dir)) == listed))
    return man, arrays


def expected_shapes(n_g: int) -> dict:
    return {
        "exp": (256,), "gamma_a": (WIDTH,), "gamma_m": (WIDTH,),
        "m_d": (WIDTH,), "m_g": (HIDDEN,), "m_k": (KVW,), "m_o": (WIDTH,), "m_q": (QW,), "m_u": (HIDDEN,), "m_v": (KVW,),
        "rope_cos": (TOKENS, HALF), "rope_sin": (TOKENS, HALF), "silu_group_ids": (HIDDEN,),
        "wd_t": (HIDDEN, WIDTH), "wg_t": (WIDTH, HIDDEN), "wk": (KVW, WIDTH), "wo": (WIDTH, QW), "wq": (QW, WIDTH),
        "wu_t": (WIDTH, HIDDEN), "wv": (KVW, WIDTH), "act": (n_g, 4096), "silu_groups": (n_g, 2),
    }


def check_block(cl: Clauses, idx: int, man: dict, arrays: dict) -> dict:
    """BlockPublic.Valid (CircuitBlock.lean:186-229) on one layer.  Returns derived facts."""
    c = man["constants"]
    gm = [(int(g[0]), int(g[1])) for g in man["tables"]["act"]["group_members"]]
    n_g = len(gm)
    fe = int(c["f_e"])
    L = idx

    def rng(key, arr, lo, hi, bound, lean, on):
        mn, mx = int(arr.min()), int(arr.max())
        cl.add(key, lo <= mn and mx <= hi, arr.size, mn, mx, bound, L, lean=lean, on=on)

    # shapes (the Lean `S.Wid`, `S.QC`, ... index sets)
    shapes_ok = all(tuple(arrays[k].shape) == s for k, s in expected_shapes(n_g).items()) and set(arrays) == set(expected_shapes(n_g))
    cl.add("shape.arrays_and_shapes", shapes_ok, len(arrays), None, None, "array set and shapes of the export schema", L, on="manifest + file sizes")
    cl.add("shape.nG_in_1_4", 1 <= n_g <= 4, 1, n_g, n_g, "1 <= nG <= 4 (BlockShape.Valid nG_le)", L, on="manifest tables.act.group_members")
    # gains and weights: symmetric int8 (Lean |.| <= 127)
    for g in GAMMA_NAMES:
        rng(f"BlockPublic.Valid.{LEAN_GAMMA[g]}", arrays[g], -127, 127, "|v| <= 127", LEAN_GAMMA[g], f"{g}.bin (int8, [3072])")
    names_on = {"wq": "[4096,3072]", "wk": "[1024,3072]", "wv": "[1024,3072]", "wo": "[3072,4096]",
                "wg_t": "[3072,9216]", "wu_t": "[3072,9216]", "wd_t": "[9216,3072]"}
    for w in WEIGHT_NAMES:
        rng(f"BlockPublic.Valid.{LEAN_WEIGHT[w]}", arrays[w], -127, 127, "|v| <= 127", LEAN_WEIGHT[w], f"{w}.bin (int8, {names_on[w]})")
    # multipliers: Lean `<= 2^14` (a natural number); Rust narrow window 1 ..= 2^bits per vector
    for m in MULT_ORDER:
        a = arrays[m]
        rng(f"BlockPublic.Valid.{LEAN_MULT[m]}", a, 0, 1 << 14, "0 <= v <= 2^14", LEAN_MULT[m], f"{m}.bin (int64)")
        rng(f"Rust.narrow.{m}", a, 1, 1 << MULT_BITS[m], f"1 <= v <= 2^{MULT_BITS[m]} (accuracy_public.rs:109-125, u16)", "", f"{m}.bin (int64)")
    # RoPE
    for r in ("rope_cos", "rope_sin"):
        rng(f"BlockPublic.Valid.{r[5:]}", arrays[r], -(1 << 7), 1 << 7, "|v| <= 2^7", r[5:], f"{r}.bin (int64, [128,64])")
    # exp: 256-entry table; Lean `exp : Z -> Z` is the table inside [0,256) and 0 outside
    # (BlockW16U1ExportCheck.lean:743 `expF`), so exp0/exp1 over all integers reduce to the
    # 256 entries (0 is in [0, 2^fe]) plus the table having exactly 256 entries.
    e = arrays["exp"]
    mn, mx = int(e.min()), int(e.max())
    cl.add("BlockPublic.Valid.exp0", mn >= 0 and e.size == 256, 256, mn, mx, "0 <= exp (all 256 entries; extension outside [0,256) is 0)", L, lean="exp0", on="exp.bin (int64, [256])")
    cl.add("BlockPublic.Valid.exp1", mx <= (1 << fe) and e.size == 256, 256, mn, mx, f"exp <= 2^fe = {1 << fe}", L, lean="exp1", on="exp.bin (int64, [256]) with fe = manifest constants.f_e")
    # group ids
    ids = arrays["silu_group_ids"]
    imn, imx = int(ids.min()), int(ids.max())
    cl.add("BlockPublic.Valid.grpF", 0 <= imn and imx < n_g, ids.size, imn, imx, "0 <= id < nG", L, lean="grpF", on="silu_group_ids.bin (int64, [9216]); nG = rows of act.bin")
    used = sorted(int(x) for x in np.unique(ids))
    cl.add("Rust.groups_all_used", used == list(range(n_g)), n_g, len(used), len(used), "every group id 0..nG used (accuracy_groups.rs:46)", L, on="silu_group_ids.bin")
    sg = arrays["silu_groups"]
    cl.add("Rust.silu_groups_match_manifest", [(int(a), int(b)) for a, b in sg] == gm, n_g, None, None, "silu_groups.bin == manifest group_members", L, on="silu_groups.bin, manifest")
    base_in, base_out = int(c["silu_member"][0]), int(c["silu_member"][1])
    sh_g, sh_h = int(c["sh_g"]), int(c["sh_h"])
    cl.add("Rust.registry_members", all(g in SILU_SHIELDSTRAL for g in gm) and (base_in, base_out) in SILU_SHIELDSTRAL
           and all(gm[i] < gm[i + 1] for i in range(n_g - 1)) and 1 <= sh_g <= 8 and 13 <= sh_h <= 16,
           n_g, None, None, "members in the Shieldstral registry, unique and canonical order, 1<=sh_g<=8, 13<=sh_h<=16 (accuracy_groups.rs:37-44)", L, on="manifest constants")
    # group folds (accuracy_groups.rs:48-73): the Lean `mg` is the FOLDED gate multiplier
    folded_ok = False
    fmin = fmax = 0
    gate_shift = -1
    if 0 <= imn and imx < n_g:
        e_in = np.array([g[0] for g in gm], dtype=np.int64)
        e_out = np.array([g[1] for g in gm], dtype=np.int64)
        gate_shifts = sh_g + 10 + (e_in[ids] - base_in)
        prod_shifts = sh_h - 8 - (e_out[ids] - base_out)
        gate_shift = int(max(int(gate_shifts.max()), 17))
        prod_shift = int(max(int(prod_shifts.max()), 1))
        windows = int(gate_shifts.min()) >= 1 and int(gate_shifts.max()) <= 24 and gate_shift <= 24 \
            and int(prod_shifts.min()) >= 0 and int(prod_shifts.max()) <= 13
        cl.add("Rust.fold_shift_windows", windows, ids.size, int(gate_shifts.min()), int(gate_shifts.max()), "gate shifts in 1..=24, gate_shift<=24, product shifts in 0..=13", L, on="derived from ids, members, sh_g, sh_h")
        gdelta = gate_shift - gate_shifts
        pdelta = prod_shift - prod_shifts
        if windows and int(gdelta.min()) >= 0 and int(pdelta.min()) >= 0 and int(gdelta.max()) <= 24 and int(pdelta.max()) <= 24:
            folded = arrays["m_g"].astype(np.int64) << gdelta
            fh = np.ones(ids.size, dtype=np.int64) << pdelta
            fmin, fmax = int(folded.min()), int(folded.max())
            folded_ok = fmin >= 0 and fmax <= (1 << 14)
            cl.add("Rust.folded_h_le_2^8", int(fh.max()) <= (1 << 8), ids.size, int(fh.min()), int(fh.max()), "folded product coefficient <= 2^8", L, on="derived")
    cl.add("BlockPublic.Valid.mg_folded", folded_ok, ids.size, fmin, fmax, "folded gate multiplier m_g << (gate_shift - gate_shifts[ch]) <= 2^14 (the Lean mg)", L, lean="mg (folded)", on="m_g.bin, silu_group_ids.bin, members, sh_g, sh_h")
    # act: raw int16 table, generated member; scaled table = raw * 2^(24 - sh_h + e_out - base_out)
    act = arrays["act"]
    raw_ok = int(act.min()) >= -32767 and int(act.max()) <= 32767
    gen_ok = True
    smin = smax = 0
    zero_ok = True
    exps_ok = True
    for gi, (ei, eo) in enumerate(gm):
        ex = 24 - sh_h + (eo - base_out)
        if not (3 <= ex <= 16):
            exps_ok = False
            continue
        row = act[gi].astype(np.int64) * (1 << ex)
        smin, smax = min(smin, int(row.min())), max(smax, int(row.max()))
        zero_ok = zero_ok and int(act[gi, 2048]) == 0 and int(row[2048]) == 0
        if (ei, eo) in SILU_SHIELDSTRAL:
            gen_ok = gen_ok and bool(np.array_equal(act[gi], silu_table_shieldstral(ei, eo)))
    cl.add("Rust.act_raw_int16_symmetric", raw_ok, act.size, int(act.min()), int(act.max()), "raw act words in [-32767, 32767]", L, on="act.bin (int16, [nG,4096])")
    cl.add("Rust.act_is_generated_member", gen_ok, n_g, None, None, "act.bin rows equal silu_table_for(Shieldstral, e_in, e_out, 12) (accuracy_public.rs:157-163)", L, on="act.bin recomputed in this script")
    cl.add("Rust.act_scaled_exponent_3_16", exps_ok, n_g, None, None, "scaled exponent in 3..=16 (Shieldstral registry)", L, on="derived")
    cl.add("BlockPublic.Valid.act", exps_ok and max(abs(smin), abs(smax)) <= (1 << 31), act.size, smin, smax, "|scaled act| <= 2^31 (Rust: <= 32767*2^16)", L, lean="act (scaled)", on="act.bin * 2^(24 - sh_h + e_out - base_e_out)")
    cl.add("Rust.act_scaled_le_rust_bound", exps_ok and max(abs(smin), abs(smax)) <= 32767 * (1 << 16), act.size, smin, smax, "|scaled act| <= 32767*2^16 (accuracy_aligned.rs:44-45)", L, on="same")
    cl.add("BlockPublic.Valid.act0", zero_ok and int(act[0, 2048]) == 0, n_g, int(act[:, 2048].min()), int(act[:, 2048].max()), "act 0 2048 = 0 (checked for every group, raw and scaled)", L, lean="act0", on="act.bin column 2048")
    # supplementary shape-level constants that sit in the manifest (BlockShape.Valid; informational)
    cl.add("BlockShape.manifest_constants", abs(int(c["norm_cn_a"])) <= (1 << 24) and abs(int(c["norm_cn_m"])) <= (1 << 24)
           and 1 <= int(c["norm_ceps"]) <= (1 << 24) and int(c["norm_tn"]) <= 16 and int(c["f_p"]) <= 12 and gate_shift <= 24,
           1, None, None, "cnA, cnM <= 2^24; 1 <= ceps <= 2^24; tn <= 16; fp <= 12; sgate <= 24 (the manifest-visible part of BlockShape.Valid)", L, on="manifest constants")
    return {"nG": n_g, "gate_shift": gate_shift}


def block_framed_chunks(arrays: dict, man: dict):
    """The exact byte string `BlockPublic::digest` hashes (private_block.rs a21_pieces order)."""
    c = man["constants"]
    dp, fp = next_pow2(WIDTH), next_pow2(HIDDEN)
    qp = next_pow2(32) * 128  # h_pad * head_dim = q_pad
    yield BLOCK_DOMAIN

    def framed(a, pr, pc):
        yield u64(pr * pc)
        yield from padded_chunks(a, pr, pc)

    # attention: wq, wk, wv, wo, gamma_a (int8, padded)
    yield from framed(arrays["wq"], qp, dp)
    yield from framed(arrays["wk"], KVW, dp)
    yield from framed(arrays["wv"], KVW, dp)
    yield from framed(arrays["wo"], dp, qp)
    yield from framed(arrays["gamma_a"], 1, dp)
    # rope_cos, rope_sin, exp: i64 little endian
    for k in ("rope_cos", "rope_sin", "exp"):
        a = np.ascontiguousarray(arrays[k].astype("<i8"))
        yield u64(a.size)
        yield a.tobytes()
    # feed-forward: gamma_m, wg_t, wu_t, wd_t
    yield from framed(arrays["gamma_m"], 1, dp)
    yield from framed(arrays["wg_t"], dp, fp)
    yield from framed(arrays["wu_t"], dp, fp)
    yield from framed(arrays["wd_t"], fp, dp)
    # the frozen int16-out SiLU member (-3, -11): the typed FFN `act` field of every non-legacy block
    gact = silu_int16out_member(-3, -11)
    yield u64(gact.size)
    yield gact.astype("<i2").tobytes()
    # R13 accuracy data
    enc = accuracy_encode(arrays, man)
    yield ACCURACY_TAG
    yield u64(len(enc))
    yield enc


def accuracy_encode(arrays: dict, man: dict) -> bytes:
    """AccuracyPublic::encode (accuracy_public.rs)."""
    c = man["constants"]
    gm = [(int(g[0]), int(g[1])) for g in man["tables"]["act"]["group_members"]]
    out = bytearray(ACCURACY_DOMAIN)
    out += u32(len(REGISTRY_NAME)) + REGISTRY_NAME
    out += u32(len(STACK_NAME)) + STACK_NAME
    for v in (WIDTH, QW, KVW, HIDDEN):
        out += u64(v)
    # BaseShifts order: norm_tn, qkv, score, pv, ao, gate, up, product, down (u32 each); `up` is the constant 0 (Shape::accuracy_base)
    for v in (c["norm_tn"], c["sh_qkv"], c["sh_s"], c["sh_o"], c["sh_ao"], c["sh_g"], 0, c["sh_h"], c["sh_z"]):
        out += u32(int(v))
    out += i32(c["silu_member"][0]) + i32(c["silu_member"][1])
    for m in MULT_ORDER:
        a = arrays[m]
        out += u64(a.size)
        out += a.astype("<u2").tobytes()
    out += u64(len(gm))
    for ei, eo in gm:
        out += i32(ei) + i32(eo)
    ids = arrays["silu_group_ids"]
    out += u64(ids.size)
    out += ids.astype("<u8").tobytes()
    act = arrays["act"]
    for gi in range(len(gm)):
        out += u64(act.shape[1])
        out += act[gi].astype("<i2").tobytes()
    return bytes(out)


def block_digest(b3: B3, arrays: dict, man: dict) -> tuple[str, int]:
    return b3.digest(block_framed_chunks(arrays, man))


# ------------------------------------------------------------------------------------
# token_io
# ------------------------------------------------------------------------------------
def parse_policy_from_rust(classify_rs: Path) -> dict:
    """The registered policy `shieldstral-1.0-3b-moderate-sexual/1`: template ids and num_special, read from the Rust source text."""
    text = classify_rs.read_text()

    def arr(name: str) -> list[int]:
        m = re.search(r"const\s+" + name + r"\s*:\s*\[u64;\s*\d+\]\s*=\s*\[(.*?)\];", text, re.S)
        if not m:
            raise ValueError(f"{name} not found in classify.rs")
        return [int(x) for x in re.findall(r"\d+", m.group(1))]

    head, tail, q = arr("CATEGORY_TEMPLATE_HEAD"), arr("CATEGORY_TEMPLATE_TAIL"), arr("QUERY_SEXUAL")
    m = re.search(r"suffix:\s*vec!\[(\d+)\],\s*num_special:\s*(\d+),\s*yes:\s*(\d+),\s*no:\s*(\d+),\s*c:\s*(-?\d+)", text[text.index("fn policy_shieldstral_category"):])
    suffix, num_special, yes, no, cval = int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
    return {"prefix": head + q + tail, "suffix": [suffix], "num_special": num_special, "yes": yes, "no": no, "c": cval, "sha256": sha256_bytes(text.encode())}


def check_token_io(cl: Clauses, export: Path, files: dict, prof: dict, cfg: dict, policy: dict, b3: B3, lean: dict, digests: list, extra: dict, mutate: dict | None = None, hash_only_small: bool = False):
    tio = export / "token_io"
    comp_b = (tio / "complete.json").read_bytes()
    comp = json.loads(comp_b)
    files["token_io/complete.json"] = [sha256_bytes(comp_b), len(comp_b)]
    listed = set(comp["files"]) | {"complete.json"}
    cl.add("export.token_io_dir_files_exact", set(os.listdir(tio)) == listed, len(listed), None, None, "token_io holds exactly complete.json + the files it lists", None, on="directory listing")
    cl.add("export.complete_profile_sha", comp["profile_sha256"] == EXPECTED_PROFILE_SHA, 1, None, None, "complete.json profile_sha256 == pinned", None, on="complete.json")
    big = {"embedding_int16.bin"}
    for fname, esha in sorted(comp["files"].items()):
        if fname in big or (hash_only_small and fname.startswith("head_")):
            continue
        sha, n = sha256_file(tio / fname)
        files[f"token_io/{fname}"] = [sha, n]
        cl.add("export.token_io_file_sha", sha == esha, 1, None, None, "file sha256 == complete.json entry", None, on=fname)
    tj = json.loads((tio / "token_io.json").read_text())
    cj = json.loads((tio / "classifier.json").read_text())

    # ---- embedding: read once, hash (sha256 + BLAKE3 framing), min/max
    emb_meta = tj["embedding_table"]
    V, d = emb_meta["shape"]
    emb = np.fromfile(tio / "embedding_int16.bin", dtype="<i2")
    if mutate and "emb" in mutate:
        emb = emb.copy()
        emb[mutate["emb"][0]] = mutate["emb"][1]
    esha = sha256_bytes(memoryview(emb).cast("B"))
    if not (mutate and "emb" in mutate):
        files["token_io/embedding_int16.bin"] = [esha, emb.nbytes]
        cl.add("export.token_io_file_sha", esha == comp["files"]["embedding_int16.bin"] == emb_meta["sha256"], 1, None, None, "embedding sha256 == complete.json == token_io.json", None, on="embedding_int16.bin")
    cl.add("InPublic.Valid.shape", emb_meta["dtype"] == "int16" and (V, d) == (V_EXPECTED, WIDTH) and emb.size == V * d, 1, V, V, "embedding is int16 [V=131072, d=3072]", None, on="token_io.json embedding_table + file size")
    cl.add("InPublic.Valid.V1", 2 <= V, 1, V, V, "2 <= V", None, lean="V1", on="token_io.json embedding_table.shape[0]")
    cl.add("InPublic.Valid.V2", V <= (1 << 17), 1, V, V, "V <= 2^17", None, lean="V2", on="token_io.json embedding_table.shape[0]")
    bos = int(tj["bos"])
    cl.add("InPublic.Valid.bos", bos < V and bos == int(cj["bos"]) == int(prof["token_io_parameters"]["bos"]), 1, bos, bos, "bos < V (and equal in token_io.json, classifier.json, profile.json)", None, lean="bos", on="token_io.json bos")
    emin, emax = int(emb.min()), int(emb.max())
    cl.add("InPublic.Valid.emb", -(1 << 15) <= emin and emax <= (1 << 15) - 1, emb.size, emin, emax, "int16 range (holds by the file's dtype; extremes reported)", None, lean="emb", on="embedding_int16.bin")
    pmax = max(policy["prefix"] + policy["suffix"])
    cl.add("InPublic.Valid.kap", pmax < V and len(policy["prefix"]) == 72 and len(policy["suffix"]) == 1, len(policy["prefix"]) + len(policy["suffix"]), min(policy["prefix"] + policy["suffix"]), pmax,
           "every template id < V (policy shieldstral-1.0-3b-moderate-sexual/1, read from classify.rs text; lengths 72 + 1 as in the exported config JSON)", None, lean="kap", on="NO FILE: Rust source constants CATEGORY_TEMPLATE_HEAD/QUERY_SEXUAL/CATEGORY_TEMPLATE_TAIL + suffix")
    cl.add("InPublic.Valid.ns", policy["num_special"] < V and policy["num_special"] == int(cfg["p0"]["embedding_fold"]["num_special"]), 1, policy["num_special"], policy["num_special"], "ns < V (ns = num_special = 1000)", None, lean="ns", on="NO FILE: Rust Policy.num_special, equal to the exported config JSON p0.embedding_fold.num_special")
    # emb_digest
    emb_chunks = [EMB_DOMAIN, u64(V), u64(d)]
    raw = memoryview(emb).cast("B")

    def emb_stream():
        yield from emb_chunks
        step = 64 << 20
        for o in range(0, len(raw), step):
            yield raw[o : o + step]

    hx, nb = b3.digest(emb_stream())
    digests.append({"name": "emb_digest", "recomputed": hx, "expected": lean["emb"].hex(), "match": hx == lean["emb"].hex(), "framed_bytes": nb, "lean": "jP0EmbeddingDigestBytes", "config_json": cfg["p0"]["embedding_digest_hex"]})
    del emb, raw

    # ---- margin vector and OUT-C scalars
    mv = cj["margin_vector"]
    marg = np.fromfile(tio / mv["file"], dtype="<i2")
    if mutate and "margin" in mutate:
        marg = marg.copy()
        marg[mutate["margin"][0]] = mutate["margin"][1]
    msha = sha256_bytes(memoryview(marg).cast("B"))
    if not (mutate and "margin" in mutate):
        cl.add("export.margin_sha", msha == mv["sha256"] == comp["files"][mv["file"]], 1, None, None, "margin_int16.bin sha256 == classifier.json == complete.json", None, on="margin_int16.bin")
    n = marg.size
    cl.add("OutCPublic.Valid.shape", n == WIDTH and mv["dtype"] == "int16" and mv["shape"] == [WIDTH], 1, n, n, "margin vector int16 [3072]", None, on="classifier.json margin_vector + file size")
    wmn, wmx = int(marg.min()), int(marg.max())
    cl.add("OutCPublic.Valid.w", wmn >= -32767 and wmx <= 32767, n, wmn, wmx, "|w| <= 32767 (so -32768 refused)", None, lean="w (wDelta)", on="margin_int16.bin")
    fn = cj["final_norm"]
    cfn = cfg["p0"]["embedding_fold"]["final_norm"]
    cthr = int(cj["threshold_c"])
    limbs = int(re.search(r"byte-limbs=(\d+)", cfg["params_ascii_source"]).group(1))
    same = (int(fn["g0"]), int(fn["cn"]), int(fn["tn"]), int(fn["ceps"])) == (cfn["g0"], cfn["cn"], cfn["tn"], cfn["ceps"]) == (127, 1024, 10, 2439) and cthr == int(cfg["p0"]["embedding_fold"]["margin_threshold_c"]) == 0
    cl.add("OutCPublic.Valid.scalars_match_config", same and limbs == 5, 6, None, None, "classifier.json final_norm/c == the exported config JSON parameter line (g0 127, cn 1024, ceps 2439, tn 10, c 0, byte-limbs 5)", None, on="classifier.json, the exported config JSON p0 + params_ascii")
    cl.add("OutCPublic.Valid.c", abs(cthr) <= (1 << 33), 1, cthr, cthr, "|c| <= 2^33", None, lean="c", on="classifier.json threshold_c")
    cl.add("OutCPublic.Valid.g0a", 1 <= int(fn["g0"]), 1, fn["g0"], fn["g0"], "1 <= g0", None, lean="g0a", on="classifier.json final_norm.g0")
    cl.add("OutCPublic.Valid.g0b", int(fn["g0"]) <= 127, 1, fn["g0"], fn["g0"], "g0 <= 127", None, lean="g0b", on="classifier.json final_norm.g0")
    cl.add("OutCPublic.Valid.cna", 1 <= int(fn["cn"]), 1, fn["cn"], fn["cn"], "1 <= cn", None, lean="cna", on="classifier.json final_norm.cn")
    cl.add("OutCPublic.Valid.cnb", int(fn["cn"]) <= (1 << 20), 1, fn["cn"], fn["cn"], "cn <= 2^20", None, lean="cnb", on="classifier.json final_norm.cn")
    cl.add("OutCPublic.Valid.cepsa", 1 <= int(fn["ceps"]), 1, fn["ceps"], fn["ceps"], "1 <= ceps", None, lean="cepsa", on="classifier.json final_norm.ceps")
    cl.add("OutCPublic.Valid.cepsb", int(fn["ceps"]) <= (1 << 40), 1, fn["ceps"], fn["ceps"], "ceps <= 2^40", None, lean="cepsb", on="classifier.json final_norm.ceps")
    cl.add("OutCPublic.Valid.tn", 0 <= int(fn["tn"]) <= 16, 1, fn["tn"], fn["tn"], "tn <= 16", None, lean="tn", on="classifier.json final_norm.tn")
    marg_max = n * 127 * 32767
    cl.add("OutCPublic.Valid.win", marg_max + (1 << 33) + 1 <= (1 << (8 * limbs)), 1, limbs, limbs, "marginMax n + 2^33 + 1 <= 2^(8 limbs), limbs = 5, n = 3072", None, lean="win", on="n from margin file, limbs from the exported config JSON parameter line (byte-limbs=5)")
    cl.add("OutCPublic.Valid.nowrap", (1 << (8 * limbs)) + marg_max + (1 << 33) + 1 < GOLDILOCKS_P, 1, limbs, limbs, "2^(8 limbs) + marginMax n + 2^33 + 1 < gP", None, lean="nowrap", on="same")
    wd_chunks = [W_DOMAIN, u64(n), marg.astype("<i2").tobytes()]
    hx, nb = b3.digest(iter(wd_chunks))
    digests.append({"name": "w_digest", "recomputed": hx, "expected": lean["w"].hex(), "match": hx == lean["w"].hex(), "framed_bytes": nb, "lean": "jP0WeightsDigestBytes", "config_json": cfg["p0"]["weights_digest_hex"]})
    extra["token_io"] = {"V": V, "d": d, "bos": bos, "limbs": limbs, "final_norm": fn, "threshold_c": cthr}


# ------------------------------------------------------------------------------------
# main run
# ------------------------------------------------------------------------------------
def run_full(args) -> int:
    t0 = time.monotonic()
    export: Path = args.export
    lean = parse_lean_constants(args.lean)
    cfg = json.loads(args.config.read_text())
    cfg["params_ascii_source"] = next(v for k, v in _walk(cfg) if k == "params_ascii")
    b3 = B3(args.b3)
    policy = parse_policy_from_rust(args.classify_rs)
    files: dict[str, list] = {}
    checks: list[tuple[str, bool]] = []
    cl = Clauses()
    digests: list[dict] = []
    extra: dict = {}

    pb = (export / "profile.json").read_bytes()
    psha = sha256_bytes(pb)
    files["profile.json"] = [psha, len(pb)]
    checks.append(("profile.json sha256 pinned", psha == EXPECTED_PROFILE_SHA))
    prof = json.loads(pb)
    checks.append(("profile metadata", prof["T"] == 128 and prof["accuracy_stack"] == "low-h24-v1" and prof["geometry"] == "shieldstral-3b-t128" and len(prof["layers"]) == NUM_LAYERS))
    checks.append(("export_dir_entries_exact", set(os.listdir(export)) == {"profile.json", "rotation_sign.bin", "token_io"} | {f"layer_{i:02d}" for i in range(NUM_LAYERS)}))
    rsha, rn = sha256_file(export / "rotation_sign.bin")
    files["rotation_sign.bin"] = [rsha, rn]
    checks.append(("rotation_sign.bin sha256 == profile rotation.sign_sha256", rsha == prof["metadata_out_of_proof"]["rotation"]["sign_sha256"]))

    layer_facts = []
    for idx, entry in enumerate(prof["layers"]):
        checks.append((f"layer {idx} index", entry["layer"] == idx and entry["dir"] == f"layer_{idx:02d}"))
        man, arrays = load_layer(export, entry, files, checks)
        facts = check_block(cl, idx, man, arrays)
        hx, nb = block_digest(b3, arrays, man)
        exp_hex = lean["blocks"][idx].hex()
        digests.append({"name": f"block_digest[{idx}]", "recomputed": hx, "expected": exp_hex, "match": hx == exp_hex, "framed_bytes": nb, "lean": f"jP0BlockDigestsBytes[{idx}]",
                        "config_json": cfg["r0"]["blocks"][idx]["load_digest_hex"] if isinstance(cfg.get("r0"), dict) else None})
        layer_facts.append({"layer": idx, **facts})
        print(f"layer {idx:02d}: digest {'OK' if hx == exp_hex else 'MISMATCH'}  clauses {'ok' if all(v['pass'] for v in cl.items.values()) else 'FAIL'}", flush=True)
        del arrays

    check_token_io(cl, export, files, prof, cfg, policy, b3, lean, digests, extra)

    cert = build_certificate(args, files, checks, cl, digests, lean, cfg, policy, prof, layer_facts, extra, time.monotonic() - t0)
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(cert, separators=(",", ":"), sort_keys=True) + "\n")
    print_summary(cert)
    print(f"elapsed {time.monotonic() - t0:.1f} s (not part of the certificate)")
    return 0 if cert["verdict"] == "PASS" else 1


def _walk(o, key=None):
    if isinstance(o, dict):
        for k, v in o.items():
            yield k, v
            yield from _walk(v)
    elif isinstance(o, list):
        for v in o:
            yield from _walk(v)


def build_certificate(args, files, checks, cl, digests, lean, cfg, policy, prof, layer_facts, extra, secs):
    ndig = sum(1 for d in digests if d["match"])
    verdict_ok = cl.all_pass() and ndig == 28 and len(digests) == 28 and all(ok for _, ok in checks)
    bad_checks = [n for n, ok in checks if not ok]
    return {
        "schema": "zk60-j-prod-cert/1",
        "verdict": "PASS" if verdict_ok else "FAIL",
        "d62_hygiene": "hashes, counts, extreme values and verdicts only; no weight, table or embedding value beyond min/max",
        "script": {"path": "scripts/zk60_check_j_prod_cert.py", "sha256": sha256_bytes(Path(__file__).read_bytes())},
        "lean_constants_file": {"path": str(args.lean.relative_to(REPO)), "sha256": lean["sha256"]},
        "config_json": {"path": str(args.config.relative_to(REPO)), "sha256": sha256_bytes(args.config.read_bytes())},
        "rust_source_read": {"path": str(args.classify_rs.relative_to(REPO)), "sha256": policy["sha256"]},
        "b3_example": {"name": "zk60_b3sum", "sha256": sha256_bytes(args.b3.read_bytes())},
        "profile_sha256_pinned": EXPECTED_PROFILE_SHA,
        "input_files": {"count": len(files), "total_bytes": sum(v[1] for v in files.values()), "sha256_and_bytes": files},
        "file_checks": {"total": len(checks), "failed": bad_checks},
        "digests": {"total": len(digests), "matched": ndig, "entries": digests},
        "clauses": {"all_pass": cl.all_pass(), "failed": cl.failed(), "items": cl.items},
        "layers": layer_facts,
        "token_io": extra.get("token_io"),
        "not_covered": [
            "BlockShape.Valid beyond the manifest-visible constants (sq..sdown shifts, window, wrho are derived from the Rust Shape, not from files)",
            "InPublic.Valid.isT and kap/ns have no data-file counterpart: they come from the Rust policy constants (read from classify.rs text)",
            "head_int8_perrow.bin, head_mult12.bin, head_row_scales_f64.bin: hashed against complete.json but not used by the J classifier statement (OUT-C, not OUT)",
        ],
    }


def print_summary(cert: dict):
    d = cert["digests"]
    print(f"[{cert['verdict']}] digests {d['matched']}/{d['total']} match; clauses all_pass={cert['clauses']['all_pass']} "
          f"({len(cert['clauses']['items'])} clause keys); files {cert['input_files']['count']} "
          f"({cert['input_files']['total_bytes']:,} bytes); file checks failed: {len(cert['file_checks']['failed'])}")
    for k in cert["clauses"]["failed"]:
        print("  FAIL clause", k, cert["clauses"]["items"][k]["failing_layers"])
    for d_ in cert["digests"]["entries"]:
        if not d_["match"]:
            print("  FAIL digest", d_["name"])
    for n in cert["file_checks"]["failed"][:20]:
        print("  FAIL file check", n)


# ------------------------------------------------------------------------------------
# self-test: negative controls, in memory only
# ------------------------------------------------------------------------------------
def run_self_test(args) -> int:
    t0 = time.monotonic()
    export: Path = args.export
    lean = parse_lean_constants(args.lean)
    cfg = json.loads(args.config.read_text())
    cfg["params_ascii_source"] = next(v for k, v in _walk(cfg) if k == "params_ascii")
    b3 = B3(args.b3)
    policy = parse_policy_from_rust(args.classify_rs)
    prof = json.loads((export / "profile.json").read_bytes())
    files: dict = {}
    checks: list = []
    man, arrays = load_layer(export, prof["layers"][0], files, checks)
    expected0 = lean["blocks"][0].hex()
    results = []

    def trial(label, mutate_fn, expect_clause_fail: str | None, expect_digest_fail: bool):
        arr = {k: v.copy() if k in ("wq", "wd_t", "m_q", "wv") else v for k, v in arrays.items()}
        if mutate_fn:
            mutate_fn(arr)
        cl = Clauses()
        check_block(cl, 0, man, arr)
        hx, _ = block_digest(b3, arr, man)
        clause_failed = cl.failed()
        digest_failed = hx != expected0
        ok = (clause_failed == [] if expect_clause_fail is None else expect_clause_fail in clause_failed) and digest_failed == expect_digest_fail
        results.append({"control": label, "clauses_failed": clause_failed, "digest_matches_lean": not digest_failed, "as_expected": ok})
        print(f"{label}: clauses failed {clause_failed}; digest {'differs' if digest_failed else 'matches'}; {'OK' if ok else 'UNEXPECTED'}", flush=True)

    trial("baseline (layer 0 unmutated)", None, None, False)

    def m1(a): a["wq"][0, 0] = -128
    trial("one int8 weight (wq[0,0]) = -128", m1, "BlockPublic.Valid.wq", True)

    def m2(a): a["m_q"][0] = (1 << 14) + 1
    trial("one multiplier (m_q[0]) = 2^14 + 1", m2, "BlockPublic.Valid.mq", True)

    def m3(a):
        v = int(a["wd_t"][5, 7])
        a["wd_t"][5, 7] = v + 1 if v < 127 else v - 1
    trial("one in-range data byte (wd_t[5,7]) changed by 1", m3, None, True)

    # token_io controls: margin vector and embedding
    cl = Clauses(); digs: list = []; extra: dict = {}
    files2: dict = {}
    check_token_io(cl, export, files2, prof, cfg, policy, b3, lean, digs, extra, hash_only_small=True)
    base_ok = cl.all_pass() and all(d["match"] for d in digs)
    results.append({"control": "baseline token_io", "clauses_failed": cl.failed(), "digest_matches_lean": all(d["match"] for d in digs), "as_expected": base_ok})
    print(f"baseline token_io: clauses failed {cl.failed()}; digests {[d['match'] for d in digs]}; {'OK' if base_ok else 'UNEXPECTED'}", flush=True)
    cl = Clauses(); digs = []
    check_token_io(cl, export, {}, prof, cfg, policy, b3, lean, digs, {}, mutate={"margin": (0, -32768)}, hash_only_small=True)
    ok = "OutCPublic.Valid.w" in cl.failed() and not digs[1]["match"]
    results.append({"control": "margin[0] = -32768", "clauses_failed": cl.failed(), "digest_matches_lean": digs[1]["match"], "as_expected": ok})
    print(f"margin[0] = -32768: clauses failed {cl.failed()}; w_digest {'matches' if digs[1]['match'] else 'differs'}; {'OK' if ok else 'UNEXPECTED'}", flush=True)
    cl = Clauses(); digs = []
    check_token_io(cl, export, {}, prof, cfg, policy, b3, lean, digs, {}, mutate={"emb": (123456, 1)}, hash_only_small=True)
    ok = not digs[0]["match"]
    results.append({"control": "one embedding word changed", "clauses_failed": cl.failed(), "digest_matches_lean": digs[0]["match"], "as_expected": ok})
    print(f"one embedding word changed: emb_digest {'matches' if digs[0]['match'] else 'differs'}; {'OK' if ok else 'UNEXPECTED'}", flush=True)

    all_ok = all(r["as_expected"] for r in results)
    out = {"schema": "zk60-j-prod-cert-selftest/1", "verdict": "PASS" if all_ok else "FAIL", "in_memory_only": True,
           "script_sha256": sha256_bytes(Path(__file__).read_bytes()), "controls": results}
    if args.json_out_set:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(out, indent=1, sort_keys=True) + "\n")
    print(f"[{out['verdict']}] self-test: {sum(r['as_expected'] for r in results)}/{len(results)} controls behaved as expected (in memory only)")
    return 0 if all_ok else 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="External certificate checker for the J v2 production export (D113 (3)).")
    ap.add_argument("--export", type=Path, default=DEFAULT_EXPORT, help="production export directory (read only)")
    ap.add_argument("--lean", type=Path, default=DEFAULT_LEAN)
    ap.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    ap.add_argument("--classify-rs", type=Path, default=DEFAULT_CLASSIFY_RS)
    ap.add_argument("--b3", type=Path, default=DEFAULT_B3, help="built zk60_b3sum example")
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--self-test", action="store_true", help="run the in-memory negative controls (layer 0, margin vector, embedding)")
    args = ap.parse_args(argv)
    args.json_out_set = args.json_out is not None
    if args.json_out is None:
        args.json_out = Path("j_prod_cert.json")
    if not args.b3.is_file():
        print(f"FAIL: zk60_b3sum not built: {args.b3}", file=sys.stderr)
        return 2
    return run_self_test(args) if args.self_test else run_full(args)


if __name__ == "__main__":
    raise SystemExit(main())
