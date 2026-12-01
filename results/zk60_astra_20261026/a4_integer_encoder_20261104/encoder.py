"""Development integer Pixtral blocks: full attention and public axial RoPE.

Reuses the scalar calibration and integer block relations from the existing
reference, with explicit isolated adaptations. This is not a native profile.
"""
import ast
import inspect
import math
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "a7_a8_mac_20261104/tools"))
import tlcalib as tc
sys.path.insert(0, str(HERE.parent / "a4_vision_reference"))
import vision_ref as R

GEO = tc.Geo(d=1024, f=4096, H=16, KV=16, dh=64, eps=1e-5, theta=10000.)


def stable_silu_scalar(x):
    return x / (1. + math.exp(-x)) if x >= 0 else x * math.exp(x) / (1. + math.exp(x))


def adapted(function, changes, extra=None):
    source = inspect.getsource(function)
    for old, new in changes:
        assert source.count(old) == 1, old
        source = source.replace(old, new)
    namespace = dict(vars(tc))
    namespace.update(extra or {})
    exec(compile(source, "<isolated-pixtral-" + function.__name__ + ">", "exec"), namespace)
    return namespace[function.__name__], source


# The full support is the intended image relation. All range/remainder checks,
# signed rounding, integer products and trace sites remain in the copied body.
integer_block, INTEGER_SOURCE = adapted(tc.i_block, [
    ("tri = np.tril(np.ones((T, T), dtype=bool))", "tri = np.ones((T, T), dtype=bool)")])

# DESIGN 2.2/2.6 permits an explicitly reviewed F_P=12 image candidate. This
# only removes the old toy-profile admission check, not any numeric range check.
calibrate_block, CALIBRATION_SOURCE = adapted(tc.calibrate_layer, [
    ("if opt.f_p != Native.F_P or sh_u != 0:", "if opt.f_p != 12 or sh_u != 0:"),
    ("abs((i - 128) * s_g8 / (1.0 + math.exp(-(i - 128) * s_g8)))",
     "abs(stable_silu_scalar((i - 128) * s_g8))")], {"stable_silu_scalar": stable_silu_scalar})


class Refusal(ValueError):
    pass


class StrictRecorder(tc.Rec):
    def check(self, site, val, lo, hi, seq0, clamp=True, extra_bad=None):
        result = super().check(site, val, lo, hi, seq0, clamp=False, extra_bad=extra_bad)
        if self.sites[site]["violations"]:
            raise Refusal(site)
        return result


def rope(rows=16, cols=16, head_dim=64, fractional_bits=7):
    if rows < 1 or cols < 1 or head_dim % 4 or fractional_bits != 7:
        raise ValueError("axial RoPE geometry/class")
    c, s = R.rope_tables(rows, cols, head_dim)
    half = head_dim // 2
    return tuple(np.floor(a[:, :half].astype(np.float64) * (1 << fractional_bits) + .5).astype(np.int64)
                 for a in (c, s))


def weights(reader, layer):
    if not 0 <= layer < 24:
        raise ValueError("vision layer index")
    prefix = f"vision_tower.transformer.layers.{layer}."
    value = {"input_layernorm.weight": reader.get(prefix + "attention_norm.weight", (1024,)),
             "post_attention_layernorm.weight": reader.get(prefix + "ffn_norm.weight", (1024,))}
    for name in "qkvo":
        value[f"self_attn.{name}_proj.weight"] = reader.get(prefix + f"attention.{name}_proj.weight", (1024, 1024))
    for name, shape in (("gate", (4096, 1024)), ("up", (4096, 1024)), ("down", (1024, 4096))):
        value[f"mlp.{name}_proj.weight"] = reader.get(prefix + f"feed_forward.{name}_proj.weight", shape)
    return value


def float_block(x, w, stats=None):
    """Canonical 224px reference arithmetic, including original SiLU order."""
    if x.shape != (256, 1024) or x.dtype != np.float32:
        raise ValueError("canonical vision block geometry")
    xhat_a = R.rms(x, np.ones(1024, np.float32))
    norm = R.rms(x, w["input_layernorm.weight"])
    q, k, v = [(norm @ w[f"self_attn.{name}_proj.weight"].T).reshape(256, 16, 64).transpose(1, 0, 2)
               for name in ("q", "k", "v")]
    c, s = R.rope_tables()
    qr, kr = R.rotate(q, c, s), R.rotate(k, c, s)
    raw = qr @ kr.transpose(0, 2, 1)
    score = raw * np.float32(64**-.5)
    probability = np.exp(score - score.max(axis=-1, keepdims=True))
    probability /= probability.sum(axis=-1, keepdims=True)
    o = (probability @ v).transpose(1, 0, 2).reshape(256, 1024)
    ao = o @ w["self_attn.o_proj.weight"].T
    x1 = x + ao
    xhat_m = R.rms(x1, np.ones(1024, np.float32))
    norm = R.rms(x1, w["post_attention_layernorm.weight"])
    gate = norm @ w["mlp.gate_proj.weight"].T
    up = norm @ w["mlp.up_proj.weight"].T
    activated = gate * np.exp(-np.logaddexp(np.float32(0), -gate))
    hidden = activated * up
    z = hidden @ w["mlp.down_proj.weight"].T
    x2 = x1 + z
    if stats is not None:
        def update(name, value):
            stats[name] = np.maximum(stats[name], value) if name in stats else value
        update("xhat_a_ch", np.abs(xhat_a).max(0))
        update("xhat_m_ch", np.abs(xhat_m).max(0))
        pair = lambda value: float(np.sqrt(value[..., :32]**2 + value[..., 32:]**2).max())
        for name, value in (("x", x), ("x1", x1), ("x2", x2), ("ao", ao), ("z", z),
                            ("q", q), ("k", k), ("v", v), ("qr", qr), ("kr", kr),
                            ("raw_all", raw), ("raw_causal", raw), ("o", o),
                            ("gate", gate), ("up", up), ("h", hidden)):
            update(name, float(np.abs(value).max()))
        update("q_pair", pair(q))
        update("k_pair", pair(k))
    return x2


def run_integer(x, profile, trace=None):
    x = np.asarray(x)
    if x.shape != (256, 1024) or x.dtype.kind not in "iu" or x.min() < -32768 or x.max() > 32767:
        raise ValueError("canonical integer block input")
    rec = StrictRecorder(1)
    output = integer_block(x.astype(np.int64)[None], profile, rope(), rec, clamp=False, trace=trace, g=GEO)[0]
    assert output.min() >= -32768 and output.max() <= 32767 and not any(rec.first)
    return output.astype(np.int16), rec
