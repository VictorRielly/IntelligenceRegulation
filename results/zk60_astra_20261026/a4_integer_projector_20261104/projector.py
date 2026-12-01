"""Strict development projector: int8 norm/merge/GELU index, int16 output.

Follows DESIGN 2.5/2.6 geometry and remainder widths. Scales are development
calibration, not a registered native profile or the final decoder input scale.
"""
from dataclasses import dataclass
import math
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "a4_integer_frontend_v2_20261104"))
from frontend import norm, require_words


def half_up(value):
    a = np.asarray(value, np.float64)
    if not np.isfinite(a).all() or np.any(abs(a) >= 2**62):
        raise ValueError("quantizer domain")
    return np.floor(a + .5).astype(np.int64)


def merge(x, rows=16, cols=16):
    x = require_words(x, -127, 127, "merge input")
    if x.ndim != 2 or rows <= 0 or cols <= 0 or rows % 2 or cols % 2 or x.shape[0] != rows * cols:
        raise ValueError("merge geometry")
    return x.reshape(rows//2, 2, cols//2, 2, x.shape[1]).transpose(0, 2, 4, 1, 3).reshape(rows*cols//4, -1)


def product(x, weights, shift, input_bits, output_bits, remainder_bits):
    x = require_words(x, -(2**(input_bits-1)), 2**(input_bits-1)-1, "linear input")
    weights = require_words(weights, -127, 127, "linear weights")
    if x.ndim != 2 or weights.ndim != 2 or x.shape[1] != weights.shape[1]:
        raise ValueError("linear geometry")
    if type(shift) is not int or not 0 <= shift <= remainder_bits <= 24:
        raise ValueError("linear shift window")
    bound = x.shape[1] * 2**(input_bits-1) * 127
    if bound >= 2**53:
        raise OverflowError("non-exact BLAS product")
    acc = (x.astype(np.float64) @ weights.astype(np.float64).T).astype(np.int64)
    den = 2**shift
    centered = acc + den//2
    output = centered//den
    rem = centered-output*den
    require_words(output, -(2**(output_bits-1)), 2**(output_bits-1)-1, "linear output")
    if np.any(rem < 0) or np.any(rem >= den) or np.any(rem >= 2**remainder_bits):
        raise ValueError("linear remainder")
    return output, {"accumulator": acc, "remainder": rem}


def gelu_table(input_unit, output_unit):
    if not math.isfinite(input_unit) or input_unit <= 0 or not math.isfinite(output_unit) or output_unit <= 0:
        raise ValueError("GELU scale")
    values = [(i-128)*input_unit*.5*(1+math.erf((i-128)*input_unit/math.sqrt(2))) for i in range(256)]
    words = half_up(np.asarray(values)/output_unit)
    return require_words(words, -32768, 32767, "GELU table").astype(np.int16)


def calibrate_linear(weight, input_unit, output_maximum, output_bits, max_shift):
    weight = np.asarray(weight, np.float64)
    if weight.ndim != 2 or not np.isfinite(weight).all():
        raise ValueError("float weight geometry/value")
    minimum = max(float(abs(weight).max())/127., 2**-40)
    target = max(float(output_maximum)*1.25/(2**(output_bits-1)-1), 2**-40)
    shift = min(max_shift, max(0, math.ceil(math.log2(target/(input_unit*minimum)))))
    weight_unit = max(minimum, target/(input_unit*2**shift))
    words = require_words(half_up(weight/weight_unit), -127, 127, "calibrated weights").astype(np.int8)
    return words, {"shift": shift, "weight_unit": weight_unit, "input_unit": input_unit,
                   "output_unit": input_unit*weight_unit*2**shift, "output_bits": output_bits,
                   "remainder_bits": max_shift, "calibration_maximum": float(output_maximum), "margin": .25}


@dataclass
class Projector:
    gamma: np.ndarray
    merger: np.ndarray
    linear1: np.ndarray
    linear2: np.ndarray
    activation: np.ndarray
    constants: dict

    def forward(self, x):
        c = self.constants
        x = require_words(x, -32768, 32767, "projector input")
        if x.shape != (256, 1024):
            raise ValueError("canonical projector geometry")
        y, nt = norm(x, self.gamma, c["cn"], c["tn"], c["ceps"])
        require_words(y, -127, 127, "N8 output")
        merged = merge(y)
        z, mt = product(merged, self.merger, c["merge"]["shift"], 8, 8, 16)
        g, lt = product(z, self.linear1, c["linear1"]["shift"], 8, 8, 16)
        a = self.activation[g + 128].astype(np.int64)
        output, ot = product(a, self.linear2, c["linear2"]["shift"], 16, 16, 24)
        trace = {"input": x.astype(np.int16), "norm": y.astype(np.int8), "merged": merged.astype(np.int8),
                 "merge_output": z.astype(np.int8), "linear1_output": g.astype(np.int8),
                 "activated": a.astype(np.int16), "output": output.astype(np.int16)}
        for prefix, values in (("norm", nt), ("merge", mt), ("linear1", lt), ("linear2", ot)):
            trace.update({prefix+"_"+name: value for name, value in values.items()})
        return output.astype(np.int16), trace


def calibrate(inputs, input_unit, weights, float_reference):
    """Fixed six synthetic development inputs; no verdict-based selection."""
    gamma, wm, w1, w2 = weights
    gamma = gamma.astype(np.float64)
    sg = float(abs(gamma).max())/127
    g = half_up(gamma/sg)
    g = np.where((g == 0) & (gamma != 0), np.sign(gamma), g).astype(np.int64)
    require_words(g, -127, 127, "norm gain")
    effective = g*sg
    fold = np.divide(gamma, effective, out=np.zeros_like(gamma), where=effective != 0)
    maxima = 0.
    for words in inputs:
        x = words.astype(np.float32)*np.float32(input_unit)
        xhat = x*(np.float32(1)/np.sqrt(np.mean(x*x, axis=-1, keepdims=True, dtype=np.float32)+np.float32(1e-5)))
        maxima = max(maxima, float(np.max(abs(xhat.astype(np.float64)*effective))))
    target = max(maxima*1.25/127., 2**-40)
    tn, cn = 2, math.floor(sg*4*32/target)
    if not 1 <= cn <= 2**20:
        raise ValueError("projector norm Cn")
    ceps = max(1, round(1024*1e-5/input_unit**2))
    sy = sg*4*32/cn
    m, cm = calibrate_linear(wm.astype(np.float64)*np.repeat(fold, 4)[None, :], sy,
                             max(float(abs(t["merge_output"]).max()) for t in float_reference), 8, 16)
    w, c1 = calibrate_linear(w1, cm["output_unit"],
                             max(float(abs(t["linear1_output"]).max()) for t in float_reference), 8, 16)
    grid = [(i-128)*c1["output_unit"] for i in range(256)]
    sa = max(abs(x*.5*(1+math.erf(x/math.sqrt(2)))) for x in grid)/32766
    activation = gelu_table(c1["output_unit"], sa)
    d, c2 = calibrate_linear(w2, sa, max(float(abs(t["output"]).max()) for t in float_reference), 16, 24)
    constants = {"input_unit": input_unit, "cn": cn, "tn": tn, "ceps": ceps,
                 "norm_unit": sy, "gamma_unit": sg, "norm_remainder_bits": 24,
                 "norm_fold": fold.tolist(), "merge": cm, "linear1": c1, "activation_unit": sa,
                 "linear2": c2, "output_unit": c2["output_unit"], "native_profile": False}
    return Projector(g.astype(np.int8), m, w, d, activation, constants)
