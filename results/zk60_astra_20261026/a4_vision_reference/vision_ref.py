"""A4: streamed float32 Pixtral encoder/projector for canonical 224px RGB8.

Independent NumPy arithmetic; no torch/transformers import. This is a numerical
reference, not an integer model, classifier verdict, or proof. The public BF16
checkpoint is promoted exactly to float32, one tensor/layer at a time.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import struct

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CHECKPOINT = HERE.parent / "mac_export_recovery/checkpoint/model.safetensors"
CHECKPOINT_SHA = "87753e30c8c321da478b83bbabebcd813cc9b3d0cee5c5b3d64349a8ee4172f7"
MODEL_FILES = ROOT / "results/zk60_shieldstral_prep_20261021/model_files"
PREPROCESS = ROOT / "apps/proven-media/proven_media/image_preprocess.py"
EPS = np.float32(1e-5)
D, HEADS, HD, FF, LAYERS = 1024, 16, 64, 4096, 24


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


class Weights:
    """Read authenticated public tensors without mapping the full checkpoint."""

    def __init__(self, path=CHECKPOINT, expected_sha=CHECKPOINT_SHA):
        self.f = Path(path).open("rb")
        try:
            self.initial = os.fstat(self.f.fileno())
            if hashlib.file_digest(self.f, "sha256").hexdigest() != expected_sha:
                raise ValueError("checkpoint SHA256 mismatch")
            self.f.seek(0)
            length = struct.unpack("<Q", self.f.read(8))[0]
            if not 2 <= length <= 1 << 20:
                raise ValueError("invalid safetensors header length")
            self.header = json.loads(self.f.read(length))
            self.start = 8 + length
            self.check_unchanged()
        except BaseException:
            self.f.close()
            raise

    def check_unchanged(self):
        now = os.fstat(self.f.fileno())
        fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")
        if any(getattr(now, k) != getattr(self.initial, k) for k in fields):
            raise ValueError("checkpoint changed during read")

    def get(self, key, shape):
        self.check_unchanged()
        meta = self.header[key]
        lo, hi = meta["data_offsets"]
        size = math.prod(shape) * 2
        if (meta["dtype"] != "BF16" or meta["shape"] != list(shape)
                or not 0 <= lo <= hi <= self.initial.st_size - self.start
                or hi - lo != size):
            raise ValueError("unexpected tensor: " + key)
        self.f.seek(self.start + lo)
        data = self.f.read(size)
        self.check_unchanged()
        if len(data) != size:
            raise ValueError("truncated tensor: " + key)
        bits = np.frombuffer(data, dtype="<u2").astype("<u4") << 16
        value = bits.view("<f4").reshape(shape)
        if not np.isfinite(value).all():
            raise ValueError("nonfinite tensor: " + key)
        return value

    def close(self):
        self.f.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


def canonical_canvas(raw: bytes, width: int, height: int) -> bytes:
    spec = importlib.util.spec_from_file_location("a4_image_preprocess", PREPROCESS)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.letterbox_rgb8(raw, width, height)


def normalized_pixels(canvas: bytes) -> np.ndarray:
    if len(canvas) != 224 * 224 * 3:
        raise ValueError("expected canonical 224x224 RGB8 canvas")
    processor = json.loads((MODEL_FILES / "processor_config.json").read_text())["image_processor"]
    pixels = np.frombuffer(canvas, np.uint8).reshape(224, 224, 3).astype(np.float32)
    pixels *= np.float32(processor["rescale_factor"])
    pixels -= np.array(processor["image_mean"], dtype=np.float32)
    pixels /= np.array(processor["image_std"], dtype=np.float32)
    return pixels


def patches(pixels: np.ndarray) -> np.ndarray:
    """[row, col, channel, patch_y, patch_x], matching Conv2d weights."""
    if pixels.shape != (224, 224, 3):
        raise ValueError("expected HWC canonical canvas")
    return pixels.reshape(16, 14, 16, 14, 3).transpose(0, 2, 4, 1, 3).reshape(256, 588)


def rms(x, weight):
    variance = np.mean(x * x, axis=-1, keepdims=True, dtype=np.float32)
    return (x * (np.float32(1) / np.sqrt(variance + EPS))) * weight


def rope_tables(rows=16, cols=16, head_dim=HD):
    if head_dim % 4:
        raise ValueError("axial RoPE needs a multiple of four")
    freq = np.float32(1) / (np.float32(10000) ** (np.arange(0, head_dim, 2, dtype=np.float32) / head_dim))
    yy, xx = np.indices((rows, cols), dtype=np.float32)
    half = np.concatenate((yy.reshape(-1, 1) * freq[::2], xx.reshape(-1, 1) * freq[1::2]), axis=-1)
    full = np.concatenate((half, half), axis=-1)
    return np.cos(full), np.sin(full)


def rotate(x, cos, sin):
    half = x.shape[-1] // 2
    return x * cos + np.concatenate((-x[..., half:], x[..., :half]), axis=-1) * sin


def merge_patches(x, rows=16, cols=16):
    """2x2 unfold in (channel, dy, dx) order; learned linear follows this."""
    if rows % 2 or cols % 2 or x.shape[0] != rows * cols:
        raise ValueError("patch grid must have even dimensions and exact coverage")
    d = x.shape[-1]
    return x.reshape(rows // 2, 2, cols // 2, 2, d).transpose(0, 2, 4, 1, 3).reshape(-1, d * 4)


def gelu(x):
    # math.erf avoids an optional scipy dependency. The activation is exact GELU,
    # not the tanh approximation; float32 rounding may differ from Torch's kernel.
    values = np.fromiter((math.erf(float(v) / math.sqrt(2)) for v in x.flat),
                         dtype=np.float32, count=x.size).reshape(x.shape)
    return (np.float32(0.5) * x) * (np.float32(1) + values)


def _emit(trace, name, x):
    if not np.isfinite(x).all():
        raise ValueError("nonfinite activation: " + name)
    if trace is not None:
        trace(name, x)
    return x


def forward(canvas: bytes, weights: Weights, trace=None):
    """Return 64x3072 projected embeddings, row-major, without break tokens."""
    get = weights.get
    x = patches(normalized_pixels(canvas)) @ get("vision_tower.patch_conv.weight", (D, 3, 14, 14)).reshape(D, -1).T
    _emit(trace, "patch_conv", x)
    x = _emit(trace, "ln_pre", rms(x, get("vision_tower.ln_pre.weight", (D,))))
    cos, sin = rope_tables()
    for layer in range(LAYERS):
        prefix = f"vision_tower.transformer.layers.{layer}."
        norm = rms(x, get(prefix + "attention_norm.weight", (D,)))
        q, k, v = [(norm @ get(prefix + "attention." + name + "_proj.weight", (D, D)).T)
                   .reshape(256, HEADS, HD).transpose(1, 0, 2) for name in ("q", "k", "v")]
        q, k = rotate(q, cos, sin), rotate(k, cos, sin)
        score = (q @ k.transpose(0, 2, 1)) * np.float32(HD ** -0.5)
        probability = np.exp(score - score.max(axis=-1, keepdims=True))
        probability /= probability.sum(axis=-1, keepdims=True)
        attn = (probability @ v).transpose(1, 0, 2).reshape(256, D)
        x = x + attn @ get(prefix + "attention.o_proj.weight", (D, D)).T
        norm = rms(x, get(prefix + "ffn_norm.weight", (D,)))
        gate = norm @ get(prefix + "feed_forward.gate_proj.weight", (FF, D)).T
        # logaddexp implements sigmoid without an overflow at large negative x.
        activated = gate * np.exp(-np.logaddexp(np.float32(0), -gate))
        hidden = activated * (norm @ get(prefix + "feed_forward.up_proj.weight", (FF, D)).T)
        x = _emit(trace, f"layer_{layer:02d}", x + hidden @ get(prefix + "feed_forward.down_proj.weight", (D, FF)).T)
    prefix = "multi_modal_projector."
    x = _emit(trace, "projector_norm", rms(x, get(prefix + "norm.weight", (D,))))
    x = _emit(trace, "patch_merger", merge_patches(x) @ get(prefix + "patch_merger.merging_layer.weight", (D, 4 * D)).T)
    x = _emit(trace, "linear_1", x @ get(prefix + "linear_1.weight", (3072, D)).T)
    x = _emit(trace, "gelu", gelu(x))
    x = _emit(trace, "linear_2", x @ get(prefix + "linear_2.weight", (3072, 3072)).T)
    weights.check_unchanged()
    return x
