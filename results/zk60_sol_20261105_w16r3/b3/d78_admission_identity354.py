"""Source301public synthetic preimages at its three exact geometries.

No captured model/table array is an input. Rows are generated in RAM. Larger
block preimages exceed the qualified183worker's128MiB input bound; preparing
their SHA-256s does not establish their BLAKE3/model identity or native parity.
Only the fixed Shieldstral YaRN transform and untied synthetic records are
supported here. Production checkpoint/tied-model admission remains separate.
"""
import copy
import hashlib
import math
import struct

from d78_fixture_identity292 import (BASE_NAMES, CAL_UNSIGNED, CAL_SIGNED, COVERAGE, DOMAIN, SCHEMA,
                                    ZERO32, encode_model as unscaled_encoding, packed, uint, sint,
                                    sha_chunks, word_chunks)
from d78_schedule256 import fixture_calibration, calibration
from d78_alignment263 import public_fixture_activation, derive_alignment, scaled_table
from d78_block_geometry230 import registered_shape
from d78_public_transcript186 import require

RUNG = "hashline-zk-mr1/private-block-rung-lh-t32-w16r3-d/1"
SHIELD = "hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16r3/1"
LLAMA = "hashline-zk-mr1/private-block-llama-3-8b-t128-lh-w16r3/1"
RUNS = {RUNG: "hashline-zk-mr1/private-token-io-run-rung-lh-t32-w16r3-dev/1",
        SHIELD: "hashline-zk-mr1/private-run-shieldstral-3b-t128-lowh24-w16r3-t/2",
        LLAMA: "hashline-zk-mr1/private-run-llama-3-8b-t128-lh-w16r3-tst/2"}
YARN = b"yarn" + struct.pack("<dQddddB", 16.0, 16384, 32.0, 1.0, 1.0, 1.0, 1)


def bits(value):
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def rope_tables(tokens, head_dim, theta, scaling):
    require(scaling in (b"none", YARN), "exact supported synthetic RoPE transform")
    require(type(tokens) is int and 1 <= tokens <= 128 and head_dim in (64, 128), "bounded synthetic RoPE geometry")
    half = head_dim // 2
    if scaling == b"none":
        inv = [math.pow(theta, -2.0 * i / head_dim) for i in range(half)]
    else:
        correction = lambda rotations: head_dim * math.log(16384.0 / (rotations * 2.0 * math.pi)) / (2.0 * math.log(theta))
        low, high = max(0.0, math.floor(correction(32.0))), min(head_dim - 1.0, math.ceil(correction(1.0)))
        if low == high:
            high += 0.001
        inv = []
        for i in range(half):
            p = math.pow(theta, 2.0 * i / head_dim)
            ramp = min(1.0, max(0.0, (i - low) / (high - low)))
            extra = 1.0 - ramp
            inv.append((1.0 / (16.0 * p)) * (1.0 - extra) + (1.0 / p) * extra)
    cos, sin = [], []
    for t in range(tokens):
        for frequency in inv:
            cos.append(math.floor(128.0 * math.cos(float(t) * frequency) + 0.5))
            sin.append(math.floor(128.0 * math.sin(float(t) * frequency) + 0.5))
    return cos, sin


def accuracy_encoding(shape, base, activation, raw):
    out = bytearray(b"zk60-low-public/v2\0")
    registry = b"shieldstral-int12-v1" if activation["registry"] == "Shieldstral" else b"standard-int12-v1"
    for value in (registry, b"low-h24-v1"):
        out += uint(len(value), 32) + value
    d, q, kv, f = shape["width"], shape["q_heads"] * shape["head_dim"], shape["kv_heads"] * shape["head_dim"], shape["hidden"]
    out += packed((d, q, kv, f), 64, False)
    out += packed((base[k] for k in BASE_NAMES), 32, False)
    out += sint(activation["base_in"], 32) + sint(activation["base_out"], 32)
    for count, maximum, site in ((q, 32, "q"), (kv, 32, "k"), (kv, 64, "v"), (d, 256, "o"), (f, 64, "g"), (f, 16, "u"), (d, 64, "d")):
        words = activation["gate_multipliers"] if site == "g" else [1 + i % maximum for i in range(count)]
        out += uint(len(words)) + packed(words, 16, False)
    out += uint(len(activation["groups"]))
    for group in activation["groups"]:
        out += packed(group, 32)
    out += uint(len(activation["ids"])) + packed(activation["ids"], 64, False)
    for table in raw:
        out += uint(len(table)) + packed(table, 16)
    return bytes(out)


def components(profile):
    require(profile in RUNS, "exact native301synthetic fixture profile")
    sh = registered_shape(profile)
    cal = fixture_calibration()
    if profile != RUNG:
        cal["tn"] = 9
    base, _, _, _, _ = calibration(cal, sh["width"])
    activation = public_fixture_activation(sh["hidden"], base)
    activation["registry"] = "Shieldstral" if profile == SHIELD else "Standard"
    aligned = derive_alignment(activation)
    theta, scaling = (1000000.0, YARN) if profile == SHIELD else (500000.0, b"none") if profile == LLAMA else (10000.0, b"none")
    cos, sin = rope_tables(sh["tokens"], sh["head_dim"], theta, scaling)
    fe = 12 if profile == RUNG else 9
    lam = 1.0 / math.sqrt(float(sh["head_dim"]))
    exp = [math.floor(float(1 << fe) * math.exp(-float(i) * lam) + 0.5) for i in range(256)]
    act = []
    for i in range(-128, 128):
        x = float(i) * 2.0 ** -3
        act.append(min(32767, max(-32767, math.floor((x / (1.0 + math.exp(-x))) / 2.0 ** -11 + 0.5))))
    raw = [list(scaled_table(activation["registry"], a, b, 1)) for a, b in activation["groups"]]
    tables = {"cos": cos, "sin": sin, "exp": exp, "act": act, "raw": raw}
    d, dp, q, qp, kv, f, fp = (sh["width"], sh["d_pad"], sh["q_heads"] * sh["head_dim"], sh["h_pad"] * sh["head_dim"], sh["kv_heads"] * sh["head_dim"], sh["hidden"], sh["f_pad"])
    require(sh["q_heads"] == sh["h_pad"], "synthetic row recipe requires identity head placement")
    words = (("wq", qp, dp, min(q, d)), ("wk", kv, dp, min(kv, d)), ("wv", kv, dp, min(kv, d)),
             ("wo", dp, qp, min(d, q)), ("gamma_a", 1, dp, d), ("gamma_m", 1, dp, d),
             ("wg_t", dp, fp, min(d, f)), ("wu_t", dp, fp, min(d, f)), ("wd_t", fp, dp, min(f, d)))
    accuracy = accuracy_encoding(sh, base, activation, raw)
    attn = [packed(tables[name], 64) for name in ("cos", "sin", "exp")]
    ff_act = packed(act, 16)
    prefix, tag = b"hashline/private-block-public/1", b"R13-accuracy"
    size = len(prefix) + sum(8 + rows * cols for _, rows, cols, _ in words)
    size += sum(8 + len(value) for value in attn) + 8 + len(ff_act) + len(tag) + 8 + len(accuracy)
    return {"profile": profile, "shape": sh, "cal": cal, "base": base, "activation": activation,
            "gate": aligned["gate"]["shift"], "theta": theta, "scaling": scaling, "f_e": fe,
            "wrho_s": 17 if profile == RUNG else 16, "tables": tables, "words": words,
            "accuracy": accuracy, "attn": attn, "ff_act": ff_act, "block_preimage_bytes": size}


def block_chunks(data):
    yield b"hashline/private-block-public/1"
    for spec in data["words"][:5]:
        yield uint(spec[1] * spec[2])
        yield from word_chunks(spec)
    for raw in data["attn"]:
        yield uint(len(raw) // 8)
        yield raw
    for spec in data["words"][5:]:
        yield uint(spec[1] * spec[2])
        yield from word_chunks(spec)
    yield uint(256)
    yield data["ff_act"]
    yield b"R13-accuracy"
    yield uint(len(data["accuracy"]))
    yield data["accuracy"]


def record_for_block(data, block_digest):
    require(type(block_digest) is bytes and len(block_digest) == 32, "externally computed BLAKE3blockdigest required")
    sh, cal = data["shape"], data["cal"]
    unsigned = (cal["tn"], 24, cal["sh_qkv"], 7, cal["sh_s"], cal["sh_o"], cal["sh_ao"], cal["sh_g"], 12, cal["sh_h"], cal["sh_z"], data["f_e"], 12, 7, data["wrho_s"])
    c = dict(zip(CAL_UNSIGNED, unsigned))
    c.update(dict(zip(CAL_SIGNED, (cal["cn_a"], cal["cn_m"], cal["ceps"], -127, 0, 0))))
    c.update({"label": "token-io-r1/synthetic", "residual-shifts": [0] * 6, "residual-unit-f64-bits": bits(1.0 / 512.0),
              "quantizer-sha256": bytes([5]) * 32, "calibration-set-sha256": bytes([6]) * 32,
              "export-profile-sha256": ZERO32, "calibration-tool-sha256": ZERO32,
              "rope-theta-f64-bits": bits(data["theta"]), "rope-scaling": data["scaling"]})
    layer = {"block_digest": block_digest, "word_sha256": [sha_chunks(word_chunks(spec)) for spec in data["words"]],
             "table_sha256": [hashlib.sha256(data["attn"][0] + data["attn"][1]).digest(), hashlib.sha256(data["attn"][2]).digest(), hashlib.sha256(b"".join(packed(t, 16) for t in data["tables"]["raw"])).digest()],
             "manifest_sha256": ZERO32, "silu_member": (data["activation"]["base_in"], data["activation"]["base_out"]),
             "exp_e_s": 0, "own": [None] * 11, "accuracy_gate_shift": data["gate"], "source_tensors": []}
    return {"schema": SCHEMA, "block_profile": data["profile"], "run_profile": RUNS[data["profile"]],
            "geometry": [sh[k] for k in ("tokens", "width", "hidden", "q_heads", "kv_heads", "head_dim", "log_cols", "inv_rate", "opened_cols")],
            "source": {"kind": "public-synthetic-recipe", "repo": "hashline/token-io-r1/synthetic", "revision": "token-io-r1",
                       "weights-sha256": ZERO32, "config-sha256": ZERO32, "parameters": 0, "layers": 2},
            "tied": None, "calibration": c, "layers": [dict(copy.deepcopy(layer), index=i) for i in range(2)], "coverage": COVERAGE}


def field(label, value):
    label = label.encode()
    return uint(len(label)) + label + uint(len(value)) + value


def encode_model(record):
    scaling = record["calibration"]["rope-scaling"]
    require(scaling in (b"none", YARN), "exact supported synthetic model RoPE encoding")
    if scaling == b"none":
        return unscaled_encoding(record)
    copy_record = copy.deepcopy(record)
    copy_record["calibration"]["rope-scaling"] = b"none"
    raw = unscaled_encoding(copy_record)
    # Parse frames instead of searching bytes inside a digest or string.
    at, insertion = 0, None
    while at < len(raw):
        first = at
        size = int.from_bytes(raw[at:at + 8], "little")
        at += 8
        label = raw[at:at + size]
        at += size
        length = int.from_bytes(raw[at:at + 8], "little")
        at += 8 + length
        require(at <= len(raw), "canonical model frame length")
        if label == b"layer-records":
            require(insertion is None, "canonical model repeated layer frame")
            insertion = first
    require(at == len(raw) and insertion is not None, "canonical model layer frame missing")
    return raw[:insertion] + field("rope-scaling", scaling) + raw[insertion:]


def reconstruct(primitive, profile):
    data = components(profile)
    block_digest = primitive.hash_chunks(block_chunks(data), data["block_preimage_bytes"])
    record = record_for_block(data, block_digest)
    return {"record": record, "model_identity": primitive.hash(DOMAIN + encode_model(record)), "block_digest": block_digest,
            "block_preimage_bytes": data["block_preimage_bytes"], "accuracy_preimage_bytes": len(data["accuracy"])}
