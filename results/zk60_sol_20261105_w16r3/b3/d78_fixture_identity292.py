"""Independent preimages for the exact public fx_d78_rung synthetic model.

The recipe is transcribed from frozen188 test code. No capture array, checkpoint,
private input or witness is used. Matrices are generated a row at a time in RAM.
This closes fixture record/hash correspondence, not general model admission or
authorization of an external checkpoint. The encoder supports untied records
with unscaled RoPE, the only variant used here.
"""
import copy
import hashlib
import math
import struct

from d78_alignment263 import derive_alignment, public_fixture_activation, scaled_table
from d78_schedule256 import fixture_calibration, calibration
from d78_public_transcript186 import require, digest_bytes

BLOCK = "hashline-zk-mr1/private-block-rung-lh-t32-w16r3-d/1"
PROFILE = "hashline-zk-mr1/private-token-io-run-rung-lh-t32-w16r3-dev/1"
SCHEMA = "zk60-trained-model-statement/3"
DOMAIN = b"hashline/private-run/trained-model-statement/v3"
COVERAGE = "proves the hidden transformer blocks listed below and nothing else: embedding, final norm, output head and token selection are NOT covered (D13)"
GEOMETRY = (32, 384, 768, 16, 8, 64, 14, 2, 280)
GEOMETRY_NAMES = ("tokens", "width", "hidden", "q-heads", "kv-heads", "head-dim", "log-cols", "inv-rate", "opened-cols")
BASE_NAMES = ("norm_tn", "qkv", "score", "pv", "ao", "gate", "up", "product", "down")
CAL_UNSIGNED = ("norm-tn", "norm-wrho", "sh-qkv", "sh-rope", "sh-score", "sh-o", "sh-ao", "sh-gate", "sh-up", "sh-product", "sh-down", "f-e", "f-p", "f-ro", "wrho-s")
CAL_SIGNED = ("norm-cn-a", "norm-cn-m", "norm-ceps", "mask-score", "block-scale-in", "block-scale-out")
CAL_DIGESTS = ("quantizer-sha256", "calibration-set-sha256", "export-profile-sha256", "calibration-tool-sha256")
OWN_NAMES = ("sh-score-layer", "norm-tn-layer", "norm-cn-a-layer", "norm-cn-m-layer", "norm-ceps-layer", "sh-ao-layer", "sh-qkv-layer", "sh-o-layer", "sh-gate-layer", "sh-product-layer", "sh-down-layer")
ZERO32 = bytes(32)
# Stored orientation, padded dimensions and diagonal support. Every true
# diagonal has value64. Full query-head occupancy makes head_slot the identity.
WORDS = (("wq", 1024, 512, 384), ("wk", 512, 512, 384),
         ("wv", 512, 512, 384), ("wo", 512, 1024, 384),
         ("gamma_a", 1, 512, 384), ("gamma_m", 1, 512, 384),
         ("wg_t", 512, 1024, 384), ("wu_t", 512, 1024, 384),
         ("wd_t", 1024, 512, 384))


def uint(value, bits=64):
    require(type(value) is int and 0 <= value < 1 << bits, "fixture encoding unsigned integer")
    return value.to_bytes(bits // 8, "little")


def sint(value, bits=64):
    require(type(value) is int and -(1 << (bits - 1)) <= value < 1 << (bits - 1), "fixture encoding signed integer")
    return value.to_bytes(bits // 8, "little", signed=True)


def digest(value):
    require(type(value) is bytes and len(value) == 32, "fixture encoding digest")
    return value


def packed(values, bits, signed=True):
    return b"".join((sint if signed else uint)(v, bits) for v in values)


def word_chunks(spec):
    name, rows, cols, limit = spec
    if name.startswith("gamma"):
        yield bytes([64]) * limit + bytes(cols - limit)
        return
    for row in range(rows):
        out = bytearray(cols)
        if row < limit:
            out[row] = 64
        yield out


def sha_chunks(chunks):
    h = hashlib.sha256()
    for chunk in chunks:
        h.update(chunk)
    return h.digest()


def quantizers(activation):
    # tables_attn::exp_table_generate computes -d*lambda in this order.
    lam = 1.0 / math.sqrt(64.0)
    exp = [math.floor(4096.0 * math.exp(-float(i) * lam) + 0.5) for i in range(256)]
    cos, sin = [], []
    for t in range(32):
        for j in range(32):
            theta = math.pow(10000.0, -2.0 * j / 64.0)
            cos.append(math.floor(128.0 * math.cos(float(t) * theta) + 0.5))
            sin.append(math.floor(128.0 * math.sin(float(t) * theta) + 0.5))
    # FeedForwardPublic's older, separately hashed int8-input table has256
    # i16 outputs, even though AccuracyPublic uses two int12-input tables.
    act = []
    for i in range(-128, 128):
        x = float(i) * 2.0 ** -3
        v = math.floor((x / (1.0 + math.exp(-x))) / 2.0 ** -11 + 0.5)
        act.append(min(32767, max(-32767, v)))
    raw = [list(scaled_table(activation["registry"], ei, eo, 1)) for ei, eo in activation["groups"]]
    return {"cos": cos, "sin": sin, "exp": exp, "act": act, "raw": raw}


def accuracy_bytes(base, activation, tables):
    aligned = derive_alignment(activation)
    require(aligned["registry"] == "Standard" and aligned["stack"] == "LowH24", "fixture accuracy profile")
    require(len(activation["ids"]) == 768, "fixture accuracy channel count")
    require(activation["base_sh_g"] == base["gate"] and activation["base_sh_h"] == base["product"], "fixture accuracy base shifts")
    out = bytearray(b"zk60-low-public/v2\0")
    for value in (b"standard-int12-v1", b"low-h24-v1"):
        out += uint(len(value), 32) + value
    out += packed((384, 1024, 512, 768), 64, False)
    out += packed((base[k] for k in BASE_NAMES), 32, False)
    out += sint(activation["base_in"], 32) + sint(activation["base_out"], 32)
    for n, maximum, site in ((1024, 32, "q"), (512, 32, "k"), (512, 64, "v"), (384, 256, "o"),
                             (768, 64, "g"), (768, 16, "u"), (384, 64, "d")):
        words = activation["gate_multipliers"] if site == "g" else [1 + i % maximum for i in range(n)]
        out += uint(len(words)) + packed(words, 16, False)
    out += uint(len(activation["groups"]))
    for group in activation["groups"]:
        out += packed(group, 32)
    out += uint(len(activation["ids"])) + packed(activation["ids"], 64, False)
    for row in tables["raw"]:
        out += uint(len(row)) + packed(row, 16)
    return bytes(out)


def block_preimages(primitive, base, activation):
    tables = quantizers(activation)
    acc = accuracy_bytes(base, activation, tables)
    attn_tables = [packed(tables[name], 64) for name in ("cos", "sin", "exp")]
    ff_act = packed(tables["act"], 16)
    prefix, accuracy_tag = b"hashline/private-block-public/1", b"R13-accuracy"

    def chunks():
        yield prefix
        for spec in WORDS[:5]:
            yield uint(spec[1] * spec[2])
            yield from word_chunks(spec)
        for raw in attn_tables:
            yield uint(len(raw) // 8)
            yield raw
        for spec in WORDS[5:]:
            yield uint(spec[1] * spec[2])
            yield from word_chunks(spec)
        yield uint(256)
        yield ff_act
        yield accuracy_tag
        yield uint(len(acc))
        yield acc

    size = len(prefix) + sum(8 + r * c for _, r, c, _ in WORDS)
    size += sum(8 + len(raw) for raw in attn_tables) + 8 + len(ff_act) + len(accuracy_tag) + 8 + len(acc)
    block_digest = primitive.hash_chunks(chunks(), size)
    words = [sha_chunks(word_chunks(spec)) for spec in WORDS]
    table_sha = [hashlib.sha256(attn_tables[0] + attn_tables[1]).digest(), hashlib.sha256(attn_tables[2]).digest(),
                 hashlib.sha256(b"".join(packed(row, 16) for row in tables["raw"])).digest()]
    return {"block_digest": block_digest, "word_sha256": words, "table_sha256": table_sha,
            "block_preimage_bytes": size, "accuracy_preimage_bytes": len(acc),
            "accuracy_sha256": hashlib.sha256(acc).hexdigest(),
            "quantizer_sha256": {name: hashlib.sha256(packed(tables[name], 16 if name == "act" else 64)).hexdigest()
                                  for name in ("cos", "sin", "exp", "act")}}, tables


def encode_model(record):
    out = bytearray()

    def field(label, value):
        require(type(value) is bytes, "fixture encoding field bytes")
        label = label.encode("utf-8")
        out.extend(uint(len(label)) + label + uint(len(value)) + value)

    def text(label, value):
        require(type(value) is str, "fixture encoding text")
        field(label, value.encode("utf-8"))

    def number(label, value, signed=False):
        field(label, (sint if signed else uint)(value))

    text("schema", record["schema"])
    text("block-profile", record["block_profile"])
    text("run-profile", record["run_profile"])
    require(len(record["geometry"]) == 9, "fixture encoding geometry")
    for label, value in zip(GEOMETRY_NAMES, record["geometry"]):
        number(label, value)
    source = record["source"]
    for name in ("kind", "repo", "revision"):
        text("source-" + name, source[name])
    for name in ("weights-sha256", "config-sha256"):
        field("source-" + name, digest(source[name]))
    number("source-parameters", source["parameters"])
    number("source-layers", source["layers"])
    require(record["tied"] is None, "fixture encoder requires untied model")
    cal = record["calibration"]
    text("calibration-label", cal["label"])
    for name in CAL_UNSIGNED:
        number(name, cal[name])
    require(len(cal["residual-shifts"]) == 6, "fixture encoding residual shifts")
    for i, value in enumerate(cal["residual-shifts"]):
        number("residual-shift-" + str(i), value)
    for name in CAL_SIGNED:
        number(name, cal[name], True)
    number("residual-unit-f64-bits", cal["residual-unit-f64-bits"])
    for name in CAL_DIGESTS:
        field(name, digest(cal[name]))
    number("rope-theta-f64-bits", cal["rope-theta-f64-bits"])
    require(cal["rope-scaling"] == b"none", "fixture encoder requires unscaled RoPE")
    number("layer-records", len(record["layers"]))
    for layer in record["layers"]:
        number("layer-index", layer["index"])
        field("block-digest", digest(layer["block_digest"]))
        field("export-manifest-sha256", digest(layer["manifest_sha256"]))
        number("silu-member-e-in", layer["silu_member"][0], True)
        number("silu-member-e-out", layer["silu_member"][1], True)
        number("exp-e-s", layer["exp_e_s"], True)
        require(len(layer["own"]) == 11, "fixture encoding own constants")
        for name, value in zip(OWN_NAMES, layer["own"]):
            if value is not None:
                number(name, value)
        if layer["accuracy_gate_shift"] is not None:
            number("accuracy-gate-layer", layer["accuracy_gate_shift"])
        for kind, count in (("word", 9), ("table", 3)):
            values = layer[kind + "_sha256"]
            require(len(values) == count, "fixture encoding word/table digest count")
            for i, value in enumerate(values):
                field(f"{kind}-{i}-sha256", digest(value))
        number("source-tensors", len(layer["source_tensors"]))
        for name, value in layer["source_tensors"]:
            text("source-tensor-name", name)
            field("source-tensor-sha256", digest(value))
    text("coverage", record["coverage"])
    return bytes(out)


def identity(primitive, record):
    return primitive.hash(DOMAIN + encode_model(record))


def fixture_model(primitive, *, cal=None, activation=None):
    cal = fixture_calibration() if cal is None else copy.deepcopy(cal)
    base, _, _, _, _ = calibration(cal, 384)
    activation = public_fixture_activation(768, base) if activation is None else copy.deepcopy(activation)
    aligned = derive_alignment(activation)
    block, tables = block_preimages(primitive, base, activation)
    values = (cal["tn"], 24, cal["sh_qkv"], 7, cal["sh_s"], cal["sh_o"], cal["sh_ao"],
              cal["sh_g"], 12, cal["sh_h"], cal["sh_z"], 12, 12, 7, 17)
    c = dict(zip(CAL_UNSIGNED, values))
    c.update(dict(zip(CAL_SIGNED, (cal["cn_a"], cal["cn_m"], cal["ceps"], -127, 0, 0))))
    bits = lambda v: struct.unpack("<Q", struct.pack("<d", v))[0]
    c.update({"label": "token-io-r1/synthetic", "residual-shifts": [0] * 6,
              "residual-unit-f64-bits": bits(1.0 / 512.0), "quantizer-sha256": bytes([5]) * 32,
              "calibration-set-sha256": bytes([6]) * 32, "export-profile-sha256": ZERO32,
              "calibration-tool-sha256": ZERO32, "rope-theta-f64-bits": bits(10000.0), "rope-scaling": b"none"})
    layer = {name: block[name] for name in ("block_digest", "word_sha256", "table_sha256")}
    layer.update({"manifest_sha256": ZERO32, "silu_member": (activation["base_in"], activation["base_out"]),
                  "exp_e_s": 0, "own": [None] * 11, "accuracy_gate_shift": aligned["gate"]["shift"], "source_tensors": []})
    record = {"schema": SCHEMA, "block_profile": BLOCK, "run_profile": PROFILE, "geometry": list(GEOMETRY),
              "source": {"kind": "public-synthetic-recipe", "repo": "hashline/token-io-r1/synthetic",
                         "revision": "token-io-r1", "weights-sha256": ZERO32, "config-sha256": ZERO32,
                         "parameters": 0, "layers": 2}, "tied": None, "calibration": c,
              "layers": [dict(copy.deepcopy(layer), index=i) for i in range(2)], "coverage": COVERAGE}
    return {"record": record, "model_identity": identity(primitive, record), "block": block,
            "cal": cal, "base": base, "activation": activation, "gate": aligned["gate"]["shift"], "tables": tables}


def check_fixture_identity(run, public, primitive, model):
    """Compare hashes to independently rebuilt preimages before transcript work."""
    expected = identity(primitive, model["record"])
    require(expected == model["model_identity"], "source-derived fixture identity cache")
    require(type(public["model_identity"]) is str and public["model_identity"] == expected.hex(), "source-derived fixture model identity")
    blocks = [layer["block_digest"] for layer in model["record"]["layers"]]
    require(run["blocks"] == len(blocks), "source-derived fixture block count")
    require([digest_bytes(v) for v in run["block_digests"]] == blocks and public["block_digests"] == [v.hex() for v in blocks], "source-derived fixture block digests")
    return {"model_identity": expected.hex(), "block_digests": [v.hex() for v in blocks],
            "model_preimage_bytes": len(encode_model(model["record"])),
            "block_preimage_bytes": model["block"]["block_preimage_bytes"],
            "scope": "exact public synthetic fixture preimage correspondence", "external_checkpoint_authenticated": False}
