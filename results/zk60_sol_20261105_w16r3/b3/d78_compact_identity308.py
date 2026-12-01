"""Independent preimages prepared for fixed public compact306fixture.

No native306receipt exists yet. These digests are source-recipe predictions,
not native parity or checkpoint authorization. Reuses the292canonical untied,
unscaled-RoPE encoder with explicit new profile/hidden/gate/block records.
Matrices are row-streamed in RAM. No raw matrix/preimage blob is persisted.
"""
import copy
import hashlib

from d78_fixture_identity292 import (fixture_model, quantizers, word_chunks, sha_chunks,
                                    packed, uint, sint, identity)
from d78_schedule256 import fixture_calibration, calibration
from d78_alignment263 import derive_alignment
from d78_compact_profile309 import BLOCK, PROFILE

WORDS = (("wq", 1024, 512, 384), ("wk", 512, 512, 384), ("wv", 512, 512, 384),
         ("wo", 512, 1024, 384), ("gamma_a", 1, 512, 384), ("gamma_m", 1, 512, 384),
         ("wg_t", 512, 4096, 384), ("wu_t", 512, 4096, 384), ("wd_t", 4096, 512, 384))


def activation_record(base):
    return {"registry": "Standard", "stack": "LowH24", "groups": [[-4, -13], [-3, -12], [-2, -11]],
            "ids": [i % 3 for i in range(3584)], "gate_multipliers": [1 + i % 64 for i in range(3584)],
            "base_in": -3, "base_out": -11, "base_sh_g": base["gate"], "base_sh_h": base["product"]}


def accuracy_encoding(base, activation, tables):
    out = bytearray(b"zk60-low-public/v2\0")
    for value in (b"standard-int12-v1", b"low-h24-v1"):
        out += uint(len(value), 32) + value
    out += packed((384, 1024, 512, 3584), 64, False)
    names = ("norm_tn", "qkv", "score", "pv", "ao", "gate", "up", "product", "down")
    out += packed((base[k] for k in names), 32, False)
    out += sint(activation["base_in"], 32) + sint(activation["base_out"], 32)
    for count, maximum, site in ((1024, 32, "q"), (512, 32, "k"), (512, 64, "v"), (384, 256, "o"),
                                  (3584, 64, "g"), (3584, 16, "u"), (384, 64, "d")):
        words = activation["gate_multipliers"] if site == "g" else [1 + i % maximum for i in range(count)]
        out += uint(len(words)) + packed(words, 16, False)
    out += uint(len(activation["groups"]))
    for group in activation["groups"]:
        out += packed(group, 32)
    out += uint(len(activation["ids"])) + packed(activation["ids"], 64, False)
    for row in tables["raw"]:
        out += uint(len(row)) + packed(row, 16)
    return bytes(out)


def model_preimages(primitive):
    cal = fixture_calibration()
    base, _, _, _, _ = calibration(cal, 384)
    activation = activation_record(base)
    aligned = derive_alignment(activation)
    tables = quantizers(activation)
    accuracy = accuracy_encoding(base, activation, tables)
    attn_tables = [packed(tables[name], 64) for name in ("cos", "sin", "exp")]
    ff_act = packed(tables["act"], 16)
    prefix, tag = b"hashline/private-block-public/1", b"R13-accuracy"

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
        yield tag
        yield uint(len(accuracy))
        yield accuracy

    size = len(prefix) + sum(8 + r * c for _, r, c, _ in WORDS)
    size += sum(8 + len(raw) for raw in attn_tables) + 8 + len(ff_act) + len(tag) + 8 + len(accuracy)
    block = {"block_digest": primitive.hash_chunks(chunks(), size),
             "word_sha256": [sha_chunks(word_chunks(spec)) for spec in WORDS],
             "table_sha256": [hashlib.sha256(attn_tables[0] + attn_tables[1]).digest(),
                              hashlib.sha256(attn_tables[2]).digest(),
                              hashlib.sha256(b"".join(packed(row, 16) for row in tables["raw"])).digest()],
             "block_preimage_bytes": size, "accuracy_preimage_bytes": len(accuracy),
             "accuracy_sha256": hashlib.sha256(accuracy).hexdigest()}
    # Source306model_at uses the same source/provenance/calibration/coverage
    # recipe as292. The profile,hidden and layer word/table/gate records are
    # replaced explicitly;the original rung identity is never reused.
    record = copy.deepcopy(fixture_model(primitive)["record"])
    record["block_profile"], record["run_profile"] = BLOCK, PROFILE
    record["geometry"][2] = 3584
    for layer in record["layers"]:
        for key in ("block_digest", "word_sha256", "table_sha256"):
            layer[key] = copy.deepcopy(block[key])
        layer["accuracy_gate_shift"] = aligned["gate"]["shift"]
    return {"record": record, "model_identity": identity(primitive, record), "block": block, "cal": cal,
            "base": base, "activation": activation, "gate": aligned["gate"]["shift"], "tables": tables}
