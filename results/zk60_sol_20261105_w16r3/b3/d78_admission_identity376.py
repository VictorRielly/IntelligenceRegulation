"""Exact301 synthetic identity recipe including Shield's test-only tied record.

354 remains immutable and supplies unchanged public block preimages. The
native fallback constructor inserts a fixed synthetic tied record for Shield;
this adapter includes its five canonical fields, without authenticating any
external embedding tensor or general tied checkpoint.
"""
import copy

import d78_admission_identity354 as previous
from d78_admission_identity354 import RUNS, RUNG, SHIELD, components, block_chunks, DOMAIN, field
from d78_public_transcript186 import require

TIED = {"tensor": "language_model.model.embed_tokens.weight",
        "tensor_sha256": bytes([7]) * 32, "embedding_table_sha256": bytes([8]) * 32,
        "head_table_sha256": bytes([9]) * 32, "head_mult_sha256": bytes([10]) * 32}
FIELDS = (("tied-embedding-tensor", "tensor"), ("tied-embedding-tensor-sha256", "tensor_sha256"),
          ("tied-embedding-table-sha256", "embedding_table_sha256"),
          ("tied-head-table-sha256", "head_table_sha256"), ("tied-head-mult-sha256", "head_mult_sha256"))


def frames(raw):
    at = 0
    result = []
    while at < len(raw):
        start = at
        require(at + 8 <= len(raw), "model label length boundary")
        size = int.from_bytes(raw[at:at + 8], "little")
        at += 8
        require(at + size + 8 <= len(raw), "model label boundary")
        label = raw[at:at + size]
        at += size
        length = int.from_bytes(raw[at:at + 8], "little")
        at += 8
        require(at + length <= len(raw), "model value boundary")
        result.append((start, label, raw[at:at + length]))
        at += length
    require(at == len(raw), "model final frame boundary")
    return result


def record_for_block(data, block_digest):
    record = previous.record_for_block(data, block_digest)
    if data["profile"] == SHIELD:
        record["tied"] = copy.deepcopy(TIED)
    return record


def encode_model(record):
    if record["block_profile"] != SHIELD:
        require(record["tied"] is None, "fixed non-Shield synthetic record is untied")
        return previous.encode_model(record)
    require(record["tied"] == TIED, "exact native synthetic Shield tied record required")
    untied = copy.deepcopy(record)
    untied["tied"] = None
    raw = previous.encode_model(untied)
    parsed = frames(raw)
    positions = [i for i, (_, label, _) in enumerate(parsed) if label == b"calibration-label"]
    require(len(positions) == 1 and positions[0] > 0 and parsed[positions[0] - 1][1] == b"source-layers", "native tied field insertion boundary")
    insertion = parsed[positions[0]][0]
    extra = b"".join(field(label, TIED[key].encode() if key == "tensor" else TIED[key]) for label, key in FIELDS)
    return raw[:insertion] + extra + raw[insertion:]


def reconstruct(primitive, profile):
    data = components(profile)
    block_digest = primitive.hash_chunks(block_chunks(data), data["block_preimage_bytes"])
    record = record_for_block(data, block_digest)
    return {"record": record, "model_identity": primitive.hash(DOMAIN + encode_model(record)),
            "block_digest": block_digest, "block_preimage_bytes": data["block_preimage_bytes"],
            "accuracy_preimage_bytes": len(data["accuracy"])}
