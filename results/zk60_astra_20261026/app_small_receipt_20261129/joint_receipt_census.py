"""Measure a public HLB6JR01 receipt with verifier-owned dimensions for the 3B classifier.

The scanner checks frame structure, byte accounting, transcript links and version boundaries.
Cryptographic acceptance requires the independently built native guest.
"""
import argparse
from collections import Counter
from hashlib import sha256
import io
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from candidate_spec import read_candidate
from census import geometry, require, take
from installed_budget import max_frontier
from replay_revision2 import SPEC
from trained_receipt import length, tower_limit, tower_tail_bytes

BLOCKS = 26
STAGES = BLOCKS + 2
MAGIC = b"HLB6JR01"
JOINT_MAGIC = b"HLB6BJ01"
# Geometry approved 2026-11-29 22:29:33 UTC. Each row is
# (domain depth, number of query positions, physical column words, fold rounds).
RUNGS = ((20, 275, 30, 5), (18, 120, 68, 6), (14, 120, 36, 5))
BASE_DEPTH, BASE_QUERIES, BASE_LANES = 15, 120, 2
BASE_RESPONSE_WORDS = (1 << 11) + 120


def joint_bytes():
    folded = sum(32 + 16 + 32 * rounds + q * (8 + 8 * lanes + 32 + 32 * depth)
                 for depth, q, lanes, rounds in RUNGS)
    base = 32 + 16 + 16 * BASE_RESPONSE_WORDS + BASE_QUERIES * (8 + 2 * (8 * BASE_LANES + 32 + 32 * BASE_DEPTH))
    return len(JOINT_MAGIC) + folded + base


def fixed_column_records(stream, depth, count, body_bytes):
    for _ in range(count):
        position, = struct.unpack("<Q", take(stream, 8))
        require(position < 1 << depth, "opening position outside installed domain")
        take(stream, body_bytes)


def read_joint(stream):
    start = stream.tell()
    require(take(stream, 8) == JOINT_MAGIC, "single final J opening version")
    for depth, count, lanes, rounds in RUNGS:
        take(stream, 32 + 16 + 32 * rounds)
        fixed_column_records(stream, depth, count, 8 * lanes + 32 + 32 * depth)
    take(stream, 32 + 16 + 16 * BASE_RESPONSE_WORDS)
    fixed_column_records(stream, BASE_DEPTH, BASE_QUERIES, 2 * (8 * BASE_LANES + 32 + 32 * BASE_DEPTH))
    require(stream.tell() - start == joint_bytes(), "J opening extent")


def read_retained(stream, opening):
    take(stream, 16 * opening.vector_words)
    encoded_len = length(stream)
    positions = struct.unpack(f"<{opening.samples}Q", take(stream, opening.samples * 8))
    selected = set(positions)
    require(max(selected) < 1 << opening.depth, "retained position outside installed domain")
    body = len(selected) * (opening.rows * 8 + 32)
    for _ in range(opening.depth):
        body += 32 * sum((p ^ 1) not in selected for p in selected)
        selected = {p >> 1 for p in selected}
    require(encoded_len == opening.samples * 8 + body, "retained opening extent")
    take(stream, body)


def retained_limit(op):
    return 16 * op.vector_words + 4 + op.samples * (8 + op.rows * 8 + 32) + 32 * max_frontier(op.samples, op.depth)


def frame_layout(stage, block):
    require(0 <= stage < STAGES, "joint frame index")
    slots, openings = geometry(stage)
    endpoint = stage in (0, STAGES - 1)
    chosen = tuple(op for op in openings if op.label != "boundary" and (endpoint or op.label == "M"))
    extra = 32 if stage == 0 else joint_bytes() if endpoint else 4 + tower_limit(block)
    ceiling = 88 + 96 + slots + sum(map(retained_limit, chosen)) + extra + 32
    return slots, chosen, ceiling


def inspect_frame(raw, stage, block):
    slots, openings, ceiling = frame_layout(stage, block)
    require(len(raw) <= ceiling, "joint frame exceeds its canonical extent")
    s = io.BytesIO(raw)
    require(take(s, 8) == MAGIC, "joint frame version")
    binding = take(s, 32)
    require(struct.unpack("<QQ", take(s, 16)) == (STAGES, stage), "joint frame count and index")
    start = take(s, 32)
    counts = Counter(framing=88 + 96 + 32, slots=slots)
    if stage == 0:
        take(s, 32)
        counts["joint_root"] = 32
    take(s, 96 + slots)
    for op in openings:
        offset = s.tell()
        read_retained(s, op)
        counts[op.label] = s.tell() - offset
    if stage == STAGES - 1:
        read_joint(s)
        counts["joint_opening"] = joint_bytes()
    elif stage:
        n = length(s)
        require(20 <= n <= tower_limit(block), "compact block tower extent")
        tower = take(s, n)
        require(tower[:8] == b"HLB6BT01" and tower[12:20] == b"HLB6BF01" and
                n == 12 + struct.unpack_from("<I", tower, 8)[0] + tower_tail_bytes(block), "compact block tower header")
        counts["block_AH_tower"] = 4 + n
    end = take(s, 32)
    require(s.read(1) == b"" and sum(counts.values()) == len(raw), "complete joint frame accounting")
    return counts, binding, start, end


def inspect_receipt(root, profile, parameter_line):
    require("w16b6j" in profile and profile in parameter_line, "independent joint run profile and parameters")
    names = [f"segment-{i:03}.bin" for i in range(STAGES)]
    statement = "statement/statement.json"
    require({p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} == {*names, statement}, "public member inventory")
    raw = (root / statement).read_bytes()
    st = json.loads(raw)
    require(st["run_profile"] == profile and st["parameter_line"] == parameter_line and
            st["T"] == 128 and st["blocks"] == BLOCKS, "installed joint statement")
    total, sizes, digests = Counter(), [], []
    previous = binding = None
    block = read_candidate(SPEC)
    for stage, name in enumerate(names):
        source = root / name
        require(source.stat().st_size <= frame_layout(stage, block)[2], "joint frame extent before reading")
        frame = source.read_bytes()
        tally, bound, start, end = inspect_frame(frame, stage, block)
        if stage:
            require(bound == binding and start == previous, "joint frame transcript link")
        binding, previous = bound, end
        sizes.append(len(frame))
        digests.append(sha256(frame).hexdigest())
        total.update(tally)
    return dict(profile=profile, proof_bytes=sum(sizes), components=dict(total), statement_bytes=len(raw),
                statement_sha256=sha256(raw).hexdigest(), segment_bytes=sizes, segment_sha256=digests,
                geometry_ceiling=sum(frame_layout(i, block)[2] for i in range(STAGES)),
                full_path_joint_bytes=total["joint_root"] + total["joint_opening"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("receipt", type=Path)
    cli.add_argument("spec", type=Path, help="Independent joint profile and parameter_line JSON")
    args = cli.parse_args()
    spec = json.loads(args.spec.read_bytes())
    print(json.dumps(inspect_receipt(args.receipt, spec["profile"], spec["parameter_line"]), indent=2))
