"""Pack or expand all 28 W16B1 frames for a fresh, separately provisioned guest."""

import argparse
from dataclasses import replace
import hashlib
import io
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from census import geometry, require, take
from boundary_run import PROFILE


MAGIC = b"HLBMPR01"
BLOCK = "hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b1/1"
MAX_FRAME = 25_196_040


def stage_bytes(binary, mode, raw, stage, input_root):
    rd, wr = io.BytesIO(raw), io.BytesIO()
    packing = mode == "pack"
    if packing:
        wr.write(MAGIC)
    else:
        require(take(rd, 8) == MAGIC, "compact frame version")
    slot_bytes, openings = geometry(stage)
    prefix = take(rd, 88 + (32 if stage < 27 else 0) + 96 + slot_bytes)
    marker = b"HLPCLIN1" if stage == 0 else b"HLPCLOT1" if stage == 27 else b"HLPRUNS1"
    require(prefix[:8] == marker and struct.unpack_from("<QQ", prefix, 40) == (28, stage), "stage identity")
    wr.write(prefix)
    at = 88
    next_root = prefix[at:at+32] if stage < 27 else None
    if next_root is not None:
        at += 32
    roots = {role: prefix[at+i*32:at+(i+1)*32] for i, role in enumerate(("A", "H", "M"))}
    roots.update(boundary=input_root, token_input=input_root)
    savings = {}
    for op in openings:
        if op.label == "boundary":
            op = replace(op, vector_words=3*(4096+280), rows=134)
        clear = 16 * op.vector_words
        native = op.native_size - clear
        wr.write(take(rd, clear))
        size = native if packing else struct.unpack("<I", take(rd, 4))[0]
        require(0 < size <= native, "bounded column payload")
        response = subprocess.run([str(binary), mode, BLOCK, roots[op.label].hex(), str(op.samples),
                                   str(op.rows), str(op.depth)], input=take(rd, size), stdout=subprocess.PIPE,
                                  check=True)
        transformed = response.stdout
        if packing:
            require(0 < len(transformed) <= native, "packed extent")
            wr.write(struct.pack("<I", len(transformed)))
            savings[op.label] = native-len(transformed)
        else:
            require(len(transformed) == native, "expanded extent")
        wr.write(transformed)
    tail = take(rd, 32)
    wr.write(tail)
    require(not rd.read(1), "trailing bytes")
    return wr.getvalue(), next_root, prefix[8:40], prefix[56:88], tail, savings


def convert(binary, mode, src, dest):
    statement_file = src / "statement/statement.json"
    require(statement_file.stat().st_size <= 262144, "statement too large")
    statement = statement_file.read_bytes()
    st = json.loads(statement)
    require(st["run_profile"] == PROFILE and st["block_profile"] == BLOCK
            and st["blocks"] == 26 and st["T"] == 128, "candidate run profile")
    incoming = bytes.fromhex(st["input_token_endpoint_root"])
    require(len(incoming) == 32 and not dest.exists(), "input root and fresh destination")
    raw_sizes, out_sizes, hashes, stage_savings = [], [], [], []
    binding = previous = None
    with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
        staging = Path(temp) / "receipt"
        (staging / "statement").mkdir(parents=True)
        (staging / "statement/statement.json").write_bytes(statement)
        for stage in range(28):
            name = f"segment-{stage:03d}.bin"
            path = src / name
            with path.open("rb") as stream:
                raw = stream.read(MAX_FRAME + 25)
            require(len(raw) <= MAX_FRAME + 24, "frame exceeds installed extent")
            out, incoming, current, start, end, savings = stage_bytes(binary, mode, raw, stage, incoming)
            if stage:
                require(current == binding and start == previous, "native binding or transcript link")
            binding, previous = current, end
            (staging / name).write_bytes(out)
            raw_sizes.append(len(raw))
            out_sizes.append(len(out))
            hashes.append(hashlib.sha256(out).hexdigest())
            stage_savings.append(savings)
        staging.rename(dest)
    return dict(mode=mode, input_bytes=sum(raw_sizes), output_bytes=sum(out_sizes), stage_sizes=out_sizes,
                output_sha256=hashes, column_savings=stage_savings)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("mode", choices=("pack", "expand"))
    parser.add_argument("src", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    print(json.dumps(convert(args.binary, args.mode, args.src, args.dest), indent=2))
