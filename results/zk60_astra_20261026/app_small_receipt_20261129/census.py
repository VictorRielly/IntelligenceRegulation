"""Price the retained W16R2 frames and round-trip a lossless shared-path encoding."""

import hashlib
import io
import json
import struct
from collections import Counter
from dataclasses import dataclass
from pathlib import Path


PILOT = Path(__file__).resolve().parent.parent / "app_multichunk_guest_20261128/native"
MANIFEST_SHA = "3dc03eb1d63b8dbef2b513ea4ea31259bdb88258d5aeb05cf7554c8a38932a94"
PROFILE = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16r2-dev-only/2"


def require(value, message):
    if not value:
        raise ValueError(message)


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, "truncated field")
    return data


@dataclass(frozen=True)
class Opening:
    label: str
    vector_words: int  # Each extension-field word occupies 16 bytes.
    samples: int
    rows: int
    depth: int

    @property
    def native_size(self):
        return 16 * self.vector_words + self.samples * (8 + 8*self.rows + 32 + 32*self.depth)


def geometry(stage):
    # Native encoder order: slots, M, A, H, incoming commitment, end tag.
    block = 0 < stage < 27
    first = stage == 0
    slot_bytes = 27344 if block else (3872 if first else 6912)
    mask_rows = 50 if block else (12 if first else 20)
    if block:
        a = Opening("A", 37*(16384+280), 280, 2504, 15)
        h = Opening("H", 10*(16384+280), 280, 2606, 15)
    elif first:
        a = Opening("A", 4*(4096+256), 256, 41, 14)
        h = Opening("H", 5*(4096+256), 256, 76, 14)
    else:
        a = Opening("A", 17*(4096+256), 256, 76, 14)
        h = Opening("H", 6*(4096+256), 256, 38, 14)
    incoming = (Opening("token_input", 2*(256+256), 256, 6, 11) if first else
                Opening("boundary", 3*(16384+280), 280, 38, 15))
    return slot_bytes, (Opening("M", 2048, 256, mask_rows, 12), a, h, incoming)


def transcode(frame, stage, *, expand):
    """Retain each requested sibling digest once per tree, in first-use order."""
    slot_bytes, openings = geometry(stage)
    framing = 88 + (32 if stage < 27 else 0) + 96
    source, dest = io.BytesIO(frame), io.BytesIO()
    dest.write(take(source, framing + slot_bytes))
    tally = Counter(framing_and_roots=framing + 32, slots=slot_bytes)
    savings = {}
    for op in openings:
        known = {}
        dest.write(take(source, op.vector_words * 16))
        for _ in range(op.samples):
            column = take(source, 8 + op.rows * 8 + 32)
            index, = struct.unpack_from("<Q", column)
            require(index < 1 << op.depth, "column index exceeds installed domain")
            dest.write(column)
            for level in range(op.depth):
                key = (level, (index >> level) ^ 1)
                sibling = known.get(key)
                if sibling is None:
                    known[key] = sibling = take(source, 32)
                    dest.write(sibling)
                elif expand:
                    dest.write(sibling)
                else:
                    require(take(source, 32) == sibling, "inconsistent shared Merkle node")
        tally[op.label] += op.native_size
        savings[op.label] = (op.samples * op.depth - len(known)) * 32
    dest.write(take(source, 32))
    require(not source.read(1), "unexpected trailing bytes")
    return dest.getvalue(), tally, savings


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read_object(root, digest):
    require(len(digest) == 64 and all(c in "0123456789abcdef" for c in digest), "object name")
    raw = (root / digest[:2] / digest).read_bytes()
    require(sha(raw) == digest, "CAS digest")
    return raw


def census():
    pilot = json.loads((PILOT / "RESULT.json").read_bytes())
    received = Path(pilot["public_scratch"]) / "received" / ("proven-media-" + pilot["post_id"])
    root = received / "public-store/bundle-store/objects"
    raw_manifest = (PILOT / "manifest.json").read_bytes()
    require(sha(raw_manifest) == MANIFEST_SHA, "previously authenticated pilot manifest")
    entries = json.loads(raw_manifest)["entries"]
    require(len(entries) == 4, "four signed entries")
    results = []
    segment_ids = set()
    breakdown = {}
    for entry in sorted(entries, key=lambda e: e["chunk"]):
        inventory = json.loads(read_object(root, entry["bundle"]["manifest_sha256"]))
        statement = json.loads(read_object(root, inventory["statement_sha256"]))
        require(statement["run_profile"] == PROFILE and statement["T"] == 128 and statement["blocks"] == 26,
                "installed classifier geometry")
        require(len(inventory["segments"]) == 28, "stage count")
        binding = previous_end = None
        native = packed = 0
        savings = Counter()
        for stage, item in enumerate(inventory["segments"]):
            frame = read_object(root, item["sha256"])
            segment_ids.add(item["sha256"])
            kind = "input" if stage == 0 else "output" if stage == 27 else "block"
            magic = {"input": b"HLPCLIN1", "output": b"HLPCLOT1", "block": b"HLPRUNS1"}[kind]
            require(frame[:8] == magic and struct.unpack_from("<QQ", frame, 40) == (28, stage),
                    "stage header")
            if stage:
                require(frame[8:40] == binding and frame[56:88] == previous_end, "transcript chain")
            binding, previous_end = frame[8:40], frame[-32:]
            compact, counts, saved = transcode(frame, stage, expand=False)
            replay, _, _ = transcode(compact, stage, expand=True)
            require(replay == frame, "whole-frame round trip")
            require(sum(counts.values()) == len(frame) == item["bytes"], "complete byte accounting")
            require(breakdown.setdefault(kind, dict(counts)) == counts, "uniform stage geometry")
            native += len(frame)
            packed += len(compact)
            savings.update({kind + "_" + label: count for label, count in saved.items()})
        require(native - packed == sum(savings.values()), "shared digest accounting")
        results.append(dict(chunk=entry["chunk"], policy=entry["category"], frames=28,
                            native_bytes=native, shared_path_bytes=packed, saved_bytes=native-packed,
                            saved_by_component=dict(savings)))
    require(len(segment_ids) == 112, "unique signed segments")
    return dict(manifest_sha256=MANIFEST_SHA, verified_distinct_frames=len(segment_ids),
                bytes_per_stage=breakdown, receipts=results)


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
