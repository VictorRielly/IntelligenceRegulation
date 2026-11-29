"""Recheck the retained W16B1 proof files and the mixed size calculation."""

import argparse
import hashlib
import json
from pathlib import Path
import struct

from census import geometry, require, take
from frame_transport import MAGIC


HERE = Path(__file__).resolve().parent


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def block_ah_bytes(path, stage):
    slots, openings = geometry(stage)
    with path.open("rb") as f:
        require(take(f, 8) == MAGIC, "transport version")
        f.seek(88 + 32 + 96 + slots, 1)
        size = 0
        for opening in openings:
            # W16B1 changes its incoming boundary's clear vector only.
            words = 3 * (4096 + 280) if opening.label == "boundary" else opening.vector_words
            clear = 16 * words
            f.seek(clear, 1)
            payload, = struct.unpack("<I", take(f, 4))
            f.seek(payload, 1)
            if opening.label in ("A", "H"):
                size += clear + 4 + payload
        require(len(f.read(33)) == 32, "block end tag extent")
        return size


def audit(work):
    boundary = json.loads((HERE / "BOUNDARY_RESULT.json").read_text())
    tower = json.loads((HERE / "TOWER_RESULT.json").read_text())
    native = work / "public/receipt"
    compact = work / "transport-packet"
    guest = work / "guest-receipt"
    statement = Path("statement/statement.json")
    files = {statement, *(Path(f"segment-{i:03d}.bin") for i in range(28))}
    for root in (native, compact, guest):
        require({p.relative_to(root) for p in root.rglob("*") if p.is_file()} == files,
                "unexpected receipt inventory")
    require(len({sha(root / statement) for root in (native, compact, guest)}) == 1, "statement digest")
    packed_bytes = old_ah = raw = 0
    for i in range(28):
        name = f"segment-{i:03d}.bin"
        original_hash = boundary["result"]["segment_sha256"][i]
        require(sha(native / name) == sha(guest / name) == original_hash, "native/guest digest")
        require(sha(compact / name) == boundary["compressed_segment_sha256"][i], "wire digest")
        raw += (native / name).stat().st_size
        packed_bytes += (compact / name).stat().st_size
        if 0 < i < 27:
            old_ah += block_ah_bytes(compact / name, i)
    total = packed_bytes + (compact / statement).stat().st_size
    require((raw, packed_bytes, total) == (boundary["result"]["proof_bytes"],
            boundary["compressed_segment_bytes"], boundary["packet_total_file_bytes"]), "receipt totals")
    model = tower["mixed_projection"]
    require(old_ah == model["current_block_AH_on_wire_bytes"], "replaced A/H bytes")
    retained = packed_bytes - old_ah
    estimate = retained + 26 * tower["runs"]["tower_installed"]["tower_wire_bytes"]
    require((retained, estimate) == (model["retained_observed_bytes"], model["estimated_receipt_bytes"]),
            "component projection")
    return dict(native_bytes=raw, compact_bytes=packed_bytes, packet_bytes=total, matching_frames=28,
                retained_bytes=retained, estimated_combined_bytes=estimate)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("work", type=Path, help="retained candidate scratch from boundary_run.py")
    print(json.dumps(audit(args.parse_args().work), indent=2))
