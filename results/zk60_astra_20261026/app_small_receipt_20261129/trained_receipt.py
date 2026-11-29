"""Count the compact native classifier receipt and check its public inventory."""

import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import struct
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from candidate_spec import FROZEN, read_candidate
from census import geometry, require, take
from installed_budget import max_frontier


PROFILE = FROZEN.profile


def tower_tail_bytes(candidate):
    # Later folds carry full authentication paths. Their encoded length is exact.
    later = sum(32 + 16 + 32 * 6 + queries * (8 + 32 + 68 * 8 + 32 * depth)
                for depth, queries in ((candidate.w2_depth, candidate.w2_queries), (15, 120)))
    base = 32 + 16 + 16 * (2048 + 120) + 120 * (8 + 2 * (32 + 2 * 8 + 32 * 16))
    return later + base


def tower_limit(candidate=FROZEN):
    # The first A/H fold deduplicates shared paths, so its size varies by draw.
    q = 275
    first = (8 + 32 + 16 + 32 * 7 + 8 * q
             + q * ((36 + 42) * 8 + 64) + 64 * max_frontier(q, 21))
    return 12 + first + tower_tail_bytes(candidate)


def stage_limit(stage, candidate=FROZEN):
    endpoint = stage in (0, 27)
    slots, openings = geometry(stage)
    n = slots + 88 + 96 + 32 + (32 if stage < 27 else 0) + (8 if endpoint else 0)
    for item in openings:
        if not endpoint and item.label in ("A", "H"):
            if item.label == "A":
                n += 4 + tower_limit(candidate)
            continue
        words, rows = item.vector_words, item.rows
        if item.label == "boundary":
            words, rows = 3 * (4096 + 280), 134
        n += (16 * words + 4 + item.samples * (8 + 32 + 8 * rows)
              + 32 * max_frontier(item.samples, item.depth))
    return n


def length(stream):
    return struct.unpack("<I", take(stream, 4))[0]


def inspect_frame(path, stage, candidate=FROZEN):
    raw = path.read_bytes()
    stream = io.BytesIO(raw)
    endpoint = stage in (0, 27)
    total = Counter()
    if endpoint:
        require(take(stream, 8) == b"HLB6BE01", "endpoint transport version")
        total["framing"] += 8
    header = take(stream, 88)
    expected = b"HLPCLIN1" if stage == 0 else b"HLPCLOT1" if stage == 27 else b"HLB6BB01"
    require(header[:8] == expected and struct.unpack_from("<QQ", header, 40) == (28, stage),
            "stage type, count or index")
    slots, openings = geometry(stage)
    root_bytes = 96 + (32 if stage < 27 else 0)
    take(stream, root_bytes + slots)
    total["framing"] += 88 + root_bytes + 32
    total["slots"] += slots
    for item in openings:
        if not endpoint and item.label == "H":
            continue
        if not endpoint and item.label == "A":
            n = length(stream)
            tower = take(stream, n)
            require(tower[:8] == b"HLB6BT01" and tower[12:20] == b"HLB6BF01", "native tower versions")
            first_len = struct.unpack_from("<I", tower, 8)[0]
            require(n == 12 + first_len + tower_tail_bytes(candidate),
                    "tower extent differs from the selected W2, W3 and BASE geometry")
            total["block_AH_tower"] += 4 + n
            continue
        words = 3 * (4096 + 280) if item.label == "boundary" else item.vector_words
        take(stream, 16 * words)
        n = length(stream)
        take(stream, n)
        total[item.label] += 16 * words + 4 + n
    end = take(stream, 32)
    require(not stream.read(1) and sum(total.values()) == len(raw), "complete frame coverage")
    return total, header[8:40], header[56:88], end, hashlib.sha256(raw).hexdigest()


def inspect_receipt(root, candidate=FROZEN):
    names = [f"segment-{i:03}.bin" for i in range(28)]
    statement_name = "statement/statement.json"
    paths = [*names, statement_name]
    require({p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} == set(paths),
            "public guest receipt inventory")
    raw = (root / statement_name).read_bytes()
    st = json.loads(raw)
    require(st["run_profile"] == candidate.profile and st["T"] == 128 and st["blocks"] == 26, "native profile")
    if candidate.parameter_line is not None:
        require(st["parameter_line"] == candidate.parameter_line, "exact approved parameter line")
    counts = Counter()
    hashes, sizes, tower_bytes = [], [], []
    binding = previous = None
    for i, name in enumerate(names):
        subtotal, bound, start, end, digest = inspect_frame(root / name, i, candidate)
        if i:
            require((bound, start) == (binding, previous), "receipt binding or transcript link")
        binding, previous = bound, end
        counts.update(subtotal)
        sizes.append(sum(subtotal.values()))
        require(sizes[-1] <= stage_limit(i, candidate), "canonical frame exceeds its structural ceiling")
        hashes.append(digest)
        if 0 < i < 27:
            tower_bytes.append(subtotal["block_AH_tower"] - 4)
    proof_bytes = sum(sizes)
    require(proof_bytes < 50_000_000 and sum(counts.values()) == proof_bytes, "proof size")
    wire_limit = sum(stage_limit(i, candidate) for i in range(28))
    require(wire_limit < 50_000_000, "canonical geometry size ceiling")
    return dict(profile=candidate.profile, trained_identity=st["trained_statement_identity"], floor_bits=st["whole_run_floor_bits"],
                policy=st["policy"], verdict=st["verdict"], content_length=st["content_length_n"],
                proof_bytes=proof_bytes, statement_bytes=len(raw), total_file_bytes=proof_bytes + len(raw),
                canonical_wire_limit=wire_limit, tower_wire_limit=tower_limit(candidate),
                components=dict(counts), segment_bytes=sizes, segment_sha256=hashes, tower_bytes=tower_bytes,
                statement_sha256=hashlib.sha256(raw).hexdigest()), paths


def package(root, archive, paths):
    # Include exactly the files examined above. Reproducible metadata, no owner data.
    with tarfile.open(archive, "x", format=tarfile.USTAR_FORMAT) as tar:
        for name in paths:
            path = root / name
            member = tarfile.TarInfo(name)
            member.size = path.stat().st_size
            member.mode = 0o600
            with path.open("rb") as stream:
                tar.addfile(member, stream)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("receipt", type=Path)
    cli.add_argument("--candidate-spec", type=Path)
    cli.add_argument("--archive", type=Path)
    args = cli.parse_args()
    result, inventory = inspect_receipt(args.receipt, read_candidate(args.candidate_spec))
    if args.archive:
        package(args.receipt, args.archive, inventory)
        with args.archive.open("rb") as stream:
            result["archive_sha256"] = hashlib.file_digest(stream, "sha256").hexdigest()
        result["archive_bytes"] = args.archive.stat().st_size
    print(json.dumps(result, indent=2))
