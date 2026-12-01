"""Exercise J frame accounting using frozen compact block bytes and an inert final attachment."""
from collections import Counter
import io
import json
from pathlib import Path
import struct
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import sha
from candidate_spec import read_candidate
from census import geometry, require, take
import joint_receipt_census as joint
from replay_revision2 import ARCHIVE, SPEC
from trained_receipt import length


def structural_frame(frozen, stage):
    stream = io.BytesIO(frozen)
    if stage in (0, joint.STAGES - 1):
        require(take(stream, 8) == b"HLB6BE01", "sequential endpoint")
    header = take(stream, 88)
    output = io.BytesIO(joint.MAGIC + header[8:])
    output.seek(0, 2)
    if stage == 0:
        output.write(bytes(32))
    if stage < joint.STAGES - 1:
        take(stream, 32)
    slots, openings = geometry(stage)
    output.write(take(stream, 96 + slots))
    for op in openings:
        block = 0 < stage < joint.STAGES - 1
        if block and op.label == "H":
            continue
        offset = stream.tell()
        if not (block and op.label == "A"):
            words = 3 * (4096 + 280) if op.label == "boundary" else op.vector_words
            take(stream, 16 * words)
        take(stream, length(stream))
        if op.label != "boundary":
            output.write(frozen[offset:stream.tell()])
    if stage == joint.STAGES - 1:
        output.write(joint.JOINT_MAGIC + bytes(joint.joint_bytes() - 8))
    output.write(take(stream, 32))
    require(not stream.read(1), "consumed entire frozen frame")
    return output.getvalue()


def check():
    frozen = json.loads((HERE / "REVISION2_TRAINED_RESULT.json").read_bytes())
    require(sha(ARCHIVE) == frozen["archive_sha256"], "frozen compact receipt")
    block = read_candidate(SPEC)
    with tarfile.open(ARCHIVE) as archive:
        frames = [structural_frame(archive.extractfile(f"segment-{i:03}.bin").read(), i) for i in range(joint.STAGES)]
    components = Counter()
    refused = Counter()
    def negative(raw, index, reason):
        try:
            joint.inspect_frame(raw, index, block)
        except ValueError:
            refused[reason] += 1
        else:
            raise AssertionError(f"accepted malformed {reason} at stage {index}")
    binding = end = None
    for stage, raw in enumerate(frames):
        groups, bound, start, trailer = joint.inspect_frame(raw, stage, block)
        if stage:
            require((binding, end) == (bound, start), "linked synthetic headers")
        binding, end = bound, trailer
        components.update(groups)
        negative(raw[:-1], stage, "truncated")
        negative(raw + b"x", stage, "trailing_byte")
        negative(b"HLB6BB01" + raw[8:], stage, "sequential_magic")
        negative(raw[:48] + struct.pack("<Q", (stage + 1) % joint.STAGES) + raw[56:], stage, "wrong_index")
    first, interior, last = frames[0], frames[1], frames[-1]
    final = joint.STAGES - 1
    at = len(last) - 32 - joint.joint_bytes()
    negative(first[:88] + first[120:], 0, "missing_root")
    negative(interior[:88] + bytes(32) + interior[88:], 1, "extra_interior_root")
    negative(last[:at] + last[-32:], final, "missing_final_opening")
    negative(last[:-32] + last[at:], final, "duplicate_final_opening")
    negative(last[:at] + b"HLB6BT01" + last[at+8:], final, "wrong_inner_version")
    # First full-path index follows the version, root, mask sum and five pairs of fold scalars.
    first_index = at + 8 + 32 + 16 + 5 * 32
    negative(last[:first_index] + struct.pack("<Q", 1 << joint.RUNGS[0][0]) + last[first_index+8:],
             final, "source_position_outside_domain")
    return dict(scope="Structural fixtures with frozen /2 components and an inert J body. Native proof qualification is pending.",
                tagged_v2_archive_sha256=frozen["archive_sha256"], structural_frames_accepted=len(frames),
                rejected_controls=dict(refused), controls_rejected=sum(refused.values()),
                synthetic_frame_bytes=sum(map(len, frames)), components=dict(components),
                full_path_joint_bytes=components["joint_root"] + components["joint_opening"],
                canonical_geometry_ceiling=sum(joint.frame_layout(i, block)[2] for i in range(joint.STAGES)))


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
