"""Check native guest refusals for damaged classifier receipts."""

import argparse
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from candidate_spec import FROZEN, read_candidate
from boundary_run import POLICY, local_export, require


def check(binary, root, pin, reason, candidate=FROZEN):
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS

    model = local_export("verify")
    command = [str(binary), "verify", candidate.flag, "--export", str(model), "--tables", str(model / "token_io"),
               "--policy", POLICY, "--label", CONTEXT, "--min-bits", "97", "--expect-statement", pin,
               "--artifact", str(root)]
    env = dict(os.environ, ZK60_MODELS=str(NATIVE_MODELS), RAYON_NUM_THREADS="8", HL_GPU="0")
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    events = [json.loads(line) for line in result.stdout.splitlines() if line.startswith(b'{"event":')]
    positives = [e for e in events if e["event"] == "classified"]
    negatives = [e for e in events if e["event"] == "refused"]
    require(result.returncode != 0 and len(negatives) == 1 and not positives, "mutated receipt refused")
    detail = negatives[0]["error"]
    require(reason in detail, f"wrong rejection class, expected {reason!r}, saw {detail!r}")
    return dict(accepted=False, error=detail)


def corrupt(work, binary, mode, candidate=FROZEN):
    receipt = work / "guest-receipt"
    if mode == "v2-under-v1":
        require(candidate.profile != FROZEN.profile, "expected /2 candidate")
        frozen_pin = json.loads((Path(__file__).resolve().parent / "TRAINED_RESULT.json").read_bytes())["trained_identity"]
        return check(binary, receipt, frozen_pin, "not byte for byte the canonical statement", FROZEN)
    with tempfile.TemporaryDirectory(dir=work) as temp:
        dest = Path(temp)
        shutil.copytree(receipt, dest, dirs_exist_ok=True)
        path = dest / "segment-001.bin"
        data = bytearray(path.read_bytes())
        require(data[:8] == b"HLB6BB01", "compact block")
        # Frame and slot words then the M clear vectors and its canonical columns.
        mask_len_offset = 88 + 32 + 96 + 27344 + 2048 * 16
        tower_len_offset = mask_len_offset + 4 + struct.unpack_from("<I", data, mask_len_offset)[0]
        tower_start = tower_len_offset + 4
        tower_end = tower_start + struct.unpack_from("<I", data, tower_len_offset)[0]
        require(data[tower_start:tower_start + 8] == b"HLB6BT01" and tower_end < len(data) - 32, "tower extent")
        if mode == "base-path":
            data[tower_end - 1] ^= 1
            reason = "Authentication"
        elif mode == "boundary-path":
            data[-33] ^= 1
            reason = "commitment root differs"
        else:
            struct.pack_into("<I", data, tower_len_offset, 0xffffffff)
            reason = "compact A/H opening exceeds limit"
        path.write_bytes(data)
        return check(binary, dest, (work / "model-pin").read_text().strip(), reason, candidate)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--candidate-spec", type=Path)
    parser.add_argument("mode", choices=("base-path", "boundary-path", "tower-length", "v2-under-v1"))
    args = parser.parse_args()
    print(json.dumps(dict(control=args.mode, **corrupt(args.work, args.binary.resolve(), args.mode, read_candidate(args.candidate_spec))), indent=2))
