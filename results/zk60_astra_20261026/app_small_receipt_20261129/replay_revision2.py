"""Replay the frozen public W16B6B/2 packet, or check refusal by the original /1 guest."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from candidate_spec import FROZEN, read_candidate
from guest_controls import corrupt
from qualify_trained import native_event
from trained_receipt import inspect_receipt

SPEC = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/REVISION2_CANDIDATE_SPEC.json"
ARCHIVE = REPO / "ops/zkp-mvp/candidate/w16b6b-v2-20261129/classifier-receipt.tar"


def replay(binary, archive, record_path, spec_path, scratch, original_guest):
    os.umask(0o077)
    record = json.loads(record_path.read_bytes())
    candidate = read_candidate(spec_path)
    require(candidate.profile == record["profile"] and
            sha(spec_path) == record["qualification_inputs_and_crosschecks"]["chosen_spec_sha256"],
            "independent qualified revision and parameters")
    require(sha(archive) == record["archive_sha256"] and archive.stat().st_size == record["archive_bytes"],
            "frozen revision 2 archive")
    binary = binary.resolve(strict=True)
    binary_hash = sha(binary)
    stage_names = [f"segment-{i:03}.bin" for i in range(28)] + ["statement/statement.json"]
    with tempfile.TemporaryDirectory(dir=scratch) as temp:
        work = Path(temp)
        guest = work / "guest-receipt"
        guest.mkdir(mode=0o700)
        with tarfile.open(archive, "r:") as packet:
            members = packet.getmembers()
            require([m.name for m in members] == stage_names and all(m.isreg() for m in members),
                    "28 public frames and one statement")
            packet.extractall(guest, filter="data")
        before, _ = inspect_receipt(guest, candidate)
        require(all(record[k] == v for k, v in before.items()), "qualified frame hashes, sizes and statement")
        if original_guest:
            original = json.loads((HERE / "TRAINED_RESULT.json").read_bytes())
            require(binary_hash == original["guest_binary_sha256"], "original frozen revision 1 CPU-only binary")
            outcome = corrupt(work, binary, "v2-under-v1", candidate)
            # The native diagnostic prefixes the public rejection reason with its private scratch path.
            reason = "not byte for byte the canonical statement"
            require(reason in outcome["error"], "original guest refused the canonical statement")
            outcome["error"] = outcome["error"][outcome["error"].index(reason):]
            selector = FROZEN.flag
        else:
            (work / "model-pin").write_text(record["trained_identity"] + "\n")
            subprocess.run([sys.executable, "-IB", HERE / "boundary_run.py", "verify", work, binary,
                            "--profile", "b6b", "--guest-receipt", guest, "--candidate-spec", spec_path],
                           check=True, stdout=subprocess.PIPE)
            event = native_event(work, "guest-verify", "classified")
            require(event["trained_statement_identity"] == record["trained_identity"] and
                    event["verdict"] == record["verdict"] and event["whole_run_floor_bits"] == record["floor_bits"],
                    "independent classification with the correct model and security floor")
            outcome = {"accepted": True, "native_seconds": event["verify_seconds"], "verdict": event["verdict"],
                       "whole_run_floor_bits": event["whole_run_floor_bits"]}
            selector = candidate.flag
        require(inspect_receipt(guest, candidate)[0] == before, "public contents after replay")
    return dict(outcome, guest_binary_sha256=binary_hash, selected_flag=selector, frames=28,
                proof_bytes=record["proof_bytes"], archive_sha256=record["archive_sha256"],
                statement_sha256=record["statement_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--record", type=Path, default=HERE / "REVISION2_TRAINED_RESULT.json")
    parser.add_argument("--candidate-spec", type=Path, default=SPEC)
    parser.add_argument("--original-v1-guest", action="store_true")
    args = parser.parse_args()
    print(json.dumps(replay(args.binary, args.archive, args.record, args.candidate_spec.resolve(),
                            args.scratch, args.original_v1_guest)))
