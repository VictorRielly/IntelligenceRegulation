"""Recount the retained public receipt and bind it to the native replay evidence."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import sys
import tarfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ASTRA = ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129"
KIT = ROOT / "ops/zkp-mvp/candidate/w16b6b-20261129"
LIMIT = 50_000_000
STATEMENT = "statement/statement.json"
FRAMES = [f"segment-{i:03}.bin" for i in range(28)]


def need(ok, what):
    if not ok:
        raise ValueError(what)


def sha(path):
    with path.open("rb") as handle:
        return file_digest(handle, "sha256").hexdigest()


def proof_ceiling(blocks):
    sys.path.insert(0, str(HERE.parent))
    try:
        from size_plan import model
    finally:
        sys.path.pop(0)
    price = model()["variants"]["separate_terminal_trees"]["w16b1_with_astra_frontier_subtotal_bytes"]
    # The preliminary structural model predates each 8-byte tower wire tag.
    return price + 8 * blocks


def replay(archive, verifier, guest, trained):
    records = guest["files"]
    need(set(records) == set(FRAMES + [STATEMENT]), "public proof inventory")
    seen = set()
    frame_bytes = []
    archive_digest = sha(archive)
    archive_bytes = archive.stat().st_size
    need((archive_digest, archive_bytes) == (trained["archive_sha256"], trained["archive_bytes"]),
         "retained archive identity")
    with tarfile.open(archive, "r:") as receipt:
        for member in receipt:
            name = member.name
            need(member.isfile() and name in records and name not in seen, "unexpected archive member")
            seen.add(name)
            with receipt.extractfile(member) as source:
                need({"bytes": member.size, "sha256": file_digest(source, "sha256").hexdigest()} == records[name],
                     f"size or hash differs from the independently verified inventory: {name}")
            if name != STATEMENT:
                frame_bytes.append(member.size)
            else:
                with receipt.extractfile(member) as source:
                    statement = json.load(source)
    need(seen == set(records) and len(frame_bytes) == 28, "complete 29-file public-only TAR")
    need([records[k]["sha256"] for k in FRAMES] == trained["segment_sha256"]
         and [records[k]["bytes"] for k in FRAMES] == trained["segment_bytes"]
         and records[STATEMENT]["sha256"] == trained["statement_sha256"], "native frame and statement inventory")
    need(statement["T"] == 128 and statement["blocks"] == guest["blocks"] == 26
         and statement["run_profile"] == guest["profile"] == trained["profile"]
         and statement["trained_statement_identity"] == trained["trained_identity"]
         and statement["whole_run_floor_bits"] == guest["reported_floor_bits"] == trained["floor_bits"] == 97
         and statement["verdict"] == guest["verdict"] == trained["verdict"]
         and statement["content_length_n"] == trained["content_length"] == 52, "native verification result")
    proof = sum(frame_bytes)
    statement_bytes = records[STATEMENT]["bytes"]
    total = proof + statement_bytes
    need(proof == guest["proof_bytes"] == trained["proof_bytes"] == sum(trained["components"].values())
         and statement_bytes == trained["statement_bytes"]
         and total == guest["total_file_bytes"] == trained["total_file_bytes"]
         and 0 < proof < total < archive_bytes < LIMIT, "proof, statement, and TAR byte counts")
    baseline = trained["native_controls"]["baseline"]
    binary = sha(verifier)
    need(baseline["verified"] and baseline["legacy_frames_rehashed"] == 28
         and baseline["whole_run_floor_bits"] == 97
         and binary == guest["guest_binary_sha256"] == trained["guest_binary_sha256"] == baseline["verifier_sha256"]
         and binary != guest["prover_binary_sha256"], "frozen proof accepted by the same independent CPU binary")
    old = baseline["proof_bytes"]
    need(old == guest["baseline_proof_bytes"] == trained["old_receipt_bytes"], "frozen legacy proof size")
    controls = ("base-path", "boundary-path", "tower-length")
    need(all(trained["native_controls"][name]["accepted"] is False for name in controls), "native negative controls")
    need(guest["guest_guard_run"] == trained["guard_phases"]["guest"]["run_id"], "independent replay guard")
    phases = trained["guard_phases"]
    need(guest["proof_guard_run"] == phases["prove"]["run_id"], "complete trained proving guard")
    ceiling = proof_ceiling(statement["blocks"])
    need(proof <= ceiling == trained["canonical_wire_limit"] < LIMIT, "structural canonical proof ceiling")
    return {
        "scope": "installed Shieldstral 3B public development classifier, T128, one pinned input",
        "profile": guest["profile"],
        "verified_files": len(seen), "proof_frames": len(frame_bytes), "trained_blocks": statement["blocks"],
        "proof_bytes": proof, "statement_bytes": statement_bytes, "total_file_bytes": total,
        "archive_overhead_bytes": archive_bytes - total, "archive_bytes": archive_bytes,
        "archive_sha256": archive_digest, "decimal_mb": proof / 1_000_000,
        "baseline_proof_bytes": old, "bytes_saved": old - proof,
        "reduction_percent": 100 * (old - proof) / old,
        "baseline_to_compact_ratio": old / proof, "strict_proof_byte_limit": LIMIT,
        "bytes_below_proof_limit": LIMIT - proof,
        "additional_bytes_before_reaching_limit": LIMIT - 1 - proof,
        "measured_archive_bytes_below_proof_limit": LIMIT - archive_bytes,
        "canonical_proof_only_ceiling_bytes": ceiling,
        "independent_cpu_replay_guard": guest["guest_guard_run"], "cpu_verifier_sha256": binary,
        "guarded_proving_seconds_including_setup": phases["prove"]["child_wall_seconds"],
        "guarded_cpu_replay_seconds_including_setup": phases["guest"]["child_wall_seconds"],
        "reported_floor_bits": 97, "verdict": guest["verdict"],
        "frozen_w16r2_accepted": True, "negative_controls_rejected": list(controls),
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", type=Path, default=KIT / "classifier-receipt.tar")
    ap.add_argument("--verifier", type=Path, default=KIT / "zk60_classify")
    ap.add_argument("--guest-audit", type=Path, default=HERE / "GUEST_VERIFICATION_AUDIT.json")
    ap.add_argument("--trained-result", type=Path, default=ASTRA / "TRAINED_RESULT.json")
    args = ap.parse_args()
    guest = json.loads(args.guest_audit.read_bytes())
    trained = json.loads(args.trained_result.read_bytes())
    print(json.dumps(replay(args.archive, args.verifier, guest, trained), indent=2))
