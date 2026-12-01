"""Reconcile the complete native candidate with the public-only guest replay."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import stat
import struct


PROFILE = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6b-dev-only/1"
BASELINE = 669_561_472


def need(ok, what):
    if not ok:
        raise ValueError(what)


def read_json(path):
    return json.loads(path.read_bytes())


def frame_list(receipt):
    names = [f"segment-{i:03}.bin" for i in range(28)] + ["statement/statement.json"]
    actual = {p.relative_to(receipt).as_posix() for p in receipt.rglob("*") if not p.is_dir()}
    need(actual == set(names), "public-only inventory of 28 frames and one statement")
    out = {}
    binding = end = None
    for i, name in enumerate(names):
        p = receipt / name
        n = p.lstat()
        need(stat.S_ISREG(n.st_mode), "receipt contains only regular files")
        with p.open("rb") as f:
            if i < 28:
                if i in (0, 27):
                    need(f.read(8) == b"HLB6BE01", "compact endpoint envelope")
                header = f.read(88)
                magic = b"HLPCLIN1" if i == 0 else (b"HLPCLOT1" if i == 27 else b"HLB6BB01")
                need(header[:8] == magic and struct.unpack_from("<QQ", header, 40) == (28, i),
                     "expected stage type and index")
                if i:
                    need(header[8:40] == binding and header[56:88] == end,
                         "successive transcript positions")
                binding = header[8:40]
                f.seek(-32, 2)
                end = f.read(32)
                f.seek(0)
            out[name] = {"bytes": n.st_size, "sha256": file_digest(f, "sha256").hexdigest()}
    return out


def reconcile(args):
    origin, guest = frame_list(args.receipt), frame_list(args.guest)
    need(origin == guest, "guest replayed exactly the prover's bytes")
    st = read_json(args.guest / "statement/statement.json")
    pin = args.pin.read_text().strip()
    need(st["run_profile"] == PROFILE and st["T"] == 128 and st["blocks"] == 26
         and st["trained_statement_identity"] == pin, "pinned 26-block trained classifier")
    events = [json.loads(line) for line in args.guest_log.read_bytes().splitlines()
              if line.startswith(b'{"event":"classified"')]
    need(len(events) == 1, "one accepted guest verification")
    event = events[0]
    need(event["trained_statement_identity"] == pin and event["policy"] == st["policy"]
         and event["verdict"] == st["verdict"]
         and event["whole_run_floor_bits"] == st["whole_run_floor_bits"] == 97
         and event["published_by"] in ("this verifier", "an earlier verifier (re-checked byte for byte)"),
         "accepted policy, verdict and 97-bit floor")
    guard = read_json(args.guest_guard)
    pin_guard = read_json(args.pin_guard)
    proof_guard = read_json(args.proof_guard)
    need(all(g["exit"] == 0 and g["child_rc"] == 0 for g in (pin_guard, proof_guard, guard)),
         "successful pre-pin, prove, and independent guest jobs")
    need(len({g["run_id"] for g in (pin_guard, proof_guard, guard)}) == 3
         and pin_guard["ts_end"] < proof_guard["ts_end"] < guard["ts_end"],
         "independent model pin derived before the proof and guest replay")
    cmd = guard["cmd"]
    need("verify" in cmd and "--profile" in cmd and cmd[cmd.index("--profile") + 1] == "b6b",
         "guarded candidate verification entrypoint")
    if "--guest-receipt" in cmd:
        need(Path(cmd[cmd.index("--guest-receipt") + 1]).resolve() == args.guest.resolve(),
             "explicit guest input was the audited public-only copy")
    def binary_hash(g):
        paths = [Path(item) for item in g["cmd"] if item.endswith("/zk60_classify")]
        need(len(paths) == 1, "one pinned native entrypoint per run")
        with paths[0].open("rb") as handle:
            return file_digest(handle, "sha256").hexdigest()
    prover_build = binary_hash(proof_guard)
    guest_build = binary_hash(guard)
    need(prover_build != guest_build, "independent guest executable")
    # Bind the native verifier's own wrapper output to the framed bytes.
    # This also covers wrappers that select the guest copy after guard admission.
    summary = read_json(args.guest_summary)
    frames = [x for n, x in origin.items() if n.startswith("segment-")]
    need(summary["segment_sha256"] == [x["sha256"] for x in frames]
         and summary["sizes"] == [x["bytes"] for x in frames]
         and summary["profile"] == PROFILE and summary["model_identity"] == pin
         and summary["verifier_sha256"] == guest_build,
         "verification wrapper matches the hashes and sizes of all 28 audited frames")
    proof = sum(x["bytes"] for n, x in origin.items() if n.startswith("segment-"))
    total = sum(x["bytes"] for x in origin.values())
    need(0 < proof <= total < 50_000_000, "receipt including statement is strictly below 50 MB")
    return {"profile": PROFILE, "proof_bytes": proof, "total_file_bytes": total,
            "baseline_proof_bytes": BASELINE, "proof_reduction_percent": 100 * (1 - proof / BASELINE),
            "blocks": 26, "frames": 28, "reported_floor_bits": 97, "verdict": st["verdict"],
            "proof_guard_run": proof_guard["run_id"], "pin_guard_run": pin_guard["run_id"],
            "guest_guard_run": guard["run_id"], "guest_identical_to_prover": True,
            "prover_binary_sha256": prover_build, "guest_binary_sha256": guest_build,
            "files": origin}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for flag in ("receipt", "guest", "pin", "guest-log", "guest-summary", "pin-guard", "proof-guard", "guest-guard"):
        ap.add_argument("--" + flag, type=Path, required=True)
    options = ap.parse_args()
    print(json.dumps(reconcile(options), indent=2))
