"""Replay the retained public /1 packet or check rejection under a separately pinned profile."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import boundary_run as base
from trained_receipt import inspect_receipt
from proven_media.classifier_cli import CONTEXT
from proven_media.shieldstral_fast_runtime import NATIVE_MODELS

FROZEN = base.REPO / "ops/zkp-mvp/candidate/w16b6b-20261129/classifier-receipt.tar"
FLAG = "--dev-w16b6b-public-content-only"


def replay(binary, archive, flag, pin, accept, scratch):
    os.umask(0o077)
    baseline = base.read(base.HERE / "TRAINED_RESULT.json")
    base.require(base.sha(archive) == baseline["archive_sha256"], "frozen archive digest")
    kit = base.local_export("verify")
    expected = [f"segment-{i:03}.bin" for i in range(28)] + ["statement/statement.json"]
    with tempfile.TemporaryDirectory(dir=scratch) as temp:
        root = Path(temp)
        with tarfile.open(archive, "r:") as packet:
            members = packet.getmembers()
            base.require([m.name for m in members] == expected and all(m.isreg() for m in members), "frozen inventory")
            packet.extractall(root, filter="data")
        before, _ = inspect_receipt(root)
        base.require(before["segment_sha256"] == baseline["segment_sha256"] and
                     before["statement_sha256"] == baseline["statement_sha256"], "frozen files")
        cmd = [str(binary), "verify", flag, "--artifact", str(root), "--export", str(kit),
               "--tables",str(kit/"token_io"), "--policy",base.POLICY, "--label", CONTEXT,
               "--expect-statement",pin,"--min-bits","97"]
        env = dict(os.environ, HL_GPU="0", HL_GPU_REQUIRED="0", HL_PB_ORACLE="0", RAYON_NUM_THREADS="8",
                   ZK60_MODELS=str(NATIVE_MODELS))
        result = subprocess.run(cmd, env=env, capture_output=True)
        events=[json.loads(line) for line in result.stdout.splitlines() if line.startswith(b'{"event":')]
        passed=[e for e in events if e["event"]=="classified"]
        refused=[e for e in events if e["event"]=="refused"]
        if accept:
            base.require(result.returncode == 0 and len(passed)==1 and not refused, "frozen /1 accepted")
            e=passed[0]
            base.require(e["trained_statement_identity"]==pin==baseline["trained_identity"] and
                         e["whole_run_floor_bits"]==97 and e["verdict"]==before["verdict"] and
                         e["policy"]==base.POLICY,"frozen classification and identity")
            outcome={"accepted":True,"native_seconds":e["verify_seconds"]}
        else:
            base.require(result.returncode != 0 and len(refused)==1 and not passed and
                         "not byte for byte the canonical statement" in refused[0]["error"],
                         "wrong-profile receipt must fail at the verifier's public statement check")
            outcome={"accepted":False,"reason":"canonical statement differs under the selected profile"}
        after,_=inspect_receipt(root)
        base.require(before==after,"frozen statement and proof hashes after replay")
    return {**outcome,"proof_bytes":before["proof_bytes"],"frames":28,"archive_sha256":baseline["archive_sha256"],
            "guest_binary_sha256":base.sha(binary),"selected_flag":flag,"expected_identity":pin}


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary",type=Path)
    cli.add_argument("work",type=Path)
    cli.add_argument("--archive",type=Path,default=FROZEN)
    cli.add_argument("--other-flag")
    cli.add_argument("--other-pin",type=Path)
    args=cli.parse_args()
    base.require(bool(args.other_flag)==bool(args.other_pin),"both options for a distinct pinned profile")
    old=base.read(base.HERE/"TRAINED_RESULT.json")["trained_identity"]
    flag,pin=(args.other_flag,args.other_pin.read_text().strip()) if args.other_flag else (FLAG,old)
    if args.other_flag:
        base.require(flag != FLAG and pin != old and len(pin)==64,"distinct pinned profile")
    print(json.dumps(replay(args.binary.resolve(strict=True), args.archive, flag, pin, not args.other_flag, args.work)))
