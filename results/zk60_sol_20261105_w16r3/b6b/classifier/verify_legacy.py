"""Replay one pinned W16R2 guest receipt through the B6b-enabled verifier."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ASTRA = HERE.parents[2] / "zk60_astra_20261026"
PILOT = ASTRA / "app_multichunk_guest_20261128/native"
sys.path.insert(0, str(ASTRA / "app_small_receipt_20261129"))
import boundary_run as baseline


MANIFEST_SHA = "3dc03eb1d63b8dbef2b513ea4ea31259bdb88258d5aeb05cf7554c8a38932a94"
PROFILE = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16r2-dev-only/2"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def object_path(objects, digest):
    require(re.fullmatch(r"[0-9a-f]{64}", digest), "canonical object name")
    obj = objects / digest[:2] / digest
    require(obj.is_file() and not obj.is_symlink(), "regular guest object")
    return obj


def object_json(objects, digest):
    raw = object_path(objects, digest).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, "guest object SHA-256")
    return json.loads(raw)


def copy_object(objects, digest, dest):
    h = hashlib.sha256()
    with object_path(objects, digest).open("rb") as src, dest.open("xb") as dst:
        while data := src.read(1 << 20):
            h.update(data)
            dst.write(data)
    require(h.hexdigest() == digest, "copied proof bytes differ from guest manifest")
    return dest.stat().st_size


def run(work, binary):
    os.umask(0o077)
    work.mkdir(mode=0o700)
    record = baseline.read(PILOT / "RESULT.json")
    require(record["passed"], "original authenticated guest run")
    receipt_manifest = PILOT / "manifest.json"
    require(sha(receipt_manifest) == MANIFEST_SHA, "pinned original guest manifest")
    entry = next(c for c in baseline.read(receipt_manifest)["entries"] if c["chunk"] == 0)
    objects = Path(record["public_scratch"]) / "received" / ("proven-media-" + record["post_id"])
    objects /= "public-store/bundle-store/objects"
    inventory = object_json(objects, entry["bundle"]["manifest_sha256"])
    ref = baseline.read(PILOT / "c0.sexual.native.json")["verified"]
    expected = ref["trained_statement_identity"]
    require(re.fullmatch(r"[0-9a-f]{64}", expected), "independently pinned original model identity")
    st = object_json(objects, inventory["statement_sha256"])
    require(st["run_profile"] == PROFILE and st["trained_statement_identity"] == expected
            and st["blocks"] == 26 and st["T"] == 128 and st["whole_run_floor_bits"] == 97, "original claim and profile")

    artifact = work / "receipt"
    (artifact / "statement").mkdir(parents=True)
    copy_object(objects, inventory["statement_sha256"], artifact / "statement/statement.json")
    require(len(inventory["segments"]) == 28, "original classifier stage count")
    sizes = []
    for i, item in enumerate(inventory["segments"]):
        normal = f"segment-{i:03d}.bin"
        require(item["file"] == normal, "ordered legacy frame name")
        n = copy_object(objects, item["sha256"], artifact / normal)
        require(n == item["bytes"], "legacy frame extent")
        sizes.append(n)
    require(sum(sizes) == 669_561_472, "legacy proof payload")

    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS

    kit = baseline.local_export("verify")
    cmd = [str(binary), "verify", "--export", str(kit), "--tables", str(kit / "token_io"),
           "--policy", ref["policy"], "--label", CONTEXT, "--dev-w16r2-public-content-only",
           "--artifact", str(artifact), "--expect-statement", expected, "--min-bits", "97"]
    env = dict(os.environ, ZK60_MODELS=str(NATIVE_MODELS), RAYON_NUM_THREADS="8",
               HL_GPU="0", HL_GPU_REQUIRED="0", HL_PB_ORACLE="0")
    with (work / "verify.native.log").open("xb") as log:
        result = subprocess.run(cmd, env=env, stdout=log, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"legacy verifier exited {result.returncode}. See verify.native.log.")
    accepted = [json.loads(line) for line in (work / "verify.native.log").read_bytes().splitlines()
                if line.startswith(b'{"event":"classified"')]
    require(len(accepted) == 1 and accepted[0]["trained_statement_identity"] == expected
            and accepted[0]["whole_run_floor_bits"] == 97 and accepted[0]["verdict"] == ref["verdict"],
            "legacy replay result")
    report = {"profile": PROFILE, "legacy_frames_rehashed": len(sizes),
              "proof_bytes": sum(sizes), "whole_run_floor_bits": 97,
              "verified": True, "statement_sha256": inventory["statement_sha256"], "verifier_sha256": sha(binary)}
    print(json.dumps(report, indent=2))
    with (work / "LEGACY.json").open("x") as file:
        json.dump(report, file, indent=2)
        file.write("\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("work", type=Path)
    cli.add_argument("binary", type=Path)
    options = cli.parse_args()
    run(options.work.resolve(), options.binary.resolve(strict=True))
