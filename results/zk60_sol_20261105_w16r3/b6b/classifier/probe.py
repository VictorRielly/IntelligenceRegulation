"""Qualify the real first classifier block without publishing a partial receipt."""

import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ASTRA = HERE.parents[2] / "zk60_astra_20261026/app_small_receipt_20261129"
sys.path.insert(0, str(ASTRA))
import boundary_run as baseline


def run(work, binary):
    os.umask(0o077)
    work.mkdir(mode=0o700)
    public = work / "public"
    public.mkdir(mode=0o700)
    model = baseline.local_export("prove")
    baseline.fixture(work, model)
    from proven_media import w16r2_runtime as installed
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS

    env = dict(os.environ)
    baseline.require(not any(env.get(k) for k in ("DYLD_INSERT_LIBRARIES", "A26_FIXED_ENTROPY_FILE")),
                     "native OS entropy")
    env.update(installed.NATIVE_SETTINGS)
    env.update(ZK60_MODELS=str(NATIVE_MODELS), RAYON_NUM_THREADS="8", HL_GPU="1",
               HL_GPU_REQUIRED="0", HL_PB_ORACLE="0", HL_B6B_CORE_PROBE="1",
               HL_OWNER_PRIVATE_DIR=str(work / "diagnostic"))
    cmd = [str(binary), "prove", "--export", str(model), "--tables", str(model / "token_io"),
           "--policy", baseline.POLICY, "--label", CONTEXT, "--dev-w16b6b-public-content-only",
           "--content-file", str(work / "content.ids"), "--chunk", "0",
           "--seq-dir", str(work / "activations/chunk"), "--out", str(public / "unpublished"),
           "--owner-dir", str(work / "unpublished-owner")]
    with (work / "probe.native.log").open("xb") as log:
        result = subprocess.run(cmd, env=env, stdout=log, stderr=subprocess.STDOUT)
    output = (work / "diagnostic/refusals.log").read_text(errors="replace")
    m = re.findall(r"B6B_REAL_CORE_PROBE_ACCEPTED: (\d+) compact A/H bytes, verified M and native slots;", output)
    if result.returncode == 0 or len(m) != 1:
        raise RuntimeError("first-block probe did not reach its explicit stop condition. See the owner scratch log.")
    baseline.require(not (public / "unpublished/statement/statement.json").exists(), "no partial receipt publication")
    with binary.open("rb") as file:
        binary_digest = file_digest(file, "sha256").hexdigest()
    report = {
        "scope": "first trained classifier block only, native slot and M verification with attached B6b tower",
        "block_opening_bytes": int(m[0]),
        "accepted_core_view": True,
        "verified_outer_transcript_agreement": True,
        "full_classifier_proved": False,
        "binary_sha256": binary_digest,
    }
    with (work / "PROBE.json").open("x") as file:
        json.dump(report, file, indent=2)
        file.write("\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("work", type=Path)
    cli.add_argument("binary", type=Path)
    args = cli.parse_args()
    run(args.work.resolve(), args.binary.resolve(strict=True))
