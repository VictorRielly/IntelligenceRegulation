"""Exercise the W16B1 boundary candidate on the installed public pilot fixture.

Run each phase under the shared resource guard. Scratch holds the owner inputs.
The pin phase derives the model identity from the public guest kit before proving.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ASTRA = HERE.parent
REPO = ASTRA.parents[1]
PILOT = ASTRA / "app_multichunk_guest_20261128"
sys.path[:0] = [str(REPO / "apps/proven-media"), str(ASTRA / "w16r2_resident_app_candidate_20261112")]
POLICY = "shieldstral-1.0-3b-moderate-sexual/1"
FLAG = "--dev-w16b1-public-content-only"
PROFILE = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b1-dev-only/1"
EXPORT_SHA = "9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a"
BASE_RECEIPT = 669_561_472
BASE_BOUNDARY = 1_030_592
NEW_BOUNDARY = 3 * (4096 + 280) * 16 + 280 * (8 + 134 * 8 + 32 + 15 * 32)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def sha(file):
    with file.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def local_export(phase):
    if phase in ("fixture", "prove"):
        from proven_media.w16r2_runtime import EXPORT
        path = EXPORT
    else:
        pilot = read(PILOT / "native/RESULT.json")
        public = Path(pilot["public_scratch"]) / "received" / ("proven-media-" + pilot["post_id"])
        path = public / "public-store/verifier-export-w16r2-94643880"
    require(sha(path / "profile.json") == EXPORT_SHA, "installed public export identity")
    return path


def garden_ids():
    from proven_media.shieldstral_text import ShieldstralTextEncoder

    raw = REPO / "results/zk60_a24_app_20261107/posts/long.json"
    pins = read(ASTRA / "app_multichunk_pilot_20261126/PREFLIGHT.json")
    require(sha(raw) == pins["fixture_sha256"], "pilot fixture")
    text = ". ".join(read(raw)[0].split(". ")[1:3]) + "."
    require(hashlib.sha256(text.encode()).hexdigest() == pins["text_sha256"], "pilot text")
    tokenizer = ASTRA / "app_decision_refresh_20261104/tokenizers/tekken.json"
    ids = ShieldstralTextEncoder(tokenizer).content_ids(text)
    require(len(ids) == pins["content_tokens"] == 52, "pilot token count")
    return ids


def fixture(work, export):
    from engine import ResidentWriter

    ids = garden_ids()
    with (work / "content.ids").open("x") as f:
        f.write(",".join(map(str, ids)) + "\n")
    request = work / "activation-request.json"
    with request.open("x") as f:
        json.dump([dict(name="chunk", policy_id=POLICY, content_file=str(work / "content.ids"),
                        chunk_index=0)], f)
    ResidentWriter(export).write(request, work / "activations")


def main(args):
    os.umask(0o077)
    sys.path.insert(0, str(HERE))
    from candidate_spec import read_candidate
    candidate = read_candidate(args.candidate_spec)
    wide = args.profile == "b6b"
    require(wide or not args.candidate_spec, "compact profile required for a candidate spec")
    run_profile = candidate.profile if wide else PROFILE
    work = args.work.resolve(strict=True)
    require(not work.stat().st_mode & 0o077, "owner-only scratch required")
    public = work / "public"
    public.mkdir(mode=0o700, exist_ok=True)
    artifact = public / "receipt"
    if args.guest_receipt is not None:
        require(args.phase == "verify", "alternate receipt is for guest replay")
        artifact = args.guest_receipt.resolve(strict=True)
    model = local_export(args.phase)
    if args.phase == "fixture":
        return fixture(work, model)
    from proven_media import w16r2_runtime as installed
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS

    prover = args.phase == "prove"
    cmd = [str(args.binary.resolve(strict=True)), "prove" if prover else "verify",
           "--export", str(model), "--tables", str(model / "token_io"), "--policy", POLICY,
           "--label", CONTEXT, candidate.flag if wide else FLAG]
    if prover:
        cmd += ["--content-file", str(work / "content.ids"), "--chunk", "0",
                "--seq-dir", str(work / "activations/chunk"), "--out", str(artifact),
                "--owner-dir", str(work / "owner")]
    else:
        if args.phase == "pin":
            require(not artifact.exists(), "derive the kit pin before a proof exists")
            artifact = public / "empty-kit-check"
            artifact.mkdir(mode=0o700, exist_ok=True)
            pin = "0" * 64
        else:
            pin = (work / "model-pin").read_text().strip()
        cmd += ["--expect-statement", pin, "--min-bits", "97", "--artifact", str(artifact)]
        if args.phase == "owner":
            cmd[1] = "input-owner"
            cmd += ["--decommitment", str(work / "owner/input.dec"),
                    "--content-file", str(work / "content.ids")]
    env = dict(os.environ, ZK60_MODELS=str(NATIVE_MODELS), RAYON_NUM_THREADS="8",
               HL_GPU="1" if prover else "0", HL_GPU_REQUIRED="1" if prover else "0",
               HL_PB_ORACLE="0")
    require(not any(env.get(k) for k in ["DYLD_INSERT_LIBRARIES", "A26_FIXED_ENTROPY_FILE"]),
            "native proof randomness")
    if prover:
        env.update(installed.NATIVE_SETTINGS)
        if wide:
            # The compact PCS is implemented on CPU. Other classifier work may use Metal.
            env["HL_GPU_REQUIRED"] = "0"
            env["HL_OWNER_PRIVATE_DIR"] = str(work / "local-diagnostics")
    log_label = "guest-verify" if args.guest_receipt else args.phase
    logfile = work / (log_label + ".native.log")
    with logfile.open("wb") as log:
        raw = subprocess.run(cmd, env=env, stdout=log, stderr=subprocess.STDOUT)
    output = logfile.read_bytes()
    if args.phase == "pin":
        events = [json.loads(line) for line in output.splitlines() if line.startswith(b'{"event":"refused"')]
        require(raw.returncode != 0 and len(events) == 1 and events[0]["command"] == "classify-verify",
                "expected model-only pin check")
        match = re.fullmatch(r"the export's trained statement identity \(classifier run profile\) is "
                             r"([0-9a-f]{64}), not the pinned one", events[0]["error"])
        require(match is not None, "expected independent model identity")
        (work / "model-pin").write_text(match[1] + "\n")
        print("Public kit model identity", match[1])
        return
    if raw.returncode:
        raise RuntimeError(output.decode(errors="replace")[-1800:])
    if args.phase == "verify":
        statement = read(artifact / "statement/statement.json")
        require(statement["run_profile"] == run_profile and statement["trained_statement_identity"] == pin,
                "candidate statement profile or model")
        if candidate.parameter_line is not None:
            require(statement["parameter_line"] == candidate.parameter_line, "exact approved parameter line")
        require("boundaries-B_in-B_out-and-interior-log_n12-rate8-pad280-rows134-sites2"
                in statement["parameter_line"], "candidate boundary geometry")
        require(statement["T"] == 128 and statement["blocks"] == 26 and statement["whole_run_floor_bits"] >= 97,
                "complete classifier and bound")
        ref = read(PILOT / "native/c0.sexual.native.json")["verified"]
        require(statement["policy"] == ref["policy"] and statement["verdict"] == ref["verdict"]
                and statement["content_length_n"] == 52, "installed pilot comparison")
        segs = sorted(artifact.glob("segment-*.bin"))
        sizes = [s.stat().st_size for s in segs]
        require([f"segment-{i:03d}.bin" for i in range(28)] == [s.name for s in segs], "28 native stages")
        expected = [1_415_192] + [25_570_824 + NEW_BOUNDARY - BASE_BOUNDARY] * 26 + [3_304_856 + NEW_BOUNDARY - BASE_BOUNDARY]
        if wide:
            for i, file in enumerate(segs):
                with file.open("rb") as stream:
                    require(stream.read(8) == (b"HLB6BE01" if i in (0, 27) else b"HLB6BB01"),
                            "compact stage format")
            require(sum(sizes) < 50_000_000, "complete compact receipt size target")
        else:
            require(sizes == expected, "measured segment sizes")
        events = [json.loads(l) for l in output.splitlines() if l.startswith(b'{"event":"classified"')]
        require(len(events) == 1 and events[0]["trained_statement_identity"] == pin
                and events[0]["whole_run_floor_bits"] == statement["whole_run_floor_bits"], "fresh acceptance")
        print(json.dumps(dict(profile=run_profile, model_identity=pin, verifier_sha256=sha(args.binary),
                              verdict=statement["verdict"], floor_bits=statement["whole_run_floor_bits"],
                              proof_bytes=sum(sizes), **({} if wide else {"boundary_opening_bytes":NEW_BOUNDARY}),
                              saved_bytes=BASE_RECEIPT-sum(sizes), sizes=sizes,
                              segment_sha256=[sha(file) for file in segs]), indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("phase", choices=("pin", "fixture", "prove", "verify", "owner"))
    cli.add_argument("work", type=Path)
    cli.add_argument("binary", type=Path)
    cli.add_argument("--candidate-spec", type=Path)
    cli.add_argument("--guest-receipt", type=Path)
    cli.add_argument("--profile", choices=("b1", "b6b"), default="b1")
    main(cli.parse_args())
