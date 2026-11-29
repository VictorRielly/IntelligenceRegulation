"""Measure one real classifier request and replay it with a separate native verifier."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import boundary_run as base
from candidate_spec import FROZEN, read_candidate
from proven_media.classifier_cli import CONTEXT
from proven_media.shieldstral_fast_runtime import NATIVE_MODELS
from proven_media.w16r2_runtime import NATIVE_SETTINGS

PROFILES = {
    "r2": ("--dev-w16r2-public-content-only", 669_561_472),
    "b1": ("--dev-w16b1-public-content-only", 659_442_304),
    "b6b": (FROZEN.flag, None),
    "b6b-v2": ("--dev-w16b6b-v2-public-content-only", None),
}


def fixture_files(source):
    ids = source / "content.ids"
    directory = source / "activations/chunk"
    record = base.read(source / "activations/complete.json")
    pins = base.read(base.ASTRA / "app_multichunk_pilot_20261126/PREFLIGHT.json")
    text = ". ".join(base.read(base.REPO / "results/zk60_a24_app_20261107/posts/long.json")[0].split(". ")[1:3]) + "."
    from hashlib import sha256
    from proven_media.shieldstral_text import ShieldstralTextEncoder
    base.require(sha256(text.encode()).hexdigest() == pins["text_sha256"], "pinned garden text")
    encoder = ShieldstralTextEncoder(base.ASTRA / "app_decision_refresh_20261104/tokenizers/tekken.json")
    base.require(encoder.content_ids(text) == tuple(map(int, ids.read_text().strip().split(","))),
                 "original input token sequence")
    item, = record["items"]
    base.require(record["profile_sha256"] == base.EXPORT_SHA and record["layers"] == 26 and
                 item["content_total"] == 52 and item["policy_id"] == base.POLICY and item["chunk"] == {"index": 0, "start": 0, "end": 52},
                 "public fixture and policy")
    names = {f"x_{side}_L{i:02}.bin" for i in range(26) for side in ("in", "out")}
    base.require(set(item["files"]) == names, "52 activation planes")
    for name, desc in item["files"].items():
        f = directory / name
        base.require(f.stat().st_size == desc["bytes"] and base.sha(f) == desc["sha256"], "pinned activation")
    return ids, directory


def run(args):
    os.umask(0o077)
    root = args.work.resolve(strict=True)
    base.require(not (root.stat().st_mode & 0o077), "owner-only measurement directory")
    flag, extent = PROFILES[args.profile]
    compact = FROZEN
    if args.profile == "b6b-v2":
        from replay_revision2 import SPEC
        compact = read_candidate(SPEC)
        record = base.read(base.HERE / "REVISION2_TRAINED_RESULT.json")
        base.require(flag == compact.flag and compact.profile == record["profile"] and
                     base.sha(SPEC) == record["qualification_inputs_and_crosschecks"]["chosen_spec_sha256"],
                     "qualified revision 2 parameters")
    binary = args.binary.resolve(strict=True)
    public_dir = root / "public"
    public_dir.mkdir(mode=0o700, exist_ok=True)
    proof = public_dir / "receipt"
    prove = args.phase == "prove"
    kit = base.local_export("prove" if prove else "verify")
    if args.profile == "r2":
        model_pin = base.read(base.PILOT / "native/c0.sexual.native.json")["verified"]["trained_statement_identity"]
    elif args.profile == "b1":
        model_pin = base.read(base.HERE / "BOUNDARY_RESULT.json")["result"]["model_identity"]
    elif args.profile == "b6b-v2":
        model_pin = record["trained_identity"]
    else:
        model_pin = base.read(base.HERE / "TRAINED_RESULT.json")["trained_identity"]
    command = [str(binary), args.phase, flag, "--export", str(kit), "--tables", str(kit / "token_io"),
               "--policy", base.POLICY, "--label", CONTEXT]
    env = dict(os.environ, ZK60_MODELS=str(NATIVE_MODELS), RAYON_NUM_THREADS="8",
               HL_PB_ORACLE="0", HL_GPU_REQUIRED="0", HL_GPU="1" if prove else "0",
               HL_OWNER_PRIVATE_DIR=str(root / "private-diagnostics"))
    base.require(not any(env.get(k) for k in ("DYLD_INSERT_LIBRARIES","A26_FIXED_ENTROPY_FILE")), "fresh proof coins")
    if prove:
        ids, planes = fixture_files(args.fixture)
        command.extend(["--content-file", str(ids), "--chunk", "0", "--seq-dir", str(planes),
                        "--out", str(proof), "--owner-dir", str(root / "owner")])
        env.update(NATIVE_SETTINGS, HL_PB_TIMING="1")
    else:
        command.extend(["--expect-statement", model_pin, "--min-bits", "97", "--artifact", str(proof)])
        if args.profile in ("b6b", "b6b-v2"):
            env["HL_PB_TIMING"] = "1"
    log = root / (args.phase + ".native.log")
    with log.open("xb") as f:
        result = subprocess.run(command, env=env, stdout=f, stderr=subprocess.STDOUT)
    base.require(result.returncode == 0, f"native {args.phase} returned {result.returncode}; inspect owner-local log")
    ev = "proved" if prove else "classified"
    events = [json.loads(l) for l in log.read_bytes().splitlines() if l.startswith(b'{"event":"' + ev.encode() + b'"')]
    event, = events
    base.require(event["verdict"] == "not-flagged" and event["whole_run_floor_bits"] == 97 and
                 event["policy"] == base.POLICY and event["chunk"] == 0 and event["chunks"] == 1, "original result")
    public = {k:v for k,v in event.items() if k not in ("run","owner_dir","statement","input_token_endpoint_root")}
    if prove:
        size = event["receipt_bytes"]
        right_size = size == extent if extent is not None else 0 < size < 50_000_000
        base.require(event["segments"] == 28 and right_size, "receipt size and stage count")
        public["settings"] = {k: env[k] for k in sorted(set(NATIVE_SETTINGS) |
            {"HL_PB_TIMING","HL_PB_ORACLE","HL_GPU","HL_GPU_REQUIRED","RAYON_NUM_THREADS"})}
    else:
        st = base.read(proof / "statement/statement.json")
        name = {"b1":base.PROFILE, "r2":base.PROFILE.replace("w16b1-dev-only/1","w16r2-dev-only/2"),
                "b6b":FROZEN.profile, "b6b-v2":compact.profile}[args.profile]
        if compact.parameter_line is not None:
            base.require(st["parameter_line"] == compact.parameter_line, "qualified parameter wording")
        base.require(st["run_profile"] == name and st["T"] == 128 and st["blocks"] == 26 and
                     st["content_length_n"] == 52 and st["trained_statement_identity"] == model_pin, "trained statement")
    public["binary_sha256"] = base.sha(binary)
    print(json.dumps(public))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("phase", choices=("prove","verify"))
    ap.add_argument("profile", choices=PROFILES)
    ap.add_argument("work", type=Path)
    ap.add_argument("binary", type=Path)
    ap.add_argument("fixture", type=Path)
    run(ap.parse_args())
