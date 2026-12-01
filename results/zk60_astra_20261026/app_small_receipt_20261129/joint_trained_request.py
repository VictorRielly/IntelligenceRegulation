"""Timed and negative-control leaves for one trained joint classifier request."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import boundary_run as base
import d86_inference as raw
import joint_receipt_census as joint

APPROVED = HERE / "JOINT_PARAMETER_WORDS_APPROVED.json"
WORDS = "286eaf560d5a88add0a06ae68f20bc952dff95e60ae733e44aa9cdb8c7ea72a9"
DAMAGES = ("missing-opening", "interior-transcript", "final-path")
CANONICAL = "not byte for byte the canonical statement"
TRAINED_CAPTURE_FILES = ("witness.clock.json","prove.clock.json","cpu-verify.clock.json","prove.native.log","cpu-verify.native.log")


def settings():
    spec = base.read(APPROVED)
    line = spec["qualified_input_request_parameter_line"]
    base.require(hashlib.sha256(line.encode("ascii")).hexdigest() == WORDS == spec["parameter_line_sha256"]
                 and spec["profile"] in line and spec["flag"] == "--dev-w16b6j-public-content-only",
                 "approved J selector and verbatim parameter line")
    return spec


def prompt(ids):
    from proven_media.w16r2_runtime import Runtime
    template, = [t for t in Runtime.templates() if t.policy_id == base.POLICY]
    plan, = template.plan(len(ids))
    tokens = list(template.prompt_ids(ids, plan))
    row = len(template.prefix) + len(ids) + len(template.suffix) - 1
    base.require(len(tokens) == 128 and len(ids) == 52 and row == 124 and tokens[row] == 4
                 and tokens[row+1:] == [11]*3, "one 52-token T128 garden request")
    return dict(tokens=tokens, verdict_row=row, content=len(ids))


def prompt_hash(item):
    return hashlib.sha256(json.dumps(item, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def raw_clock(work):
    clock = raw.shared_clock
    before = raw.raw_slot()
    raw.prepare(work)
    original = raw.file_id(raw.CHECKPOINT)
    base.require(raw.digest(raw.CHECKPOINT) == raw.WEIGHTS_SHA, "original D86 BF16 checkpoint")
    start = clock()
    item = prompt(base.garden_ids())
    raw.save(work/"workload.json", {"prompts":[item]})
    env = dict(os.environ, HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1")
    subprocess.run([raw.MLX_PYTHON, "-IB", raw.__file__, "mlx-single", work], env=env, check=True)
    output = raw.read(work/"mlx-output.json")
    answer, = output["answers"]
    batch, = output["batches"]
    end = batch["end"]
    base.require(start <= output["ready"] <= batch["start"] < end <= clock()
                 and answer["index"] == answer["post_index"] == 0 and not answer["flagged"]
                 and all(math.isfinite(answer[k]) for k in ("yes_logit","no_logit"))
                 and original == raw.file_id(raw.CHECKPOINT) and before == raw.raw_slot(), "isolated raw decision and clocks")
    return dict(seconds=end-start, prefill_s=end-batch["start"], prompt_sha256=prompt_hash(item),
                positions=128, content_tokens=52, weights_sha256=raw.WEIGHTS_SHA,
                device=output["device"], flagged=answer["flagged"], guard_id=before["exclusive_guard"])


def invoke_native(work, label, binary, command, flag, extra):
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS
    from proven_media.w16r2_runtime import NATIVE_SETTINGS
    proving = command == "prove"
    kit = base.local_export("prove" if proving else "verify")
    args = [binary, command, flag, "--export", kit, "--tables", kit/"token_io",
            "--policy", base.POLICY, "--label", CONTEXT, *extra]
    base.require(not os.environ.get("DYLD_INSERT_LIBRARIES") and not os.environ.get("A26_FIXED_ENTROPY_FILE"),
                 "fresh uninstrumented native randomness")
    env = {k:v for k,v in os.environ.items() if not k.startswith("HL_")}
    if proving:
        env.update(NATIVE_SETTINGS)
    env.update(HL_GPU=str(int(proving)), HL_GPU_REQUIRED="0", HL_PB_ORACLE="0",
               RAYON_NUM_THREADS="8", ZK60_MODELS=str(NATIVE_MODELS), HL_OWNER_PRIVATE_DIR=str(work/"private-diagnostics"))
    log = work/(label+".native.log")
    with log.open("xb") as f:
        start = raw.shared_clock()
        rc = subprocess.run(args, stdout=f, stderr=subprocess.STDOUT, env=env).returncode
        end = raw.shared_clock()
    return dict(start=start, end=end, exit=rc)


def native_decision(work, label, rc, expected):
    log = work/(label+".native.log")
    events = [json.loads(s) for s in log.read_bytes().splitlines() if s.startswith(b'{"event":')]
    decisions = [e for e in events if e["event"] in ("proved","refused","classified","content-checked")]
    base.require(len(decisions) == 1 and decisions[0]["event"] == expected and
                 ((rc != 0) if expected == "refused" else (rc == 0)), "native outcome for "+label)
    return decisions[0]


def native(work, label, binary, command, flag, extra, expected):
    timing = invoke_native(work,label,binary,command,flag,extra)
    return native_decision(work,label,timing["exit"],expected), timing["end"]


def check_args(receipt, pin):
    return ["--artifact", receipt, "--min-bits", "97", "--expect-statement", pin]


def pin_model(work, guest, flag):
    empty = work/"model-only"
    empty.mkdir(mode=0o700)
    event, _ = native(work,"pin",guest,"verify",flag,check_args(empty,"0"*64),"refused")
    m = re.fullmatch(r"the export's trained statement identity \(classifier run profile\) is ([0-9a-f]{64}), not the pinned one",
                     event["error"])
    base.require(m and event["command"] == "classify-verify", "derive model pin from the independent guest export")
    return m[1]


def trained_capture(work, prover, guest, expected_pin):
    spec = settings()
    out = work/"public"/"receipt"
    out.parent.mkdir(mode=0o700)
    kit = base.local_export("prove")
    start = raw.shared_clock()
    base.fixture(work, kit)
    witness_ready = raw.shared_clock()
    raw.save(work/"witness.clock.json",dict(start=start,end=witness_ready))
    prove_args = ["--content-file",work/"content.ids","--chunk","0","--seq-dir",work/"activations/chunk",
                  "--out",out,"--owner-dir",work/"owner"]
    for label,binary,command,extra in (("prove",prover,"prove",prove_args),
                                       ("cpu-verify",guest,"verify",check_args(out,expected_pin))):
        timing = invoke_native(work,label,binary,command,spec["flag"],extra)
        raw.save(work/(label+".clock.json"),timing)
        base.require(timing["exit"]==0,"trained "+label+" completed successfully")
    return dict(input_sha256={name:base.sha(work/name) for name in TRAINED_CAPTURE_FILES},
                source_sha256=base.sha(work/"source.json"), builds_sha256=base.sha(work/"builds.json"))


def trained_readback(work, capture, expected_pin):
    from profile_revision2 import qualified_fixture
    base.require(capture["source_sha256"] == base.sha(work/"source.json")
                 and capture["builds_sha256"] == base.sha(work/"builds.json")
                 and capture["input_sha256"] == {name:base.sha(work/name) for name in TRAINED_CAPTURE_FILES},
                 "same measured J source, binaries, clocks and native logs")
    witness,proof,guest = [base.read(work/(label+".clock.json")) for label in ("witness","prove","cpu-verify")]
    start,witness_ready,end,verified = witness["start"],witness["end"],proof["end"],guest["end"]
    base.require(all(math.isfinite(t) for t in (start,witness_ready,proof["start"],end,guest["start"],verified))
                 and 0 <= start < witness_ready <= proof["start"] < end <= guest["start"] < verified,
                 "ordered witness, proof and guest boundaries on the original clock")
    proved = native_decision(work,"prove",proof["exit"],"proved")
    accepted = native_decision(work,"cpu-verify",guest["exit"],"classified")
    base.require(proved["segments"] == 28
                 and accepted["trained_statement_identity"] == expected_pin
                 and all(e["policy"] == base.POLICY and e["whole_run_floor_bits"] == 97 and
                         e["verdict"] == "not-flagged" and e["chunk"] == 0 and e["chunks"] == 1
                         for e in (proved,accepted)), "trained proof and independently verified decision")
    ids = tuple(map(int,(work/"content.ids").read_text().strip().split(",")))
    return dict(fixture=qualified_fixture(work), prompt_sha256=prompt_hash(prompt(ids)), positions=128, content_tokens=len(ids),
                fresh_witness_wall_s=witness_ready-start, through_proof_s=end-start, through_verified_s=verified-start,
                native_prover_process_s=end-proof["start"], native_guest_process_s=verified-guest["start"],
                native_proving_s=proved["prove_seconds"], native_prover_command_s=proved["total_seconds"],
                native_guest_verify_s=accepted["verify_seconds"], trained_identity=expected_pin,
                proof_bytes=proved["receipt_bytes"], verdict=accepted["verdict"], floor_bits=accepted["whole_run_floor_bits"])


def damage(receipt, mode):
    stage = 1 if mode == "interior-transcript" else 27
    path = receipt/f"segment-{stage:03d}.bin"
    data = path.read_bytes()
    base.require(data[:8] == joint.MAGIC, "J frame before mutation")
    if mode == "interior-transcript":
        other = (receipt/"segment-002.bin").read_bytes()[-32:]
        base.require(other != data[-32:], "different interior transcript")
        changed, reason = data[:-32]+other, "transcript trailer mismatch"
    else:
        offset = len(data) - 32 - joint.joint_bytes()
        base.require(data[offset:offset+8] == joint.JOINT_MAGIC, "final J attachment")
        if mode == "missing-opening":
            changed, reason = data[:offset]+data[-32:], "truncated joint classifier frame"
        else:
            base.require(mode == "final-path", "known damage")
            changed = data[:-33] + bytes([data[-33]^1]) + data[-32:]
            reason = "Authentication"
    path.write_bytes(changed)
    return stage, reason


def controls(work, guest, pin):
    flag = settings()["flag"]
    receipt = work/"public/receipt"
    owner, _ = native(work,"owner",guest,"input-owner",flag,[*check_args(receipt,pin),
        "--decommitment",work/"owner/input.dec","--content-file",work/"content.ids"],"content-checked")
    base.require(owner["content_total"] == 52 and owner["range"] == [0,52] and owner["chunk"] == 0
                 and owner["verdict"] == "not-flagged","owner opening matches all original content")
    refusals = {}
    for mode in DAMAGES:
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            copy = Path(tmp)/"receipt"
            shutil.copytree(receipt,copy)
            stage, reason = damage(copy, mode)
            event, _ = native(work,mode,guest,"verify",flag,check_args(copy,pin),"refused")
            base.require(event["command"] == "classify-verify" and reason in event["error"], "specific refusal for "+mode)
            refusals[mode] = dict(stage=stage, reason=reason)
    return dict(owner={k:owner[k] for k in ("range","content_total","verdict","chunk")}, damaged=refusals)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("phase", choices=("raw","pin","trained","controls"))
    p.add_argument("work",type=Path)
    p.add_argument("--guest",type=Path)
    p.add_argument("--prover",type=Path)
    args = p.parse_args()
    os.umask(0o077)
    work = args.work.resolve(strict=True)
    base.require(work.is_dir() and not work.stat().st_mode & 0o077, "owner-only scratch")
    if args.phase == "raw":
        result = raw_clock(work)
    elif args.phase == "pin":
        result = {"trained_identity":pin_model(work,args.guest,settings()["flag"])}
    else:
        pin = base.read(work/"pin-result.json")["trained_identity"]
        if args.phase == "trained":
            result = trained_capture(work,args.prover,args.guest,pin)
        else:
            result = controls(work,args.guest,pin)
    filename = "trained-execution.json" if args.phase == "trained" else args.phase+"-result.json"
    raw.save(work/filename,result)
    print(json.dumps(result,allow_nan=False))
