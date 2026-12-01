"""Bind the resident D80 timing result to the trained fixture and independent CPU verification."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boundary_run import HERE, PILOT, POLICY, REPO, local_export, read, require, sha
from phase_benchmark import CONTEXT, NATIVE_MODELS
from profile_revision2 import git, qualified_fixture
from qualify_trained import run_guard

PHASE_TOOLS = REPO / "results/zk60_agy_b6b_speed_20261129/d80_3b_gpu_phase_split"
sys.path.insert(0, str(PHASE_TOOLS))
import analyze_3b_gpu_phases as phases
import stage_3b_gpu_phase_split as stage


def strict_events(lines):
    return [json.loads(line) for line in lines if line.lstrip().startswith("{")]


def frame_records(receipt):
    records = []
    for i in range(28):
        name = f"segment-{i:03d}.bin"
        path = receipt / name
        require(path.is_file() and not path.is_symlink() and path.stat().st_size > 0, "trained segment " + str(i))
        records.append(dict(file=name, bytes=path.stat().st_size, sha256=sha(path)))
    return records


def capture_unverified(run, trace_sha256):
    receipt = run / "public/receipt"
    statement = receipt.with_name("receipt.unverified-statement") / "statement.json"
    require(not (receipt / "statement").exists() and statement.is_file(), "fresh receipt awaiting first CPU verification")
    st = read(statement)
    return dict(trace_sha256=trace_sha256, unverified_statement_sha256=sha(statement),
                input_token_endpoint_root=st["input_token_endpoint_root"], frames=frame_records(receipt))


def check_request(run, service_log, accepted):
    receipt = run / "public/receipt"
    start, response, end = strict_events(service_log.read_text().splitlines())
    require([v["event"] for v in (start, response, end)] == ["serve-start", "served", "serve-end"] and
            all(v["command"] == "classify-serve" for v in (start, response, end)), "one ordered service request")
    identity = read(PILOT / "native/c0.sexual.native.json")["verified"]["trained_statement_identity"]
    require(start["trained_statement_identity"] == identity and start["hl_gpu"] == "1" and
            "Metal" in start["gpu"] and start["policies"] == [POLICY], "expected trained Metal service")
    require(response["id"] == "d80-3b-phase-1req" and response["lane"] == 0 and response["status"] == "proved",
            "response for the requested proof")
    inner = strict_events(response["events"])
    require([v["event"] for v in inner] == ["loaded", *(["segment"] * 28), "proved"], "ordered nested events")
    loaded, proved = inner[0], inner[-1]
    require(loaded["trained_statement_identity"] == identity and loaded["content_length_n"] == 52 and
            loaded["run_profile"] == phases.W16R2_RUN_PROFILE and loaded["blocks"] == 26, "trained input")
    require(Path(proved["run"]).resolve() == receipt and Path(proved["owner_dir"]).resolve() == run / "owner",
            "receipt and owner paths of this resident request")
    st_path = receipt / "statement/statement.json"
    st = read(st_path)
    require(st["T"] == 128 and st["blocks"] == 26 and st["content_length_n"] == 52 and
            st["context_label"] == CONTEXT and st["run_profile"] == loaded["run_profile"] and
            st["chunk"]["range"] == [0, 52], "published trained statement and input range")
    require(st["trained_statement_identity"] == accepted["trained_statement_identity"] == identity and
            st["input_token_endpoint_root"] == accepted["input_token_endpoint_root"], "CPU guest opened the same statement")
    require(all(x["policy"] == POLICY and x["chunk"] == 0 and x["chunks"] == 1 for x in (loaded, proved, accepted)) and
            st["policy"] == POLICY and all(x["verdict"] == "not-flagged" and x["whole_run_floor_bits"] == 97
                                          for x in (proved, accepted, st)), "matched decision, policy and floor")
    require(accepted["published_by"] == "this verifier", "fresh statement publication by the independent CPU guest")
    frames = frame_records(receipt)
    for i, (segment, frame) in enumerate(zip(inner[1:-1], frames, strict=True)):
        require(segment["index"] == i and segment["bytes"] == frame["bytes"], "served frame " + str(i))
    require(set(receipt.iterdir()) == {receipt / x["file"] for x in frames} | {st_path.parent} and
            set(st_path.parent.iterdir()) == {st_path}, "exact public receipt inventory")
    total = sum(x["bytes"] for x in frames)
    require(total == proved["receipt_bytes"] == 669_561_472, "complete installed proof size")
    return dict(profile=st["run_profile"], trained_statement_identity=identity, policy=POLICY, verdict=st["verdict"],
                positions=128, content_tokens=52, floor_bits=97, statement_sha256=sha(st_path), proof_bytes=total,
                frames=frames, cpu_guest_verify_seconds=accepted["verify_seconds"])


def checked_guard(path, role, command):
    record = read(path)
    require(record["class"] == role and record["cmd"] == list(map(str, command))[:8] and
            record["exit"] == record["child_rc"] == 0 and "heavy" in record["lock_ids"], "terminal guard and command")
    require(not any(record[k] for k in ("guard_killed", "guard_error", "refused", "hard_killed",
                                        "stragglers_killed", "gpu_telemetry_lost", "gpu_drain_failed")), "guard health")
    return dict(run_id=record["run_id"], sha256=sha(path), ts_end=record["ts_end"])


def check_producer(producer, prover, source_sha, guard_id, trace, service_log):
    expected = dict(binary_sha256=sha(prover), source_sha256=source_sha, guard_run_id=guard_id,
                    trace_file=trace.name, trace_sha256=sha(trace), serve_log_sha256=sha(service_log),
                    receipt_dir="run/public/receipt")
    require(all(producer.get(k) == value for k, value in expected.items()),
            "guarded producer, executable, instrumented source, trace and service log")


def finish(work, commit, fixture, guest):
    git("merge-base", "--is-ancestor", stage.ANCHOR_COMMIT, commit)
    git("merge-base", "--is-ancestor", commit, "refs/heads/perf/zk-batch-optimizations")
    run = work / "run"
    src = read(work / "PHASE_SPLIT_INPUTS.json")
    require(src["base_commit"] == commit and src["base_native_sha256"] == stage.EXPECTED_NATIVE_SHA256 and
            src["patch_sha256"] == sha(stage.PATCH) and src["analyzer_sha256"] == sha(stage.ANALYZER),
            "staged commit and instrumented source")
    pins = qualified_fixture(fixture)
    require(sha(run / "content.ids") == pins["input_token_sequence_sha256"], "served the qualified token file")
    prover_export = local_export("prove").resolve(strict=True)
    require(prover_export != local_export("verify").resolve(strict=True), "independent guest export")
    plan = stage.plan(work, prover_export, fixture, NATIVE_MODELS.resolve(strict=True))
    commands = plan["commands"]
    guards = {}
    for key, role, name in (("build", "build", "build"), ("serve_1req", "gpu", "serve")):
        cmd = commands[key]
        guards[name] = checked_guard(work / f"guards/{name}.json", role, cmd[cmd.index("--") + 1:])
    trace, = (work / "trace").glob("w16r2_3b.*.tsv")
    producer = read(work / "guards/serve.log")
    prover = work / "target-metal/release/examples/zk60_classify"
    check_producer(producer, prover, src["patched_native_sha256"], guards["serve"]["run_id"], trace, run / "serve.log")
    timing = phases.analyze(trace, serve_log_path=run / "serve.log", guard_json_path=work / "guards/serve.json",
                            require_complete_telemetry=True)
    require(sha(guest) == read(HERE / "D84_BATCH3_NATIVE_SUITES.json")["builds"]["cpu"] and
            b"Metal.framework" not in subprocess.check_output(["otool", "-L", str(guest)]) and
            b"Metal.framework" in subprocess.check_output(["otool", "-L", str(prover)]), "separately built CPU-only guest")
    command = [sys.executable, "-IB", HERE / "phase_benchmark.py", "verify", "r2", run, guest, fixture]
    guest_guard = work / "d80-clean-guest.guard.json"
    capture = work / "pre-guest-frames.json"
    if not guest_guard.exists():
        before = capture_unverified(run, producer["trace_sha256"])
        if capture.exists():
            require(read(capture) == before, "same previously captured proof before guest verification")
        else:
            tmp = capture.with_suffix(".tmp")
            tmp.write_text(json.dumps(before, indent=2) + "\n")
            tmp.replace(capture)
        require(not (run / "verify.native.log").exists(), "inspect previous guest attempt before a retry")
        run_guard(work, "d80-clean-guest", command, kind="cpu", need=12, cap=20, timeout=600)
    guards["verify"] = checked_guard(guest_guard, "cpu", command)
    accepted, = (x for x in strict_events((run / "verify.native.log").read_text().splitlines()) if x["event"] == "classified")
    public = read(work / "d80-clean-guest.log")
    require(public["binary_sha256"] == sha(guest) and public["trained_statement_identity"] == accepted["trained_statement_identity"]
            and public["verify_seconds"] == accepted["verify_seconds"], "guarded guest and raw native acceptance")
    result = dict(commit=commit, stage_inputs_sha256=sha(work / "PHASE_SPLIT_INPUTS.json"),
                  production_native_sha256=src["base_native_sha256"], traced_native_sha256=src["patched_native_sha256"],
                  prover_binary_sha256=sha(prover), clean_guest_sha256=sha(guest), fixture=pins, guards=guards,
                  native_guest_log_sha256=sha(run / "verify.native.log"), service_log_sha256=sha(run / "serve.log"),
                  trace_sha256=sha(trace), receipt=check_request(run, run / "serve.log", accepted))
    before = read(capture)
    require(before["frames"] == result["receipt"]["frames"] and before["trace_sha256"] == producer["trace_sha256"] and
            before["input_token_endpoint_root"] == accepted["input_token_endpoint_root"],
            "the guest verified the frame bytes and endpoint produced by this timed request")
    result["pre_guest_capture_sha256"] = sha(capture)
    result["unverified_statement_sha256"] = before["unverified_statement_sha256"]
    phase_data = json.dumps(timing, sort_keys=True, indent=2) + "\n"
    result["phase_result_sha256"] = hashlib.sha256(phase_data.encode()).hexdigest()
    for name, data in (("D80_3B_GPU_PHASE_SPLIT.json", phase_data),
                       ("D80_3B_GPU_PHASE_SPLIT.md", phases.render_table(timing)),
                       ("D80_3B_RESIDENT_GUEST.json", json.dumps(result, indent=2) + "\n")):
        (work / name).write_text(data)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("merged_commit")
    parser.add_argument("fixture", type=Path)
    parser.add_argument("guest", type=Path)
    args = parser.parse_args()
    summary = finish(args.work.resolve(strict=True), args.merged_commit, args.fixture.resolve(strict=True),
                     args.guest.resolve(strict=True))
    print(summary["phase_result_sha256"])
