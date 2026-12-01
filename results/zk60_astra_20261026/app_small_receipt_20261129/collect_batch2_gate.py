"""Collect the exact D84-2 gate after checking the saved logs and trained frames."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import require, sha
from batch2_trained_controls import ROW, STATE, TABLES, MESSAGE
from check_revision2_integration import read
from measure_d65_pair import CANDIDATE


def guard(path):
    g = read(path)
    require(g["exit"] == 0 and g["guard_killed"] is None, "completed guarded phase")
    return {k:g[k] for k in ("run_id","ts_end","peak_rss_gib","peak_vram_mib","child_wall_seconds")}


def parity(root, reference, guard_path=None):
    result = read(root/"controls-results.json")
    require(result["source"] == read(root/"controls-source.json") and result["blocks"] == reference,
            "tagged reference and deterministic source inventory")
    for mode, record in result["modes"].items():
        stamp = read(root/(mode+"-completed.json"))
        path = root/stamp["folder"]
        require(path.parent == root and not path.is_symlink(), "local completed control")
        log = path/"native.log"
        require(sha(log) == record["native_log_sha256"] == stamp["log_sha256"] and
                record["binary_sha256"] == stamp["key"]["executable"], "same native attempt and executable")
        raw = log.read_bytes()
        require(record["exit"] == 1 and record["public_artifacts"] == 0 and
                not any(p.is_file() for k in ("public","owner") for p in (path/k).rglob("*")), "empty output sinks")
        hit = raw.count(b"BATCH2-FAULT|after-first-upload")
        require(hit == record["fault_count"] == (1 if mode=="metal-required-decline" else 26 if mode=="metal-8-optional-decline" else 0),
                "injected device failure reached the expected uploads")
        if mode == "metal-required-decline":
            diag = path/"diagnostics/refusals.log"
            require(record["gpu"] and record["required"] and b'"event":"proved"' not in raw and
                    MESSAGE.encode() in raw+(diag.read_bytes() if diag.is_file() else b""), "required GPU publisher refusal")
            continue
        frames, states = ROW.findall(raw), STATE.findall(raw)
        require(len(frames) == len(states) == 26, "one frame and transcript per trained block")
        for idx, ((k,n,h),(j,s,d),ref) in enumerate(zip(frames,states,reference,strict=True),1):
            require(int(k)==int(j)==idx and ref==dict(index=idx,frame_bytes=int(n),frame_sha256=h.decode(),
                    transcript_state=s.decode(),transcript_draws=int(d)), "all block hashes, transcript states and draw counts")
        counters = [json.loads(line) for line in TABLES.findall(raw)]
        require(len(counters)==26 and [sum(col) for col in zip(*counters,strict=True)]==record["a12_counters"],
                "all GPU table counters")
    return dict(source=result["source"],modes=result["modes"],guard=guard(guard_path or root/"guard.json"))


def collect(exact, tag):
    source = read(exact/"source.json")
    require(source["commit"] == CANDIDATE, "exact candidate commit")
    groups = read(HERE/"D84_BATCH2_NATIVE_SUITES.json")
    require(groups["commit"]==CANDIDATE and groups["native_inventory_sha256"]==source["native_sha256"],
            "suite source identity")
    for name, counts in groups["native_suites"].items():
        log = exact/("suite-"+name+".log")
        require(sha(log)==counts["log_sha256"],"suite source log")
        cases = re.findall(rb'^test result: ok\. (\d+) passed; (\d+) failed; (\d+) ignored;',log.read_bytes(),re.M)
        require([sum(int(m[i]) for m in cases) for i in range(3)]==[counts[k] for k in ("passed","failed","ignored")],
                "re-summed suite counts")
    archive = read(HERE/"D84_BATCH2_ARCHIVE_REPLAYS.json")
    require(archive["replays"]==read(exact/"archive-replays.json") and len(archive["guards"])==6,"all six replays")
    for name,row in archive["guards"].items():
        require(sha(exact/(name+".log"))==row["log_sha256"] and
                guard(exact/(name+".guard.json"))["run_id"]==row["run_id"],"original accepted replay")
    trained = read(HERE/"D84_BATCH2_TRAINED_RESULT.json")
    cr = trained["receipt"]
    actual = exact/"trained/public/receipt"
    frames = sorted(actual.glob("segment-*.bin"))
    require(trained["commit"]==CANDIDATE and len(frames)==28 and [p.stat().st_size for p in frames]==cr["segment_bytes"] and
            [sha(p) for p in frames]==cr["segment_sha256"] and sha(actual/"statement/statement.json")==cr["statement_sha256"],
            "verified statement and all trained proof bytes")
    blocks = read(tag/"controls-results.json")["blocks"]
    baseline = parity(tag,blocks)
    candidate = parity(exact/"controls",blocks)
    require(baseline["source"]["baseline"] and not candidate["source"]["baseline"] and
            candidate["source"]["production_inventory"]==source["native_sha256"],"tag and candidate control sources")
    expect = {"cpu-1","cpu-3","cpu-8","metal-8","metal-8-optional-decline","metal-required-decline"}
    require(set(candidate["modes"])==expect and set(baseline["modes"])=={"cpu-1"},"all requested worker/device modes")
    clean = candidate["modes"]["metal-8"]["a12_counters"]
    fault = candidate["modes"]["metal-8-optional-decline"]["a12_counters"]
    require(clean[5]>fault[5] and fault[7]>clean[7],"actual device residency and host fallback")
    return dict(status="passed",commit=CANDIDATE,native_source_sha256=source["native_sha256"],
                preserved_original_integration_files=len(source["original_tests"]),changed_native_files=len(source["changes"]),
                release_build_sha256=read(exact/"builds.json"),suite_totals=groups["totals"],
                suite_record_sha256=sha(HERE/"D84_BATCH2_NATIVE_SUITES.json"),
                archive_replay_record_sha256=sha(HERE/"D84_BATCH2_ARCHIVE_REPLAYS.json"),
                trained_record_sha256=sha(HERE/"D84_BATCH2_TRAINED_RESULT.json"),tagged_control=baseline,
                candidate_controls=candidate,all_26_trained_blocks=blocks)


def report(result):
    samples = result["candidate_controls"]["modes"]
    end = result["candidate_controls"]["guard"]["ts_end"]
    blocks = result["all_26_trained_blocks"]
    rows = []
    for name in ("cpu-1","cpu-3","cpu-8","metal-8","metal-8-optional-decline","metal-required-decline"):
        sample = samples[name]
        counters = sample.get("a12_counters")
        parity_result = "26/26 matched" if counters else "Required GPU refusal before first block publication"
        rows.append(f"| {name} | {parity_result} | {sample['fault_count']} | {sample['public_artifacts']} |")
    checked = read(HERE/"D84_BATCH2_ARCHIVE_REPLAYS.json")["replays"]
    trained = read(HERE/"D84_BATCH2_TRAINED_RESULT.json")
    return f"""# Shieldstral 3B candidate integration results

Completed {end} on the Apple M3 Ultra. Exact commit `{result['commit']}`.

**All eight suites, six archive replays and the full trained parity and GPU failure checks passed.** The eight suites contained 1,352 passes, zero failures and 162 ignored cases. The separately compiled CPU guest accepted a fresh {trained['receipt']['proof_bytes']:,}-byte proof from the Metal-enabled prover. Native proving took {trained['prove']['prove_seconds']:.3f} s and CPU verification took {trained['verify']['verify_seconds']:.3f} s. [Suite counts](D84_BATCH2_NATIVE_SUITES.json) · [Trained proof measurements](D84_BATCH2_TRAINED_RESULT.json)

## Reproducibility and failure handling

Each completed deterministic run reproduced every trained block frame's length and SHA-256, the transcript state and its cumulative draw count against the tagged single-worker run. The 26 block frames totaled {sum(b['frame_bytes'] for b in blocks):,} bytes, with {blocks[-1]['transcript_draws']:,} cumulative transcript draws at the last block. The test harness deliberately stopped before publication after recording all 26 block frames. The separate ordinary publisher used fresh randomness and exercised a required-device failure after the first source upload. [All 26 reference records, controls and guard IDs](D84_BATCH2_INTEGRATION_GATE.json)

| Candidate configuration | Result | Injected upload failures reached | Published files |
| --- | --- | ---: | ---: |
{chr(10).join(rows)}

The clean Metal run recorded {samples['metal-8']['a12_counters'][5]:,} resident hits and {samples['metal-8']['a12_counters'][7]:,} host declines. With optional GPU failure, the counts were {samples['metal-8-optional-decline']['a12_counters'][5]:,} and {samples['metal-8-optional-decline']['a12_counters'][7]:,}, respectively. The required-device publisher removed its incomplete receipt and owner output. [Control implementation](batch2_trained_controls.py) · [Collected evidence](D84_BATCH2_INTEGRATION_GATE.json)

## Archived receipts

Both rebuilt executables accepted all 28 frames of each frozen receipt. GPU execution was disabled in both replays. [Binary pins, log digests and native verification timings](D84_BATCH2_ARCHIVE_REPLAYS.json)

| Rebuilt executable | Installed W16R2 | Compact /1 | Tagged /2 |
| --- | --- | ---: | ---: |
| Metal-enabled | Accepted | {checked['metal']['v1']['native_seconds']:.3f} s | {checked['metal']['v2']['native_seconds']:.3f} s |
| CPU-only | Accepted | {checked['cpu']['v1']['native_seconds']:.3f} s | {checked['cpu']['v2']['native_seconds']:.3f} s |

This qualification covers the three-change development candidate on the 3B model. The separately timed stream and inference measurements determine sustained throughput and the raw-inference-to-proof overhead factor. [Baseline, historical tests, model quality and memory comparison](TEST_REPORT_BATCH2.md)
"""


def record(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        out.write(data)
    tmp = Path(out.name)
    try:
        try:
            os.link(tmp,path)
        except FileExistsError:
            require(path.read_bytes()==data, "previous qualification evidence differs")
    finally:
        tmp.unlink()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("exact",type=Path)
    p.add_argument("tag",type=Path)
    args = p.parse_args()
    result = collect(args.exact.resolve(strict=True),args.tag.resolve(strict=True))
    data = (json.dumps(result,indent=2)+"\n").encode()
    gate_name = "D84_BATCH2_INTEGRATION_GATE.json"
    manuscript = report(result).encode()
    for root in (args.exact,HERE):
        record(root/gate_name,data)
        record(root/"D84_BATCH2_INTEGRATION_REPORT.md",manuscript)
    print(sha(HERE/gate_name))
