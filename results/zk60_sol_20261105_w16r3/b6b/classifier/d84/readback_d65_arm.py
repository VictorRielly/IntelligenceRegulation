"""Recompute a completed stream arm from native response IDs and raw activity samples."""

import argparse
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import statistics
import subprocess

import readback_d86_bf16 as d86

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"ops/zkp-mvp").is_dir())


def read_responses(path, role, measurement, config):
    rows = [json.loads(x) for x in path.read_bytes().splitlines() if x.startswith(b"{")]
    reply = "proved" if role == "prover" else "checked"
    prefix = "request-" if role == "prover" else "check-"
    lanes, threads = (6,8) if role == "prover" else (3,4)
    d86.need(len(rows)==56 and rows[0]["event"]=="serve-start" and rows[-1]["event"]=="serve-end",f"complete {role} event log")
    start, end = rows[0],rows[-1]
    d86.need(end["requests"]==end["accepted"]==54 and end["other"]==0, f"terminal {role} native request census")
    d86.need(start["run_profile"]==config["profile"]==measurement["profile"] and start["blocks"]==26 and
             start["trained_statement_identity"]==config["identity"] and (start["lanes"],start["lane_threads"])==(lanes,threads) and
             str(start["hl_gpu"])==("1" if role=="prover" else "0"),f"expected trained profile, hardware and lane set for {role}")
    if role=="guest":
        d86.need(start["min_bits"]==97 and "gpu: off" in start["gpu"],"independent CPU guest enforced the floor")
    else:
        d86.need("gpu: ON (Metal" in start["gpu"],"actual Metal prover")
    events={e["id"]:e for e in rows[1:-1]}
    d86.need(set(events)=={f"{prefix}{i}" for i in range(54)},f"all {role} event IDs present exactly once")
    for row in measurement["requests"]:
        e=events[f"{prefix}{row['index']}"]
        d86.need(e["event"]=="served" and e["status"]==reply and e["seconds"]==row[role+"_service_s"] and
                 e["queued_seconds"]==row[role+"_queue_s"] and 0<=e["lane"]<lanes,f"native {role} service clocks and result")
        if role=="prover":
            d86.need(e["lane"]==row["prover_lane"],"same actual prover lane")
    d86.need(config[role]["sha256"]==measurement[role+"_sha256"],f"known pinned {role} executable")
    return d86.digest(path)


def activity(trace, window, begin, end):
    rows=trace["rows"]
    origin=trace["clock_origin_s"]
    low, high = origin+begin, origin+end
    d86.need(rows[0][0]<=low<high<=rows[-1][0],"activity trace brackets the recomputed phase")
    weighted_cpu=weighted_gpu=seconds=0.0
    peak=intervals=0
    for x,y in zip(rows,rows[1:]):
        used=min(high,y[0])-max(low,x[0]);
        if used<=0:
            continue
        ticks=[(b-a)%(1<<32) for a,b in zip(x[1],y[1],strict=True)]
        d86.need(sum(ticks)>0 and len(ticks)==4 and 0<y[0]-x[0]<5 and all(0<=u<=100 for u in (x[2],y[2])),
                 "valid unbroken raw activity segment")
        seconds+=used
        weighted_cpu+=used*(1-ticks[2]/sum(ticks))
        weighted_gpu+=used*(x[2]+y[2])/200
        peak=max(peak,x[3],y[3]); intervals+=1
    for field,value in (("seconds",seconds),("host_cpu_busy_fraction",weighted_cpu/seconds),
                        ("device_gpu_busy_fraction",weighted_gpu/seconds),("peak_sampled_gpu_mib",peak/2**20)):
        d86.close(window[field],value,f"recomputed activity {field}")
    d86.need(intervals==window["sample_intervals"],"all sampled intervals included")


def distribution(values):
    items=sorted(values)
    d86.need(items and all(d86.positive(t) for t in items),"finite measured latency")
    return dict(min_s=items[0],p50_s=statistics.median(items),p95_s=items[math.ceil(.95*len(items))-1],max_s=items[-1])


def verify(root, arm):
    source=d86.read(root/"source.json")
    d86.need(source["commit"]==d86.COMMIT and source["original_inventory"]==d86.SOURCE_INVENTORY and
             source["patched_inventory"]==d86.STREAM_INVENTORY and source["overlay_sha256"]==d86.STREAM_OVERLAY,"exact D65 source attestations")
    git=subprocess.check_output(["git","rev-parse",d86.COMMIT+":ops/zkp-mvp/gpu-metal",d86.QUALIFIED_MERGE+":ops/zkp-mvp/gpu-metal"],
                                cwd=ROOT,text=True).split()
    d86.need(git==[d86.NATIVE_GIT_TREE]*2,"gated commit and merge have the same native tree")
    config=d86.read(root/"config.json")[arm]
    work=root/arm
    m=d86.read(work/"measurement.json")
    guard_path=root/f"stream-{arm}.guard.json"
    g=d86.read(guard_path)
    d86.need(g["label"]==f"astra-b6b-stream-{arm}" and g["class"]=="gpu" and
             any(a.endswith("/d65_stream.py") for a in g["cmd"]) and g["cmd"][-2]==arm and
             not g.get("gpu_drain_failed") and not g["guard_error"],"the actual terminal D65 guard, not a retained failed attempt")
    rates,_,_,_=d86.proof_arm(root,arm,m|{"guard":g})
    logs={role:read_responses(work/file,role,m,config) for role,file in (("prover","serve.log"),("guest","check-serve.log"))}
    trace=d86.read(work/"activity.json")
    rows=m["requests"]
    proved_end=max(r["proved_s"] for r in rows)
    checked_end=max(r["checked_s"] for r in rows)
    windows={"amortized":(0,proved_end),"steady":(rows[6]["arrival_s"],proved_end),"through_all_checks":(0,checked_end)}
    for key,(begin,end) in windows.items():
        activity(trace,m["windows"][key],begin,end)
    latency={k:distribution([r[end]-r[begin] for r in rows[6:]]) for k,begin,end in (
        ("arrival_to_proved","arrival_s","proved_s"),("arrival_to_checked","arrival_s","checked_s"),
        ("witness_ready_to_proved","witness_ready_s","proved_s"))}
    return dict(observed_at_utc=datetime.now(timezone.utc).isoformat(timespec="seconds"),source_commit=d86.COMMIT,
                qualified_merge=d86.QUALIFIED_MERGE,native_git_tree=d86.NATIVE_GIT_TREE,terminal_guard=g["run_id"],arm=arm,
                verified_receipts=54,proof_windows={k:{**m["windows"][k],"recomputed_positions_per_second":rates[k]} for k in windows},
                latency_on_48_timed_requests=latency,peak_guard_rss_gib=g["peak_rss_gib"],peak_guard_vram_mib=g["peak_vram_mib"],
                separate_cpu_verification_seconds=m["windows"]["verification"]["seconds"],
                native_log_sha256=logs,measurement_sha256=d86.digest(work/"measurement.json"),
                activity_trace_sha256=d86.digest(work/"activity.json"),terminal_guard_sha256=d86.digest(guard_path),
                scope="One terminal D65 arm, independently checked from response and sampling logs. Not the raw-inference overhead factor.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    p.add_argument("arm",choices=tuple(d86.PROFILES))
    a=p.parse_args()
    print(json.dumps(verify(a.root.resolve(strict=True),a.arm),indent=2,allow_nan=False))
