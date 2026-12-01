#!/usr/bin/env python3
"""T-F1 run script: one trained 8B request, six fork workers, solo; fork stamps and device busy.

Measurement only. The Metal prover is the v2 overlay plus tf1_timing.patch (per-fork stamps; the
existing HL_A27_GPU_TRACE command-buffer trace gives GPUStartTime / GPUEndTime). The CPU guest is built
from the v2 overlay WITHOUT tf1_timing.patch and must accept the receipt (next token 311).

  run_tf1.py run --work DIR --prover-bin P --guest-bin G --prover-export E --guest-export E2 [--out OUT]
  run_tf1.py analyze --work DIR --out OUT

Heavy steps go through the resource guard (class gpu for the prover, cpu for the guest). Paths come from
arguments; the repository root is found from this file's location (results/<folder>/run_tf1.py).
"""
import argparse
import glob
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
ASTRA_DIR = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
BATCH2_DIR = REPO / "results/zk60_coord_batch2_20261112"
QUAL_DIR = REPO / "results/zk60_agy_b6b_speed_20261129/d86_8b"
for d in (ASTRA_DIR, BATCH2_DIR, QUAL_DIR):
    sys.path.insert(0, str(d))

EXPECTED_TOKEN = 311
BIN_S = 0.050
TAIL_S = 0.38
STOP_RSS_GIB = 200.0


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for c in iter(lambda: f.read(4 << 20), b""):
            h.update(c)
    return h.hexdigest()


def run_guarded(label, cls, need_gib, cap_gib, result_json, argv):
    cmd = [sys.executable, str(REPO / "scripts/zk60_resource_guard.py"), "run", "--label", label, "--class", cls,
           "--need-gib", str(need_gib), "--cap-gib", str(cap_gib), "--max-secs", "3600",
           "--result-json", str(result_json), "--", *argv]
    subprocess.run(cmd, check=True)
    g = json.loads(Path(result_json).read_bytes())
    if g["exit"] != 0 or g["child_rc"] != 0 or g["guard_killed"] is not None:
        raise RuntimeError(f"guarded job {label} failed: {g}")
    return g


def native_source_sha(tree):
    """qualify_stage2_8b's rule: sha256 over 'rel:digest' lines of every .rs file under the tree."""
    h = hashlib.sha256()
    for rel in sorted(p.relative_to(tree).as_posix() for p in tree.rglob("*.rs")):
        h.update(f"{rel}:{sha256_file(tree / rel)}\n".encode())
    return h.hexdigest()


# ------------------------------------------------------------------ prepare
def prepare(a):
    import d86_8b_matched as matched
    import d86_8b_workload as w
    work = Path(a.work)
    prover_bin, guest_bin = Path(a.prover_bin).resolve(), Path(a.guest_bin).resolve()
    pe, ge = Path(a.prover_export).resolve(), Path(a.guest_export).resolve()
    assert ge != pe
    prof_out = subprocess.run(
        [str(guest_bin), "profile", "--export", str(ge), "--emb", str(ge / "token_io"), "--head", str(ge / "token_io"),
         "--token-protocol", "w16r2-d55-dev"], capture_output=True, text=True, check=True).stdout
    prof_p = subprocess.run(
        [str(prover_bin), "profile", "--export", str(pe), "--emb", str(pe / "token_io"), "--head", str(pe / "token_io"),
         "--token-protocol", "w16r2-d55-dev"], capture_output=True, text=True, check=True).stdout
    prof = json.loads(prof_out.strip())
    assert prof == json.loads(prof_p.strip()), "prover and guest profile outputs differ"
    adm = w.admission(full=False)
    adapter = {
        "block_profile": w.BLOCK, "run_profile": prof["run_profile"], "protocol": "D55",
        "receipt_label": "benchmark-only, verifier not reviewed", "schedule": w.SCHEDULE, "endpoint": w.ENDPOINT,
        "source_export_sha256": w.PROFILE_SHA, "endpoint_sha256": adm["endpoint_sha256"],
        "trained_statement_identity": prof["trained_statement_identity"],
        "token_profile_digest": prof["token_profile_digest"],
        "native_source_sha256": native_source_sha(Path(a.v2_tree)),
        "max_receipt_bytes": 900_000_000,
        "segment_names": [f"segment-{i:03d}.bin" for i in range(36)],
        "prover": {"path": str(prover_bin), "sha256": sha256_file(prover_bin), "export": str(pe)},
        "guest": {"path": str(guest_bin), "sha256": sha256_file(guest_bin), "export": str(ge)},
    }
    (work / "adapter.json").write_text(json.dumps(adapter, indent=2) + "\n")
    sha = sha256_file(work / "adapter.json")
    matched.pins_for(work, sha)
    assert sha256_file(pe / "profile.json") == w.PROFILE_SHA and not any(pe.glob("seq_*"))
    return sha


# ------------------------------------------------------------------ prover worker
def prover_worker(a):
    import d86_8b_matched as matched
    import d86_8b_workload as w
    import qualify_stage2_8b as q
    from d65_stream import completed
    from d86_inference import shared_clock
    import run_batch2 as bench
    work = Path(a.work)
    pins = matched.pins_for(work, a.adapter_sha256)
    plan = w.workload()
    exe, export = Path(pins["prover"]["path"]), Path(pins["prover"]["export"])
    cmd = [str(exe), "serve", "--export", str(export), "--emb", str(export / "token_io"), "--head", str(export / "token_io"),
           "--token-protocol", "w16r2-d55-dev", "--expect-statement", pins["trained_statement_identity"],
           "--expect-token-profile", pins["token_profile_digest"],
           "--lanes", "2", "--fork-workers", "6", "--seal-pool", "8", "--witness-budget-gib", "32"]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_", "A26_FIXED_"))}
    env.update(HL_GPU="1", HL_GPU_REQUIRED="1", HL_A35_BOUNDS_AHEAD="1", HL_METAL_FUSED_RS="1",
               HL_METAL_SPARSE_FOLD="1", HL_PB_ORACLE="0",
               HL_A27_GPU_TRACE=str(work / "gpu-trace"), HL_TF1_TRACE=str(work / "tf1-forks.json"))
    qdir = work / "q000"
    (qdir / "public").mkdir(parents=True, mode=0o700)
    prompt = qdir / "prompt.ids"
    prompt.write_text(",".join(map(str, plan["prompts"][0])) + "\n")
    prompt.chmod(0o600)
    receipt, owner = qdir / "public/receipt", qdir / "owner"
    log = work / "prover-serve.log"
    with q.FastActivity(interval_s=0.25) as trace:
        srv = bench.NativeServer(cmd, log, env)
        try:
            if not (srv.ready.wait(900) and srv.start):
                raise RuntimeError("prover serve failed to start")
            matched.start_event(srv.start, "prover", pins)
            t_req0 = shared_clock()
            fut = matched.send(srv, {"id": "tf1-prover-0", "request_index": 0, "prompt_file": str(prompt),
                                     "owner_dir": str(owner), "out": str(receipt)})
            t_done, ev = completed(fut, srv, "proved", "tf1-prover-0", timeout=3600)
        finally:
            srv.close()
    rows = matched.event_rows(log)
    if srv.p.returncode != 0 or len(rows) != 3 or rows[-1]["event"] != "serve-end" or rows[-1]["accepted"] != 1:
        raise RuntimeError(f"unexpected prover ledger: rc={srv.p.returncode}, rows={rows}")
    if ev["prompt_sha256"] != plan["prompt_sha256"][0] or ev["frame_count"] != 36:
        raise RuntimeError("prover event mismatch")
    out = {
        "serve_start_schedule": srv.start["schedule"],
        "served_event": {k: v for k, v in ev.items() if k != "id"},
        "segment_bytes_total": sum((receipt / n).stat().st_size for n in pins["segment_names"]),
        "frame_set_sha256": matched.frame_set(receipt, pins["segment_names"]),
        "request_window_shared_clock": [t_req0, t_done],
        "ioreg_samples": [[r[0], r[2]] for r in trace.rows],  # (shared clock s, whole-device utilisation %)
    }
    (work / "prover-summary.json").write_text(json.dumps(out, indent=2) + "\n")


# ------------------------------------------------------------------ guest worker
def guest_worker(a):
    import d86_8b_matched as matched
    import d86_8b_workload as w
    from d65_stream import completed
    import run_batch2 as bench
    work = Path(a.work)
    pins = matched.pins_for(work, a.adapter_sha256)
    plan = w.workload()
    exe, export = Path(pins["guest"]["path"]), Path(pins["guest"]["export"])
    cmd = [str(exe), "check-serve", "--export", str(export), "--emb", str(export / "token_io"), "--head", str(export / "token_io"),
           "--token-protocol", "w16r2-d55-dev", "--expect-statement", pins["trained_statement_identity"],
           "--expect-token-profile", pins["token_profile_digest"], "--min-bits", "95"]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("HL_", "DYLD_", "A26_FIXED_"))}
    env.update(HL_GPU="0", HL_GPU_REQUIRED="0")
    qdir = work / "q000"
    receipt, owner, prompt = qdir / "public/receipt", qdir / "owner", qdir / "prompt.ids"
    log = work / "guest-check.log"
    srv = bench.NativeServer(cmd, log, env)
    try:
        if not (srv.ready.wait(900) and srv.start):
            raise RuntimeError("guest check-serve failed to start")
        matched.start_event(srv.start, "guest", pins)
        fut = matched.send(srv, {"id": "tf1-guest-0", "request_index": 0, "prompt_file": str(prompt),
                                 "owner_dir": str(owner), "artifact": str(receipt)})
        _t, ev = completed(fut, srv, "checked", "tf1-guest-0", timeout=1800)
    finally:
        srv.close()
    rows = matched.event_rows(log)
    ok = (srv.p.returncode == 0 and len(rows) == 3 and rows[-1]["accepted"] == 1 and rows[-1]["other"] == 0
          and ev["prompt_sha256"] == plan["prompt_sha256"][0] and ev["frames_verified"] == 36
          and ev["whole_run_floor_bits"] >= 95 and ev["input_owner_checked"] and ev["output_owner_checked"])
    prior = json.loads((work / "prover-summary.json").read_bytes())
    same_frames = matched.frame_set(receipt, pins["segment_names"]) == prior["frame_set_sha256"]
    out = {"accepted": bool(ok), "frame_set_unchanged": same_frames,
           "served_event": {k: v for k, v in ev.items() if k != "id"}}
    (work / "guest-summary.json").write_text(json.dumps(out, indent=2) + "\n")


# ------------------------------------------------------------------ analysis
def union_busy(intervals, a, b):
    """measure of the union of [s,e] clipped to [a,b]"""
    iv = sorted((max(s, a), min(e, b)) for s, e in intervals if e > a and s < b and e > s)
    tot, cur_s, cur_e = 0.0, None, None
    for s, e in iv:
        if cur_e is None or s > cur_e:
            if cur_e is not None:
                tot += cur_e - cur_s
            cur_s, cur_e = s, e
        else:
            cur_e = max(cur_e, e)
    if cur_e is not None:
        tot += cur_e - cur_s
    return tot


def summed(intervals, a, b):
    return sum(max(0.0, min(e, b) - max(s, a)) for s, e in intervals)


def analyze(a):
    work, out = Path(a.work), Path(a.out)
    fk = json.loads((work / "tf1-forks.json").read_bytes())
    forks = sorted(fk["forks"], key=lambda r: r["k"])
    assert [r["k"] for r in forks] == list(range(32)) and fk["fork_workers"] == 6
    t0, t1 = fk["window"]["mach_t0"], fk["window"]["mach_t1"]
    # command buffers (every one of this process, all queues), host clock seconds
    files = sorted(glob.glob(str(work / "gpu-trace.*.tsv")))
    assert len(files) == 1, files
    spans, bad_order = [], 0
    with open(files[0]) as f:
        hdr = f.readline().rstrip("\n").split("\t")
        ix = {n: i for i, n in enumerate(hdr)}
        for line in f:
            c = line.rstrip("\n").split("\t")
            if len(c) < len(hdr):
                continue
            g0, g1 = float(c[ix["gpu_start"]]), float(c[ix["gpu_end"]])
            if g0 <= 0 or g1 < g0:
                bad_order += 1
                continue
            cm, dn = float(c[ix["committed"]]), float(c[ix["done"]])
            if not (cm <= g0 + 1e-3 and g1 <= dn + 1e-3):
                bad_order += 1
            spans.append((g0, g1, c[ix["tag"]], c[ix["queue"]]))
    ivs = [(s, e) for s, e, _, _ in spans]
    in_win = [(s, e) for s, e in ivs if e > t0 and s < t1]

    n_bins = int((t1 - t0) / BIN_S + 1 - 1e-9)
    bins = []
    for i in range(n_bins):
        a_, b_ = t0 + i * BIN_S, min(t0 + (i + 1) * BIN_S, t1)
        w_ = b_ - a_
        bins.append({"bin": i, "t_rel_start_s": round(a_ - t0, 6), "t_rel_end_s": round(b_ - t0, 6),
                     "busy_fraction": round(union_busy(ivs, a_, b_) / w_, 6),
                     "mean_concurrent_cbs": round(summed(ivs, a_, b_) / w_, 6),
                     "forks_running": sum(1 for r in forks if r["start"] < b_ and r["end"] > a_)})
    rel = [{"k": r["k"], "worker": r["worker"], "recv_s": round(r["recv"] - t0, 6), "start_s": round(r["start"] - t0, 6),
            "end_s": round(r["end"] - t0, 6), "core_s": round(r["end"] - r["start"], 6)} for r in forks]
    wall = t1 - t0

    def win(a_, b_):
        return {"from_s": round(a_ - t0, 6), "to_s": round(b_ - t0, 6), "seconds": round(b_ - a_, 6),
                "busy_fraction": round(union_busy(ivs, a_, b_) / (b_ - a_), 6),
                "mean_concurrent_cbs": round(summed(ivs, a_, b_) / (b_ - a_), 6),
                "mean_forks_running": round(sum(max(0.0, min(r["end"], b_) - max(r["start"], a_)) for r in forks) / (b_ - a_), 4)}

    tail = win(t1 - TAIL_S, t1)
    mid_a = max(r["end"] for r in forks if r["k"] < 6)          # all of wave 1 (k 0-5) has ended
    mid_b = min(r["start"] for r in forks if r["k"] >= 30)      # the last two forks start
    mid = win(mid_a, mid_b)
    # sensitivity: a fixed middle (0.8 s .. 0.4 s before the end) and wave 2-5 start-to-end by k
    mid2 = win(t0 + 0.8, t1 - 0.4 - 0.0)
    ratio = tail["busy_fraction"] / mid["busy_fraction"] if mid["busy_fraction"] > 0 else float("nan")
    ratio2 = tail["busy_fraction"] / mid2["busy_fraction"] if mid2["busy_fraction"] > 0 else float("nan")
    ratio_conc = tail["mean_concurrent_cbs"] / mid["mean_concurrent_cbs"] if mid["mean_concurrent_cbs"] > 0 else float("nan")
    if ratio <= 0.5:
        verdict = "PASS"
    elif ratio >= 0.9:
        verdict = "FAIL"
    else:
        verdict = "inconclusive"
    # worker idle after the queue empties
    w_end = {}
    for r in forks:
        w_end[r["worker"]] = max(w_end.get(r["worker"], 0.0), r["end"])
    idle_after_empty = sum(t1 - e for e in w_end.values())

    prover = json.loads((work / "prover-summary.json").read_bytes())
    ioreg = prover["ioreg_samples"]
    shared_off = fk["window"]["shared_clock_t0"] - t0  # shared clock minus mach clock at the window start
    io = []
    for st, util in ioreg:
        m = st - shared_off
        if t0 - 0.3 <= m <= t1 + 0.3:
            io.append({"t_rel_s": round(m - t0, 3), "device_utilization_pct": util})
    def io_mean(a_, b_):
        v = [r["device_utilization_pct"] for r in io if a_ - t0 <= r["t_rel_s"] <= b_ - t0]
        return round(sum(v) / len(v), 2) if v else None

    tags = {}
    for s, e, tg, qn in spans:
        if e > t0 and s < t1:
            tags[tg] = tags.get(tg, 0) + 1
    guest = json.loads((work / "guest-summary.json").read_bytes())
    gev = guest["served_event"]
    srv_t = prover["served_event"]["timing"]
    res = {
        "schema": "zk60-claude-tf1-result/1",
        "scope": "benchmark-only, verifier not reviewed; one trained 8B request, six fork workers, solo; measurement only",
        "verdict": verdict,
        "verdict_rule": {"PASS": "last-0.38-s busy fraction <= 0.5 x middle-waves busy fraction",
                         "FAIL": "within 10% of (>= 0.9 x) the middle waves: tail device-limited, recoverable gain < 2%",
                         "inconclusive": "anything between"},
        "busy_fraction_last_0.38s": tail["busy_fraction"],
        "busy_fraction_middle_waves": mid["busy_fraction"],
        "ratio_last_over_middle": round(ratio, 4),
        "windows": {"fork_window_s": round(wall, 6), "last_0.38s": tail, "middle_waves": mid,
                    "middle_waves_definition": "from the end of the last of forks 0-5 to the start of the first of forks 30-31",
                    "sensitivity_middle_fixed_0.8s_to_end_minus_0.4s": mid2,
                    "sensitivity_ratio_last_over_fixed_middle": round(ratio2, 4),
                    "secondary_ratio_mean_concurrent_cbs_last_over_middle": round(ratio_conc, 4)},
        "worker_idle_after_queue_empty": {
            "worker_finish_s": {str(k): round(v - t0, 4) for k, v in sorted(w_end.items())},
            "idle_worker_seconds_to_window_end": round(idle_after_empty, 4),
            "as_wall_seconds_over_6_workers": round(idle_after_empty / 6, 4),
            "workers_finished_more_than_0.3s_before_end": sum(1 for v in w_end.values() if t1 - v > 0.3)},
        "forks": rel,
        "feed": [{"k": r["k"], "loop_start_s": round(r["loop_start"] - t0, 6), "witness_ready_s": round(r["witness_ready"] - t0, 6),
                  "sent_s": round(r["sent"] - t0, 6)} for r in sorted(fk["feed"], key=lambda r: r["k"])],
        "bins_50ms": bins,
        "method": {
            "device_busy": "union (>= 1 executing) of Metal command-buffer [GPUStartTime, GPUEndTime] intervals of the "
                           "prover process, all queues, from the existing HL_A27_GPU_TRACE trace, clipped to each 50 ms bin; "
                           "the GPU clock is the Mach host clock the fork stamps use",
            "resolution": "50 ms bins (command-buffer timestamps themselves are sub-millisecond); fork stamps from mach_absolute_time",
            "caveat": "a command buffer executing is not the same as the GPU being full: busy fraction counts time with at "
                      "least one command buffer on the device, not the share of its cores; mean_concurrent_cbs is the summed "
                      "command-buffer time per bin over the bin width",
            "corroboration": "whole-device 'Device Utilization %' from ioreg every 0.25 s (coarse), listed in ioreg_samples",
            "trace_cost": "the A27 trace formats one line per command buffer (a mutex and a buffered write); it perturbs the "
                          "run slightly, which the fork wall below (served event) lets the reader judge",
            "command_buffers_in_fork_window": len(in_win), "command_buffers_total": len(spans),
            "command_buffers_with_out_of_order_stamps": bad_order,
            "call_site_tags_in_fork_window": dict(sorted(tags.items(), key=lambda kv: -kv[1])),
        },
        "ioreg_samples": io,
        "ioreg_mean_utilization_pct": {"last_0.38s": io_mean(t1 - TAIL_S, t1), "middle_waves": io_mean(mid_a, mid_b)},
        "gates": {
            "guest_accepted": guest["accepted"], "guest_frame_set_unchanged": guest["frame_set_unchanged"],
            "guest_next_token": gev["next_token"], "expected_next_token": EXPECTED_TOKEN,
            "next_token_matches": gev["next_token"] == EXPECTED_TOKEN,
            "guest_whole_run_floor_bits": gev["whole_run_floor_bits"],
            "guest_frames_verified": gev["frames_verified"],
            "input_owner_checked": gev["input_owner_checked"], "output_owner_checked": gev["output_owner_checked"],
            "receipt_bytes": prover["segment_bytes_total"], "frame_set_sha256": prover["frame_set_sha256"],
            "prover_schedule": prover["serve_start_schedule"],
        },
        "served_timing_s": {k: srv_t[k] for k in ("seal_s", "bounds_commit_s", "stage_in_s", "head_s", "forks_wall_s",
                                                  "fork_core_sum_s", "join_s", "stage_out_s", "write_s")},
        "run_ids_and_pins": {
            "guard_runs": json.loads((work / "guards.json").read_bytes()),
            "metal_prover_with_tf1_timing_patch_sha256": json.loads((work / "adapter.json").read_bytes())["prover"]["sha256"],
            "cpu_guest_v2_without_timing_patch_sha256": json.loads((work / "adapter.json").read_bytes())["guest"]["sha256"],
            "tf1_timing_patch_sha256": sha256_file(HERE / "tf1_timing.patch"),
            "v2_overlay_patch_sha256": "fcc9330d0f1e526072cd54baaa825f14f1a5fb45a5c391c878c28b7615db484b"},
        "reference_gate_d": {"forks_wall_s": 3.387436, "fork_core_sum_s": 18.871316, "source": "D86_8B_STAGE2_V2_QUALIFICATION.json"},
    }
    out.mkdir(parents=True, exist_ok=True)
    (out / "TF1_RESULT.json").write_text(json.dumps(res, indent=2) + "\n")
    raw = {"schema": "zk60-claude-tf1-trace/1", "clock": fk["clock"], "window_mach_s": fk["window"], "fork_workers": fk["fork_workers"],
           "forks": fk["forks"], "feed": fk["feed"], "bin_s": BIN_S, "bins_50ms": bins,
           "command_buffers_in_fork_window": [[round(s - t0, 7), round(e - t0, 7), tg, qn] for (s, e, tg, qn) in spans if e > t0 and s < t1]}
    (out / "tf1_trace.json").write_text(json.dumps(raw) + "\n")
    print(json.dumps({k: res[k] for k in ("verdict", "busy_fraction_last_0.38s", "busy_fraction_middle_waves", "ratio_last_over_middle")}))


def report(a):
    r = json.loads((Path(a.out) / "TF1_RESULT.json").read_bytes())
    rep = json.loads(Path(a.replicate).read_bytes()) if a.replicate else None
    W, g, ids = r["windows"], r["gates"], r["run_ids_and_pins"]
    L = []
    L += ["# T-F1: device busy in the last 0.38 s of the 8B fork window", "",
          "Benchmark-only, verifier not reviewed. One trained 8B request (prompt 0 of the frozen workload), six fork workers, solo; "
          "measurement only (no proof byte changed).", "",
          f"## Verdict: {r['verdict']}", "",
          f"- Device busy fraction, last 0.38 s of the fork window: **{r['busy_fraction_last_0.38s']:.3f}**",
          f"- Device busy fraction, middle waves ({W['middle_waves']['seconds']:.2f} s, {W['middle_waves']['from_s']:.2f} to {W['middle_waves']['to_s']:.2f} s): **{r['busy_fraction_middle_waves']:.3f}**",
          f"- Ratio last / middle: **{r['ratio_last_over_middle']:.3f}** (PASS needs <= 0.5; FAIL needs >= 0.9; between is inconclusive)",
          f"- Sensitivity, fixed middle (0.8 s to end - 0.4 s): busy {W['sensitivity_middle_fixed_0.8s_to_end_minus_0.4s']['busy_fraction']:.3f}, ratio {W['sensitivity_ratio_last_over_fixed_middle']:.3f}",
          f"- Mean command buffers executing at once, last / middle: {W['last_0.38s']['mean_concurrent_cbs']:.2f} / {W['middle_waves']['mean_concurrent_cbs']:.2f} (ratio {W['secondary_ratio_mean_concurrent_cbs_last_over_middle']:.3f})",
          f"- Coarse ioreg 'Device Utilization %' (0.25 s samples), last / middle: {r['ioreg_mean_utilization_pct']['last_0.38s']} / {r['ioreg_mean_utilization_pct']['middle_waves']}"]
    if rep:
        L += ["", f"Replicate (same binaries, second request, same script): last {rep['busy_fraction_last_0.38s']:.3f}, middle {rep['busy_fraction_middle_waves']:.3f}, "
              f"ratio {rep['ratio_last_over_middle']:.3f}, verdict {rep['verdict']}; fork wall {rep['served_timing_s']['forks_wall_s']:.3f} s "
              f"(this run: {r['served_timing_s']['forks_wall_s']:.3f} s; gate (d): 3.387 s). Replicate files: TF1_RESULT_replicate.json."]
    L += ["", "## Reading", "",
          "The device had spare capacity in the tail, but less than the PASS line asks for: with two forks running, command buffers "
          "were on the device about 57 to 61 % of the time against about 86 to 87 % with six forks, and the average number of command "
          "buffers in flight halves. That is evidence that part of the 0.32 to 0.37 s tail is not device-limited, and it does not "
          "meet the 'at most half' criterion. It also does not meet the FAIL criterion (within 10 %), so the 2 % recoverable-gain "
          "floor is neither confirmed nor refuted by this trace. The last two forks run at 0.32 to 0.40 s of core time against about "
          "0.5 s at six concurrent, so they are faster alone, as the handoff read.", "",
          "## Method and resolution", ""]
    for k in ("device_busy", "resolution", "caveat", "corroboration", "trace_cost"):
        L.append(f"- {k.replace('_', ' ')}: {r['method'][k]}")
    L += [f"- command buffers in the fork window: {r['method']['command_buffers_in_fork_window']} (of {r['method']['command_buffers_total']} in the process); out-of-order stamps: {r['method']['command_buffers_with_out_of_order_stamps']}; call sites: {r['method']['call_site_tags_in_fork_window']}",
          "- fork stamps: mach_absolute_time at the start and end of each fork's `prove_one` (and at the worker's receive), per worker; "
          "the feed loop's loop-start, witness-ready and handoff stamps per block are in `TF1_RESULT.json` (`feed`).",
          "- middle waves: from the end of the last of forks 0-5 to the start of the first of forks 30-31.", "",
          "## Gates", "",
          f"- CPU guest built from the v2 overlay without the timing patch: accepted = {g['guest_accepted']}, frames verified {g['guest_frames_verified']}, whole-run floor {g['guest_whole_run_floor_bits']} bits, input/output owner checks {g['input_owner_checked']}/{g['output_owner_checked']}, receipt frame set unchanged by the check: {g['guest_frame_set_unchanged']}",
          f"- next token {g['guest_next_token']} (expected {g['expected_next_token']}): match = {g['next_token_matches']}",
          f"- receipt {g['receipt_bytes']} bytes, frame-set sha256 {g['frame_set_sha256']}",
          f"- schedule: {g['prover_schedule']}",
          f"- guard runs: prover {ids['guard_runs']['prover']['run_id']} (peak RSS {ids['guard_runs']['prover']['peak_rss_gib']} GiB, peak VRAM {ids['guard_runs']['prover']['peak_vram_mib']} MiB), guest {ids['guard_runs']['guest']['run_id']} (peak RSS {ids['guard_runs']['guest']['peak_rss_gib']} GiB)"]
    if rep:
        L.append(f"- replicate guard runs: prover {rep['run_ids_and_pins']['guard_runs']['prover']['run_id']}, guest {rep['run_ids_and_pins']['guard_runs']['guest']['run_id']}")
    L += [f"- builds (guard class build): Metal prover = v2 overlay + tf1_timing.patch, sha256 {ids['metal_prover_with_tf1_timing_patch_sha256']}; CPU guest = v2 overlay only, sha256 {ids['cpu_guest_v2_without_timing_patch_sha256']}",
          f"- tf1_timing.patch sha256 {ids['tf1_timing_patch_sha256']}; v2 overlay patch sha256 {ids['v2_overlay_patch_sha256']}", "",
          "## Per-fork table (seconds from the fork window start)", "", "| k | worker | start | end | core |", "|---:|---:|---:|---:|---:|"]
    for f in r["forks"]:
        L.append(f"| {f['k']} | {f['worker']} | {f['start_s']:.3f} | {f['end_s']:.3f} | {f['core_s']:.3f} |")
    wi = r["worker_idle_after_queue_empty"]
    L += ["", f"Worker finish times: {wi['worker_finish_s']}; {wi['workers_finished_more_than_0.3s_before_end']} workers finished more than 0.3 s before the window end; "
          f"idle worker-seconds to the window end {wi['idle_worker_seconds_to_window_end']} ({wi['as_wall_seconds_over_6_workers']} s of wall over six workers).", "",
          f"Fork window {W['fork_window_s']:.3f} s; the served-event fork wall is {r['served_timing_s']['forks_wall_s']:.3f} s (gate (d): 3.387 s). "
          "The first wave of this run took longer than gate (d)'s first wave; the replicate's did not (see the replicate file).", "",
          "## 50 ms bins (busy fraction; mean command buffers in flight; forks running)", "", "| bin | from s | busy | in flight | forks |", "|---:|---:|---:|---:|---:|"]
    for b in r["bins_50ms"]:
        L.append(f"| {b['bin']} | {b['t_rel_start_s']:.2f} | {b['busy_fraction']:.3f} | {b['mean_concurrent_cbs']:.2f} | {b['forks_running']} |")
    L += ["", "The last bin is shorter than 50 ms. Raw spans and stamps: `tf1_trace.json`; run script: `run_tf1.py`; patch: `tf1_timing.patch`.", ""]
    (Path(a.out) / "TF1_RESULT.md").write_text("\n".join(L))


# ------------------------------------------------------------------ main
def orchestrate(a):
    work = Path(a.work).resolve()
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True, mode=0o700)
    a.work = str(work)
    sha = prepare(a)
    me = str(Path(__file__).resolve())
    common = ["--work", str(work), "--adapter-sha256", sha]
    gp = run_guarded("claude-tf1-prover", "gpu", 100, 160, work / "prover.guard.json",
                     [sys.executable, "-B", me, "prover-worker", *common])
    if gp["peak_rss_gib"] >= STOP_RSS_GIB:
        raise RuntimeError(f"STOP: peak RSS {gp['peak_rss_gib']} GiB")
    gg = run_guarded("claude-tf1-guest", "cpu", 24, 64, work / "guest.guard.json",
                     [sys.executable, "-B", me, "guest-worker", *common])
    gs = json.loads((work / "guest-summary.json").read_bytes())
    print("guest accepted:", gs["accepted"], "next token:", gs["served_event"]["next_token"])
    if not gs["accepted"] or gs["served_event"]["next_token"] != EXPECTED_TOKEN:
        raise RuntimeError("STOP: guest refused or next token mismatch")
    (work / "guards.json").write_text(json.dumps({"prover": {k: gp[k] for k in ("run_id", "exit", "child_wall_seconds", "peak_rss_gib", "peak_vram_mib")},
                                                  "guest": {k: gg[k] for k in ("run_id", "exit", "child_wall_seconds", "peak_rss_gib")}}, indent=2) + "\n")
    analyze(a)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    for n in ("work", "prover_bin", "guest_bin", "prover_export", "guest_export", "v2_tree", "out"):
        r.add_argument("--" + n.replace("_", "-"), required=True)
    for n in ("prover-worker", "guest-worker"):
        p = sub.add_parser(n)
        p.add_argument("--work", required=True)
        p.add_argument("--adapter-sha256", required=True)
    an = sub.add_parser("analyze")
    an.add_argument("--work", required=True)
    an.add_argument("--out", required=True)
    rp = sub.add_parser("report")
    rp.add_argument("--out", required=True)
    rp.add_argument("--replicate")
    a = ap.parse_args()
    {"run": orchestrate, "prover-worker": prover_worker, "guest-worker": guest_worker, "analyze": analyze, "report": report}[a.cmd](a)


if __name__ == "__main__":
    main()
