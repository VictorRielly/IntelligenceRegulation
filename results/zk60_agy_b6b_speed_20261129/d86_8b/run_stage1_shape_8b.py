#!/usr/bin/env python3
"""Stage 1(b) synthetic 8B shape stream on current HEAD with Activity GPU sampling.

Adapted from results/zk60_composed_8b_20261123/run_8b.py and summary_8b.py.
Recorded difference from results/zk60_composed_8b_20261123/run_8b.py:
  1. Accepts an explicit --bin path (newly built from clean git archive of current HEAD)
     and --work directory outside the repository instead of a hardcoded Nov 23 binary path.
  2. Runs the 2-lane decision pair 'serve8+lanes2,serve8+lanes2+frs1+sf1' (defaults vs
     both GPU switches ON, 6 interleaved passes, arm order reversed in odd passes).
  3. Wraps the test binary inside Activity(clock=shared_clock) in the guarded GPU leaf,
     stamping every output line on POSIX CLOCK_MONOTONIC so per-pass and per-arm GPU busy %,
     CPU busy %, peak sampled GPU MiB, and minimum free disk GiB (> 45 GiB check) are
     recorded alongside summary_8b.py's steady-gap and test SUMMARY rates.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
ASTRA_APP = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
sys.path.insert(0, str(ASTRA_APP))

from d65_stream import Activity
from d86_inference import save, shared_clock
from d86_8b_workload import need

GUARD = REPO / "scripts/zk60_resource_guard.py"
TEST = "private_block::run::fork::tests::a22::a22_stream_ab"
ENV = {
    "HL_GPU": "1",
    "HL_GPU_REQUIRED": "1",
    "HL_PB_ORACLE": "0",
    "HL_METAL_TIMING": "0",
    "HL_D55_PROFILE": "W16R2_8B_T128_H24",
    "HL_D55_L": "32",
    "HL_D55_WORKERS": "6",
    "HL_A19_BUDGET_GIB": "32",
    "HL_D55_AB_ALTERNATE": "1",
}
STRIP = (
    "ZK60_GUARD_POLL_SECS",
    "HL_D55_AHEAD",
    "HL_A27_GPU_TRACE",
    "HL_A35_BOUNDS_AHEAD",
    "HL_METAL_FUSED_RS",
    "HL_METAL_SPARSE_FOLD",
    "HL_METAL_OPEN_FAST",
    "HL_METAL_BATCH_TAIL_US",
    "HL_METAL_TAIL_BUDGET_US",
    "HL_METAL_QUEUES",
    "HL_METAL_SPIN_US",
    "HL_A36_CORE_AHEAD",
)
NEED_GIB, CAP_GIB = "80", "110"

REQ0_RE = re.compile(
    r"A22-AB REQ \S+ L\d+ N\d+ \[([^\]]+)\] pass (\d+) request 0:"
)
STREAM_RE = re.compile(
    r"A22-AB STREAM \S+ L\d+ N\d+ \[([^\]]+)\] pass (\d+): (\d+) requests in ([0-9.]+) s "
    r"\(([^)]*)\); steady ([0-9.]+) tok/s; amortized ([0-9.]+) tok/s; completions ([0-9., ]+); "
    r"latency from arrival ([0-9., ]+); from the sealing turn ([0-9., ]+); "
    r"footprint start ([0-9.]+) GiB, peak ([0-9.]+) GiB, end ([0-9.]+) GiB"
)
SUMMARY_RE = re.compile(
    r"A22-AB SUMMARY \S+ L\d+ N\d+ \| \[([^\]]+)\] \| (\d+) passes \| "
    r"steady mean ([0-9.]+) tok/s \(best ([0-9.]+)\) \| "
    r"amortized mean ([0-9.]+) tok/s \(best ([0-9.]+)\) \| "
    r"mean latency ([0-9.]+) s \(first request ([0-9.]+) s, best ([0-9.]+)\) \| "
    r"peak footprint ([0-9.]+) GiB"
)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(4 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def exclusive_gpu_slot(expected_label: str) -> str:
    state = json.loads(
        subprocess.check_output([sys.executable, "-B", str(GUARD), "status", "--json"])
    )
    heavy = [j for j in state["live_guarded_jobs"] if j["class"] in ("build", "cpu", "gpu")]
    run_id = os.environ.get("ZK60_GUARD_RUN_ID")
    need(
        run_id
        and not state["heavy_lock_free"]
        and len(heavy) == 1
        and heavy[0]["run_id"] == run_id
        and heavy[0]["class"] == "gpu"
        and heavy[0]["label"] == expected_label,
        "exclusive GPU guard slot for Stage 1(b) shape stream",
    )
    return run_id


def worker(work: Path, bin_path: Path, arms: str, passes: int, label: str):
    guard_id = exclusive_gpu_slot(f"agy-b6b-d86-8b-stage1-{label}")
    raw_dir = work / "raw"
    raw_dir.mkdir(exist_ok=True)
    log_path = raw_dir / f"{label}.log"
    samples_path = raw_dir / f"{label}.samples.json"
    summary_json = raw_dir / f"{label}.summary.json"

    min_free_gib = shutil.disk_usage(work).free / 2**30
    need(min_free_gib > 45.0, f"free disk before Stage 1(b) must exceed 45 GiB (got {min_free_gib:.2f})")

    env = os.environ.copy()
    for k in STRIP:
        env.pop(k, None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.update(ENV)
    env["HL_A22_AB"] = arms
    env["HL_A22_AB_PASSES"] = str(passes)

    req0_ts = {}
    stamped_lines = []
    with Activity(clock=shared_clock) as trace:
        t_start = shared_clock()
        with log_path.open("w") as lf:
            proc = subprocess.Popen(
                [str(bin_path), "--ignored", "--exact", "--nocapture", TEST],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                bufsize=1,
                env=env,
            )
            assert proc.stdout is not None
            for line in proc.stdout:
                now = shared_clock()
                lf.write(line)
                lf.flush()
                free_gib = shutil.disk_usage(work).free / 2**30
                if free_gib < min_free_gib:
                    min_free_gib = free_gib
                need(free_gib > 45.0, f"free disk fell below 45 GiB during Stage 1(b): {free_gib:.2f}")
                m0 = REQ0_RE.search(line)
                if m0:
                    req0_ts[(m0.group(1), int(m0.group(2)))] = now
                stamped_lines.append((now, line.rstrip("\n")))
            rc = proc.wait()
        t_end = shared_clock()

    need(rc == 0, f"a22_stream_ab exited with code {rc}")
    need(exclusive_gpu_slot(f"agy-b6b-d86-8b-stage1-{label}") == guard_id, "same GPU guard at exit")

    save(samples_path, trace.rows)
    whole_window = trace.window(t_start, t_end)

    per_arm_passes = {}
    arm_order = []
    summaries = {}
    for _ts, line in stamped_lines:
        ms = STREAM_RE.search(line)
        if ms:
            arm = ms.group(1)
            ps = int(ms.group(2))
            r = int(ms.group(3))
            dur_s = float(ms.group(4))
            flags = ms.group(5)
            steady_tok_s = float(ms.group(6))
            amort_tok_s = float(ms.group(7))
            comp = [float(x) for x in ms.group(8).split(",")]
            lat_arr = [float(x) for x in ms.group(9).split(",")]
            fp_peak_gib = float(ms.group(12))
            need(len(comp) == r, f"expected {r} completions for {arm} pass {ps}")
            t_req0 = req0_ts[(arm, ps)]
            serve_start = t_req0 - dur_s
            serve_end = t_req0
            steady_start = serve_start + comp[1]
            steady_end = serve_start + comp[r - 2]
            full_act = trace.window(serve_start, serve_end)
            steady_act = trace.window(steady_start, steady_end)
            gap_s = (comp[r - 2] - comp[1]) / (r - 3)
            if arm not in per_arm_passes:
                per_arm_passes[arm] = []
                arm_order.append(arm)
            per_arm_passes[arm].append(
                dict(
                    pass_index=ps,
                    requests=r,
                    flags=flags,
                    pass_seconds=dur_s,
                    gap_seconds=gap_s,
                    gap_rate_positions_per_s=128.0 / gap_s,
                    stream_steady_positions_per_s=steady_tok_s,
                    stream_amortized_positions_per_s=amort_tok_s,
                    completions_s=comp,
                    latency_from_arrival_s=lat_arr,
                    footprint_peak_gib=fp_peak_gib,
                    full_pass_activity=full_act,
                    steady_window_activity=steady_act,
                )
            )
        msum = SUMMARY_RE.search(line)
        if msum:
            summaries[msum.group(1)] = dict(
                passes=int(msum.group(2)),
                steady_mean_positions_per_s=float(msum.group(3)),
                steady_best_positions_per_s=float(msum.group(4)),
                amortized_mean_positions_per_s=float(msum.group(5)),
                amortized_best_positions_per_s=float(msum.group(6)),
                mean_latency_s=float(msum.group(7)),
                first_request_mean_latency_s=float(msum.group(8)),
                first_request_best_latency_s=float(msum.group(9)),
                peak_footprint_gib=float(msum.group(10)),
            )

    arms_out = {}
    for arm in arm_order:
        plist = sorted(per_arm_passes[arm], key=lambda x: x["pass_index"])
        gaps = [p["gap_seconds"] for p in plist]
        med_gap = statistics.median(gaps)
        tot_full_s = sum(p["full_pass_activity"]["seconds"] for p in plist)
        tot_full_gpu = sum(
            p["full_pass_activity"]["seconds"] * p["full_pass_activity"]["device_gpu_busy_fraction"]
            for p in plist
        )
        tot_full_cpu = sum(
            p["full_pass_activity"]["seconds"] * p["full_pass_activity"]["host_cpu_busy_fraction"]
            for p in plist
        )
        tot_std_s = sum(p["steady_window_activity"]["seconds"] for p in plist)
        tot_std_gpu = sum(
            p["steady_window_activity"]["seconds"]
            * p["steady_window_activity"]["device_gpu_busy_fraction"]
            for p in plist
        )
        tot_std_cpu = sum(
            p["steady_window_activity"]["seconds"]
            * p["steady_window_activity"]["host_cpu_busy_fraction"]
            for p in plist
        )
        peak_gpu_mib = max(p["full_pass_activity"]["peak_sampled_gpu_mib"] for p in plist)
        arms_out[arm] = dict(
            flags=plist[0]["flags"],
            gap_seconds_by_pass=gaps,
            median_gap_seconds=med_gap,
            median_gap_positions_per_s=128.0 / med_gap,
            test_summary=summaries[arm],
            full_pass_gpu_busy_fraction=tot_full_gpu / tot_full_s,
            full_pass_cpu_busy_fraction=tot_full_cpu / tot_full_s,
            steady_window_gpu_busy_fraction=tot_std_gpu / tot_std_s,
            steady_window_cpu_busy_fraction=tot_std_cpu / tot_std_s,
            peak_sampled_gpu_mib=peak_gpu_mib,
            passes=plist,
        )

    save(
        summary_json,
        dict(
            guard_id=guard_id,
            binary_sha256=sha256_file(bin_path),
            arms_arg=arms,
            passes_arg=passes,
            min_free_disk_gib=min_free_gib,
            whole_run_activity=whole_window,
            arms=arms_out,
            samples_sha256=sha256_file(samples_path),
            log_sha256=sha256_file(log_path),
        ),
    )


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("run", "worker"))
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--bin", type=Path, required=True)
    p.add_argument("--label", default="set1")
    p.add_argument("--arms", default="serve8+lanes2,serve8+lanes2+frs1+sf1")
    p.add_argument("--passes", type=int, default=6)
    p.add_argument("--max-secs", type=int, default=2400)
    a = p.parse_args()

    work = a.work.resolve(strict=True)
    bin_path = a.bin.resolve(strict=True)
    need(not work.is_relative_to(REPO), "work directory must be outside the repository")
    if Path("/tmp/HOLD").exists():
        raise RuntimeError("ABORT: /tmp/HOLD exists")

    if a.mode == "worker":
        worker(work, bin_path, a.arms, a.passes, a.label)
        return 0

    raw_dir = work / "raw"
    raw_dir.mkdir(exist_ok=True)
    gj = raw_dir / f"{a.label}.guard.json"
    glog = raw_dir / f"{a.label}.guard.log"
    done = raw_dir / f"{a.label}.done"
    for f in (gj, glog, done):
        f.unlink(missing_ok=True)

    cmd = [
        sys.executable,
        "-IB",
        str(GUARD),
        "run",
        "--class",
        "gpu",
        "--label",
        f"agy-b6b-d86-8b-stage1-{a.label}",
        "--need-gib",
        NEED_GIB,
        "--cap-gib",
        CAP_GIB,
        "--max-secs",
        str(a.max_secs),
        "--wait-secs",
        "2400",
        "--log",
        str(glog),
        "--done",
        str(done),
        "--result-json",
        str(gj),
        "--",
        sys.executable,
        "-IB",
        str(Path(__file__).resolve()),
        "worker",
        "--work",
        str(work),
        "--bin",
        str(bin_path),
        "--label",
        a.label,
        "--arms",
        a.arms,
        "--passes",
        str(a.passes),
    ]
    cp = subprocess.run(cmd, stdin=subprocess.DEVNULL)
    return cp.returncode


if __name__ == "__main__":
    sys.exit(main())
