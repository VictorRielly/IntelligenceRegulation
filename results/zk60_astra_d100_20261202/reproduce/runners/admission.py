"""One shared quiet-window sampler. Store executable basenames and counts, never argv."""
from datetime import datetime, timezone
from pathlib import Path
import os
import subprocess
import time

REPO = Path(os.environ['D100_REPO']).resolve(strict=True)
HOLDS = [Path("/", "tmp", "HOLD"), *(REPO / "results" / name / "HOLD" for name in (
    "zk60_astra_20261026", "zk60_resource_guard", "zk60_media_app_20261021",
    "zk60_shieldstral_prep_20261021", "zk60_shieldstral_export_20261026"))]
HEAVY = ("zk60_classify", "d84_first_block_fixture", "zk60_token_io", "hashline-",
         "rustc", "cargo", "rust-analyzer", "clang", "swiftc", "swift-frontend", "xcodebuild", "cmake", "ninja", "lake", "lean", "llama-bench", "ds4-bench", "ds4_bench")


def utc():
    return datetime.now(timezone.utc).isoformat()


def ps_sample(owned):
    raw = subprocess.check_output(["/bin/ps", "-axo", "pid=,ppid=,pcpu=,rss=,comm="], text=True)
    rows = {}
    for line in raw.splitlines():
        pid, parent, cpu, rss, command = line.split(None, 4)
        rows[int(pid)] = (int(parent), float(cpu), int(rss), Path(command).name)
    if len(rows) <= 10:
        raise RuntimeError("host process visibility required")
    children = {owned} if owned else set()
    while True:
        found = {pid for pid, r in rows.items() if r[0] in children}
        if found <= children:
            break
        children.update(found)
    foreign = [dict(pid=pid, executable=r[3], cpu_pct_one_core=r[1], rss_mib=r[2]/1024)
               for pid, r in rows.items() if pid not in children and r[3] != "ps"]
    foreign.sort(key=lambda r: -r["cpu_pct_one_core"])
    heavy = [r for r in foreign if r["executable"].startswith(HEAVY) or r["executable"] in ("cc", "c++", "make", "ld")]
    # A non-compiler such as git can independently exceed the CPU line. Use
    # this same process snapshot to preserve its parentage as well.
    suspects = {proc["pid"]: proc for proc in heavy}
    if sum(proc["cpu_pct_one_core"] for proc in foreign) > 320:
        suspects.update((proc["pid"], proc) for proc in foreign[:3])
    for proc in suspects.values():
        ancestry = []
        seen = set()
        parent = rows[proc["pid"]][0]
        while parent in rows and parent not in seen:
            seen.add(parent)
            ancestry.append({"pid": parent, "executable": rows[parent][3]})
            parent = rows[parent][0]
        proc["ancestry"] = ancestry
    cpus = os.cpu_count()
    if not cpus:
        raise RuntimeError("logical CPU count unavailable")
    return dict(utc=utc(), monotonic_s=time.monotonic(), load=os.getloadavg(),
                owned_rss_gib=sum(rows[p][2] for p in children if p in rows)/2**20,
                foreign_cpu_pct_one_core=sum(r["cpu_pct_one_core"] for r in foreign),
                foreign_heavy=heavy, foreign_cpu_limit_one_core=320,
                top_external_cpu=foreign[:10], active_holds=[str(p) for p in HOLDS if p.exists()])


def occupied(sample):
    return bool(sample["foreign_heavy"] or sample["active_holds"]
                or sample["foreign_cpu_pct_one_core"] > sample["foreign_cpu_limit_one_core"])

import json
import re
import sys
sys.path[:0] = [str(REPO/'results/zk60_astra_20261026/app_small_receipt_20261129'),
                str(REPO/'results/zk60_astra_20261026/resident_writer_candidate_20261112')]
import timing_quiet
import d65_stream as d65
from boundary_run import require
def output(cmd, **kw):
    return subprocess.check_output(cmd,text=True,**kw).strip()

def host_gate():
    state = load_guard_state()
    own = os.environ["ZK60_GUARD_RUN_ID"]
    require(state["heavy_lock_free"] is False and state["build_lock_free"] is True and
            [(x["run_id"], x["class"]) for x in state["live_guarded_jobs"] if x["class"] in ("build","cpu","gpu")]
            == [(own, "gpu")], "current job must own the sole common heavy slot")
    try:
        quiet_probe = timing_quiet.check()
    except RuntimeError as err:
        quiet_probe = dict(ds4_bench_absent=False, reason=str(err))
    ps = ps_sample(None)
    top = output(["/usr/bin/top", "-l", "2", "-s", "1", "-n", "0"], timeout=15)
    idle = float(re.findall(r"CPU usage:.*?([0-9.]+)% idle", top)[-1])
    meter = d65.Activity()
    meter.sample()
    power = output(["pmset", "-g", "batt"]).splitlines()[0]
    policy = output(["pmset", "-g", "custom"])
    therm = output(["pmset", "-g", "therm"])
    limits = [int(x) for x in re.findall(r"CPU_(?:Speed|Scheduler)_Limit\s*=\s*(\d+)", therm)]
    return dict(**ps, quiet_probe=quiet_probe, idle_pct=idle, gpu_busy_pct=meter.rows[-1][2], power=power,
                policy=policy, thermal=therm, throttled=any(n < 100 for n in limits),
                guard={k:state[k] for k in ("heavy_lock_free","build_lock_free","mem_available_gib",
                                           "swap_used_gib","gpu_used_mib","live_guarded_jobs")})


def load_guard_state():
    import json
    return json.loads(output([sys.executable, "-IB", REPO/"scripts/zk60_resource_guard.py", "status", "--json"]))


def quiet(s):
    return (s["quiet_probe"]["ds4_bench_absent"] and not (occupied(s) or s["throttled"])
            and s["idle_pct"] >= 90 and s["gpu_busy_pct"] <= 10)


