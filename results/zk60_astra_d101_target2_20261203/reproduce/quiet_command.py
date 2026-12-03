"""Run a native diagnostic under the D100 quiet-admission and contention tests."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

def leaf(repo, out, command):
    sys.path.insert(0,str(repo/"results/zk60_astra_d100_20261202/reproduce/runners"))
    from admission import host_gate, occupied, ps_sample, quiet, d65
    if not os.environ.get("ZK60_GUARD_RUN_ID"):
        raise RuntimeError("Native leaf requires the shared guard")
    with (out/"admission.jsonl").open("x") as log:
        for _ in range(90):
            gate = host_gate()
            print(json.dumps(gate),file=log,flush=True)
            if quiet(gate):
                break
            time.sleep(3)
        else:
            raise RuntimeError("Quiet admission timeout")
    contested = []
    with d65.Activity() as activity, (out/"samples.jsonl").open("x") as samples:
        child = subprocess.Popen(command)
        try:
            while True:
                sample = ps_sample(child.pid)
                print(json.dumps(sample),file=samples,flush=True)
                if occupied(sample):
                    contested.append(sample["utc"])
                try:
                    status = child.wait(timeout=1.85)
                    break
                except subprocess.TimeoutExpired:
                    pass
        finally:
            if child.poll() is None:
                child.terminate()
                child.wait()
    (out/"activity.json").write_text(json.dumps(activity.rows))
    if status:
        raise SystemExit(status)
    if contested:
        raise RuntimeError(f"Outside contention in {len(contested)} sample(s), first at {contested[0]}")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",required=True,type=Path)
    parser.add_argument("--label",required=True)
    parser.add_argument("--leaf",action="store_true")
    parser.add_argument("--rss-cap-gib",type=int,default=64)
    parser.add_argument("--gpu-cap-gib",type=int,default=32)
    parser.add_argument("command",nargs=argparse.REMAINDER)
    args=parser.parse_args()
    command=args.command[1:] if args.command[:1]==["--"] else args.command
    if not command:
        parser.error("Supply a native command after --")
    out=args.out.resolve()
    repo=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    os.environ["D100_REPO"]=str(repo)
    os.umask(0o077)
    if args.leaf:
        leaf(repo,out,command)
        return
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    env=dict(os.environ,ZK60_GUARD_HISTORY=str(out/"guard-history.jsonl"),
             ZK60_GUARD_VRAM_CAP_MIB=str(1024*args.gpu_cap_gib))
    subprocess.run([sys.executable,repo/"scripts/zk60_resource_guard.py","run","--class","gpu",
                    "--label",args.label,"--need-gib","36","--cap-gib",str(args.rss_cap_gib),
                    "--wait-secs","900","--max-secs","3600","--log",out/"run.log",
                    "--result-json",out/"guard.json","--",sys.executable,"-B",__file__,"--leaf",
                    "--out",out,"--label",args.label,"--",*command],env=env,check=True)
    guard=json.loads((out/"guard.json").read_bytes())
    assert guard["exit"]==0 and not any(guard[k] for k in ("guard_killed","refused","guard_error",
        "gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))

if __name__=="__main__":
    main()
