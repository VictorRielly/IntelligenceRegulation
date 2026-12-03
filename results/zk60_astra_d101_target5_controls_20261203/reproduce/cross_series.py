"""Build the release candidate and frozen CPU guest, then cross-read all five profiles."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time
HERE=Path(__file__).resolve().parent
def passed(p):
    if not p.is_file(): return False
    g=json.loads(p.read_bytes())
    return g["exit"]==0 and not any(g.get(k) for k in ("guard_killed","refused","guard_error","gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))
def run(*args):
    subprocess.run([sys.executable,"-B",*args],check=True)
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("work",type=Path);ap.add_argument("frozen",type=Path)
    ap.add_argument("--after",type=Path,help="wait for an already submitted shared-guard result before requesting the next slot")
    a=ap.parse_args();w=a.work.resolve();frozen=a.frozen.resolve();candidate=w/"candidate"
    if a.after:
        while not a.after.exists(): time.sleep(3)
    for mode in ("examples","tests"):
        if not any(passed(p) for p in candidate.glob("build-reference-"+mode+"-*/guard.json")):
            print("Building release",mode,flush=True)
            run(candidate/"build.py","reference",mode)
    guest=w/"parent-cpu-guest"
    if not passed(guest/"guard.json"):
        print("Building first-parent CPU-only J31 reader",flush=True)
        run(HERE/"guest_build.py",w/"parent",guest)
    out=w/"cross"
    if not passed(out/"guard.json"):
        print("Checking fresh receipts on the independent parent CPU",flush=True)
        run(HERE/"cross.py",w,frozen,guest,out)
    assert passed(out/"guard.json") and (out/"CROSS_CPU.json").is_file()
if __name__=="__main__":main()
