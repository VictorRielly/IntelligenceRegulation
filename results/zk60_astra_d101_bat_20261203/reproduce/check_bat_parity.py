"""Run the pinned five-profile native controls and compare with the verified parent inventory."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("baseline",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--build-only",action="store_true")
    args=p.parse_args()
    repo=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    helpers=repo/"results/zk60_astra_d101_20261202/reproduce"
    candidate=args.candidate.resolve()
    given=json.loads((candidate/"source-manifest.json").read_bytes())
    assert given["revision"]=="3a36c9a3b27bbd25c3bb6097cfbab1fcabea8b60"
    positive=candidate/"positive-controls"
    positive.mkdir(mode=0o700, exist_ok=True)
    for action,role in (("build","build"),("compute","gpu")):
        if action=="compute" and args.build_only:
            return
        terminal=positive/(action+".guard.json")
        if terminal.exists() and json.loads(terminal.read_bytes())["exit"]==0:
            continue
        env=dict(os.environ,D100_REPO=str(repo),ZK60_GUARD_HISTORY=str(positive/(action+".history.jsonl")))
        child=[sys.executable,"-B",helpers/"positive_controls.py",action,candidate,"--guarded-leaf"]
        if action=="compute":
            child=[sys.executable,"-B",Path(__file__).resolve().parent/"quiet_command.py","--leaf",
                   "--out",positive,"--label","astra-t1b-compute-controls","--",*child]
        subprocess.run([sys.executable,"-B",repo/"scripts/zk60_resource_guard.py","run","--class",role,"--label",
                       "astra-t1b-"+action+"-controls","--need-gib","32","--cap-gib","64","--wait-secs","2700",
                       "--max-secs","3600","--log",positive/(action+".log"),"--result-json",terminal,"--",
                       *child],
                       env=env,check=True)
    subprocess.run([sys.executable,"-B",helpers/"check_controls.py",args.baseline,candidate,args.out],check=True)

if __name__=="__main__":
    main()
