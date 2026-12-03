"""Run the fresh-coin structural census under the project's shared GPU guard."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("stage",type=Path)
parser.add_argument("out",type=Path)
args=parser.parse_args()
stage=args.stage.resolve(strict=True)
out=args.out.resolve()
os.umask(0o077)
out.mkdir(parents=True,exist_ok=False)
repo=Path(os.environ["D100_REPO"]).resolve(strict=True)
guard=repo/"scripts/zk60_resource_guard.py"
env=dict(os.environ,ZK60_GUARD_HISTORY=str(out/"history.jsonl"),ZK60_GUARD_VRAM_CAP_MIB="32768")
subprocess.run([sys.executable,guard,"run","--class","gpu","--label","d101-t5-fresh-native-census",
                "--need-gib","32","--cap-gib","64","--wait-secs","900","--max-secs","3600",
                "--log",out/"native.log","--result-json",out/"guard.json","--",sys.executable,"-B",
                Path(__file__).with_name("fresh.py"),stage/"fresh",out/"requests"],env=env,check=True)
g=json.loads((out/"guard.json").read_bytes())
assert g["exit"]==0 and not any(g[k] for k in ("guard_killed","refused","guard_error","gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))
