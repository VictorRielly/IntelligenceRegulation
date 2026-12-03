"""Run the W2 crossover and the trained J comparison under one quiet reservation."""
from pathlib import Path
import argparse
import json
import subprocess
import sys


def contention_logs(paths):
    found=[]
    for path in paths:
        if path.is_file():
            body=path.read_text(errors="replace")
            if "outside contention" in body.lower():
                found.append(path.parent.name)
    return found


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("parent_profile","candidate_profile","parent_j","candidate_j","out"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    out=args.out.resolve()
    out.mkdir(parents=True,mode=0o700,exist_ok=False)
    here=Path(__file__).resolve().parent
    attempts=[]
    for i in range(1,4):
        arm=out/f"w2-{i}"
        p=subprocess.run([sys.executable,"-B",here/"bat_series.py",args.parent_profile,args.candidate_profile,arm])
        if p.returncode==0:
            break
        rejected=contention_logs(arm.glob("*/run.log"))
        if not rejected or i==3:
            p.check_returncode()
        attempts.append(dict(series=arm.name,rejected_by_contention=rejected))
    (out/"w2-accepted").write_text(arm.name+"\n")
    (out/"w2-exclusions.json").write_text(json.dumps(attempts,indent=2)+"\n")
    subprocess.run([sys.executable,"-B",here/"trained_bat.py",args.parent_j,args.candidate_j,out/"trained-j.json"],check=True)


if __name__=="__main__":
    main()
