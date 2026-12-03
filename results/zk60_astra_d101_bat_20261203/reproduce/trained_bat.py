"""Compare matched trained J prove/verify windows on Target 1b's two source trees."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("baseline",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("out",type=Path)
    args=p.parse_args()
    repo=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    helpers=repo/"results/zk60_astra_d101_20261202/reproduce"
    readers=repo/"results/zk60_astra_d100_20261202/reproduce/runners"
    sys.path[:0]=[str(helpers),str(readers)]
    from reduce_d101 import summarize
    rows={}
    for name,root in (("parent",args.baseline),("candidate",args.candidate)):
        from account import three
        attempts=[]
        for trial in range(1,4):
            prior=set((root/"study").glob("J-*"))
            process=subprocess.run([sys.executable,"-B",helpers/"measure_window.py",root,"J"])
            directory,=set((root/"study").glob("J-*"))-prior
            if process.returncode:
                log=(directory/"run.log").read_text(errors="replace")
                if "outside contention" not in log or trial==3:
                    process.check_returncode()
                attempts.append(dict(run=directory.name,reason="outside contention"))
                continue
            raw=three(directory)
            missing=sum(r["invalid_device_intervals"] for side in ("prove","check") for r in raw[side]["repetitions"])
            if missing:
                if trial==3:
                    raise ValueError("Three trained J windows had incomplete device intervals")
                attempts.append(dict(run=directory.name,reason="missing device times",missing=missing))
                continue
            rows[name]=summarize(root,"J")
            rows[name]["previous_windows"]=attempts
            break
    result={"profile":"J","runs":rows,"comparisons":{}}
    for side in ("prove","check"):
        baseline=rows["parent"]["sides"][side]
        candidate=rows["candidate"]["sides"][side]
        result["comparisons"][side]={}
        for metric in baseline["medians"]:
            before=baseline["medians"][metric]
            after=candidate["medians"][metric]
            parent_values=[r[metric] for r in baseline["repetitions"]]
            candidate_values=[r[metric] for r in candidate["repetitions"]]
            result["comparisons"][side][metric]=dict(parent=before,candidate=after,median_reduction=1-after/before,
                ranges_disjoint=max(candidate_values)<min(parent_values))
    args.out.write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":
    run()
