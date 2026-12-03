"""Record audited binary and source identities, quiet exclusions and the decision-rule pin."""
import argparse
import hashlib
import json
from pathlib import Path

def read(p):
    return json.loads(p.read_bytes())
def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()
def summarize(work, probe, plan):
    choices={}
    for side in ("candidate","parent"):
        build=work/("build-"+side)
        evidence=read(build/"build.json")
        guard=read(build/"guard.json")
        assert guard["exit"]==0 and guard["run_id"]==evidence["guard"]
        evidence["peak_build_rss_gib"]=guard["peak_rss_gib"]
        driver=work/"drivers"/side
        evidence["driver"]=read(driver/"driver.json")
        for label,expected in evidence["driver"]["binaries"].items():
            assert sha(driver/("target-"+label)/"release/examples/zk60_classify")==expected
        choices[side]=evidence
    excluded=[]
    for series in ("cache","build"):
        base=work/("timing-"+series)
        rows=read(base/(series+".json"))
        for row in rows:
            for guard in row["excluded"]:
                pattern=f"t4-host-{series}-{row['order']}-{row['arm']}-{row['mode']}-*"
                (trial,)=[p for p in base.glob(pattern) if (p/"guard.json").is_file() and read(p/"guard.json")["run_id"]==guard]
                samples=[json.loads(line) for line in (trial/"samples.jsonl").read_text().splitlines()]
                contested=[dict(utc=s["utc"],outside_cpu=s["foreign_cpu_pct_one_core"],limit=s["foreign_cpu_limit_one_core"],
                                holds=bool(s["active_holds"]),foreign_heavy=bool(s["foreign_heavy"]))
                           for s in samples if s["active_holds"] or s["foreign_heavy"] or s["foreign_cpu_pct_one_core"]>s["foreign_cpu_limit_one_core"]]
                assert contested and read(trial/"guard.json")["exit"]!=0
                checks=[read(trial/mode/"check.json") for mode in ("reference","instrumented")]
                assert all(v["status"]=="checked" for group in checks for v in group)
                excluded.append(dict(series=series,order=row["order"],guard=guard,replacement=row["guard"],samples=len(samples),
                                     checked=sum(map(len,checks)),contested=contested,guard_sha256=sha(trial/"guard.json")))
    return dict(plan_sha256=sha(plan),sources=read(probe/"sources.json"),builds=choices,excluded=excluded)
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--probe",type=Path,help="staged probe directory (default: WORK/probe)")
    ap.add_argument("--plan",type=Path,default=Path(__file__).resolve().parents[1]/"PLAN.md")
    a=ap.parse_args()
    a.out.write_text(json.dumps(summarize(a.work,a.probe or a.work/"probe",a.plan),indent=2)+"\n")
