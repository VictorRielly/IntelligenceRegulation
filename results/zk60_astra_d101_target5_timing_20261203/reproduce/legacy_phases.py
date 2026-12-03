"""Partition the two legacy diagnostic wall changes at the exact median request in each arm."""
import argparse
import json
import math
import statistics
import sys
from pathlib import Path
from decide import ORDER, pair

def read(p):
    return json.loads(p.read_bytes())

def compare_labels(selected, field):
    names=sorted(set().union(*(r[field] for r in selected)))
    result={}
    for name in names:
        values=[r[field].get(name,[0.,0.,0.]) for r in selected]
        result[name]=dict(wall=pair([v[0] for v in values]),core=pair([v[1] for v in values]))
    return result

def analyze(stage,timing,side,raw):
    series=read(timing/"W16R2-results.json")
    chosen=[];requests=[]
    for i,(setting,r) in enumerate(zip(ORDER,series)):
        reps=raw[i][side]["repetitions"]
        index=sorted(range(len(reps)),key=lambda j:reps[j]["wall_s"])[1]
        v=reps[index]
        assert v["wall_s"]==r["sides"][side]["medians"]["request_wall_s"]
        chosen.append(v)
        requests.append(dict(order=i+1,setting=setting,guard=r["admission"]["guard"]["run_id"],selected_measured_index=index+1,
            wall_s=[k["wall_s"] for k in reps],caller_wall_s=[k["caller_wall_s"] for k in reps],
            process_core_s=[k["process_cpu_s"] for k in reps],bad_device_intervals=[k["invalid_device_intervals"] for k in reps],
            reference_wall_s=r["sides"][side]["reference_wall_median_s"]))
    total=pair([r["wall_s"] for r in chosen])
    groups=compare_labels(chosen,"phases")
    labels=compare_labels(chosen,"native_labels")
    for rows in (groups,labels):
        for i in range(2):
            assert math.isclose(sum(v["wall"]["saving_s"][i] for v in rows.values()),total["saving_s"][i],abs_tol=1e-5)
    return dict(requests=requests,diagnostic_whole=total,phase_groups=groups,native_labels=labels,
                all_repetitions_max_within_window_range_s=max(max(r["wall_s"])-min(r["wall_s"]) for r in requests))
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("stage","timing","output"):p.add_argument(k,type=Path)
    a=p.parse_args()
    sys.path.insert(0,str(Path.cwd()/"results/zk60_astra_d100_20261202/reproduce/runners"))
    from account import three
    raw=[]
    for i,s in enumerate(ORDER,1):
        rec=read(a.timing/f"W16R2-{i}-{s}-native.json")
        raw.append(three(a.stage/s/"study"/rec["run"]))
    result={side:analyze(a.stage,a.timing,side,raw) for side in ("prove","check")}
    a.output.write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    main()
