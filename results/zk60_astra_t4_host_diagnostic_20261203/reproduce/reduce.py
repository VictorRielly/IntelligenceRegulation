"""Apply the accepted crossover rules and retain the rank and spread of each stage and counter."""
import argparse
import json
from pathlib import Path
from statistics import median
import sys

REPO = Path.cwd()
sys.path.insert(0, str(REPO/"results/zk60_astra_d101_target3a_20261203/reproduce"))
from compare import paired

def comparison(values):
    values=list(values)
    pair=paired(values)
    return dict(control=pair["parent"],intervention=pair["candidate"],increase=[-v for v in pair["savings"]],
                spread=pair["max_within_setting_spread"],increases_both_outside_spread=pair["both_regress_beyond_spread"],
                decreases_both_outside_spread=pair["both_savings_exceed_spread"])

def compute(rows,series):
    assert len(rows)==4 and [r["order"] for r in rows]==[1,2,3,4]
    assert [r["mode"] for r in rows]==(["off","on","on","off"] if series=="cache" else ["off"]*4)
    expected=["candidate"]*4 if series=="cache" else ["parent","candidate","candidate","parent"]
    assert [r["arm"] for r in rows]==expected
    assert len({r["driver"]["binaries"]["instrumented-metal"] for r in rows})==(1 if series=="cache" else 2)
    assert all(r["verified"]==6 and len(r["measured"])==3 for r in rows)
    scopes={}
    for scope in ("all","a","h","first_block"):
        stages=rows[0]["measured"][0][scope]
        scopes[scope]={label:{metric:comparison(median(v[scope][label][metric] for v in r["measured"])
                                              for r in rows) for metric in item} for label,item in stages.items()}
    fresh=scopes["all"]["native"]["before_first_submit_s"]
    thresholds=[.22341,.25798]
    majority=fresh["increases_both_outside_spread"] and all(x>t for x,t in zip(fresh["increase"],thresholds))
    native={}
    for side in ("prove","check"):
        native[side]={k:comparison(r["native"][side]["medians"][k] for r in rows)
                      for k in ("request_wall_s","request_cpu_core_s","first_w2_wall_s")}
        native[side]["ordinary_reference_s"]=comparison(r["native"][side]["reference_wall_median_s"] for r in rows)
    cold=comparison(r["warmup"]["first_block"]["native"]["before_first_submit_s"] for r in rows)
    return dict(series=series,control="candidate-off" if series=="cache" else "parent",
                intervention="candidate-on" if series=="cache" else "candidate-off",
                guards=[r["guard"] for r in rows],accepted_receipts=sum(r["verified"] for r in rows),
                clean_samples=sum(r["admission"]["contention_samples"] for r in rows),
                candidate_minus_control=True,scopes=scopes,native=native,warmup_first_pair=cold,
                decision=dict(paired_presubmit_s=fresh,thresholds_s=thresholds,majority=majority))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path);p.add_argument("series",choices=("cache","build"));p.add_argument("output",type=Path)
    a=p.parse_args();data=compute(json.loads(a.input.read_bytes()),a.series)
    a.output.write_text(json.dumps(data,indent=2,allow_nan=False)+"\n")
    print(json.dumps(data["decision"],indent=2))
