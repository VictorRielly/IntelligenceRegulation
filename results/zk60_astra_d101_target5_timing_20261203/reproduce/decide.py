"""Reconcile the registered Target 5 crossover lines using both matched orders."""
import argparse
import json
from pathlib import Path
from statistics import median

ORDER = ["parent", "candidate", "candidate", "parent"]
FOCUS = {"J": 0.12, "J31": 0.08}
PINS = {"parent": "44b706eaa627ef4f2d71204ba2c0c4729977b444",
        "candidate": "2ab2c4881becab0637ede793ba81742b671b447f"}
def load(path):
    return json.loads(path.read_bytes())

def pair(values):
    assert len(values) == 4 and all(v >= 0 for v in values)
    p = [values[0], values[3]]
    c = [values[1], values[2]]
    d = [a-b for a,b in zip(p,c)]
    spread = max(abs(p[1]-p[0]), abs(c[1]-c[0]))
    return dict(parent_s=p, candidate_s=c, saving_s=d, saving_fraction=[x/y if y else None for x,y in zip(d,p)],
                spread_s=spread, gain_exceeds_spread=[x > spread for x in d], regression_exceeds_spread=[x < -spread for x in d])

def useful(m, min_fraction=None, min_seconds=None):
    ok = m["gain_exceeds_spread"].copy()
    if min_fraction is not None:
        ok = [b and x is not None and x >= min_fraction for b,x in zip(ok,m["saving_fraction"])]
    if min_seconds is not None:
        ok = [b and x >= min_seconds for b,x in zip(ok,m["saving_s"])]
    return dict(minimum_fraction=min_fraction, minimum_seconds=min_seconds, orders_pass=ok, passed=all(ok))

def analyze(rows, profile):
    assert [r["setting"] for r in rows] == ORDER and [r["order"] for r in rows] == [1,2,3,4]
    guards = [r["admission"]["guard"]["run_id"] for r in rows]
    assert len(set(guards)) == 4 and all(r["revision"] == PINS[r["setting"]] for r in rows)
    assert all(r["admission"]["contested_samples"] == 0 for r in rows)
    ordinary = {}
    diagnostic = {}
    gains = {}
    if profile == "STREAM":
        for k in ("queue_to_last_proof", "queue_through_last_check"):
            ordinary[k] = pair([r["windows"][k]["seconds"] for r in rows])
        ids = [x for r in rows for x in r["receipt_ids"]]
        assert len(ids) == len(set(ids)) == 32
    else:
        for side in ("prove","check"):
            ds = [r["sides"][side] for r in rows]
            for v in ds:
                assert v["reference_wall_median_s"] == median(r["wall_s"] for r in v["reference_repetitions"])
            ordinary[side] = pair([v["reference_wall_median_s"] for v in ds])
            keys = ["request_wall_s"]
            if profile in FOCUS:
                keys += ["first_w2_wall_s", "opening_with_wire_s", "later_bat_wall_s", "bat_ntt_wall_s"]
            diagnostic[side] = {k: pair([v["medians"][k] for v in ds]) for k in keys}
            for v in ds:
                for k in keys:
                    assert v["medians"][k] == median(r[k] for r in v["repetitions"])
        if profile in FOCUS:
            gains["checker_first_w2"] = useful(diagnostic["check"]["first_w2_wall_s"], min_fraction=FOCUS[profile])
        if profile == "J":
            gains["ordinary_whole_check"] = useful(ordinary["check"], min_seconds=0.30)
    ordinary_regressions = [k for k,v in ordinary.items() if any(v["regression_exceeds_spread"])]
    contradictions = [f"{s}.{k}" for s,metrics in diagnostic.items() for k,v in metrics.items()
                      if k in ("first_w2_wall_s","opening_with_wire_s","request_wall_s") and any(v["regression_exceeds_spread"])]
    return dict(guards=guards, required_gains=gains, ordinary=ordinary, diagnostic=diagnostic,
                failed_gain_lines=[k for k,v in gains.items() if not v["passed"]],
                ordinary_regressions=ordinary_regressions, diagnostic_regressions_for_review=contradictions)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--profile",choices=("J","J31","W16R2","STREAM"))
    a=p.parse_args()
    profiles = [a.profile] if a.profile else ["J","J31","W16R2","STREAM"]
    rows = {k:analyze(load(a.directory/(k+"-results.json")),k) for k in profiles}
    guards=[g for r in rows.values() for g in r["guards"]]
    assert len(guards) == len(set(guards))
    data=dict(order=ORDER, revisions=PINS, profiles=rows, all_profiles_present=len(rows)==4,
              failed_gain_lines={k:r["failed_gain_lines"] for k,r in rows.items() if r["failed_gain_lines"]},
              ordinary_regressions={k:r["ordinary_regressions"] for k,r in rows.items() if r["ordinary_regressions"]},
              diagnostic_regressions_for_review={k:r["diagnostic_regressions_for_review"] for k,r in rows.items()
                                                 if r["diagnostic_regressions_for_review"]})
    a.output.write_text(json.dumps(data,indent=2)+"\n")
if __name__=="__main__":
    main()
