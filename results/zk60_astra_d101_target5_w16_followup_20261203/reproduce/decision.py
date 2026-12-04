"""Apply the coordinator's two-order legacy attribution rule to native request medians."""
import argparse
import json
from pathlib import Path
from statistics import median

ORDER=("P","C","L","L","C","P")
def score(values):
    assert len(values)==6 and all(v>0 for v in values)
    p=[values[0],values[5]];c=[values[1],values[4]];l=[values[2],values[3]]
    spread=max(abs(p[0]-p[1]),abs(c[0]-c[1]))
    candidate=[x-y for x,y in zip(c,p)]
    layout=[x-y for x,y in zip(l,p)]
    clears=[d>spread and d>abs(ctrl) for d,ctrl in zip(candidate,layout)]
    return dict(parent_s=p,candidate_s=c,layout_s=l,candidate_minus_parent_s=candidate,layout_minus_parent_s=layout,
                max_parent_candidate_spread_s=spread,layout_within_side_spread_s=abs(l[0]-l[1]),
                candidate_exceeds_both_lines=clears,attributed_in_both_orders=all(clears))
def decide(rows):
    assert [r["setting"] for r in rows]==list(ORDER)
    assert len({r["admission"]["guard"]["run_id"] for r in rows})==6
    assert all(r["verified"]==10 and r["frames"]==280 for r in rows)
    statements=[s for r in rows for s in r["verified_statements"]]
    assert len(statements)==len(set(statements))==60
    outcomes={}
    for role in ("prove","check"):
        values=[r["sides"][role]["native_request_wall_s"] for r in rows]
        assert all(len(v)==9 for v in values)
        result=score([median(v) for v in values])
        result["within_window_range_s"]=[max(v)-min(v) for v in values]
        result["caller_clock_attribution_only"]=score([median(r["sides"][role]["caller_wall_s"]) for r in rows])
        outcomes[role]=result
    return dict(window_order=list(ORDER),roles=outcomes,
                roles_attributed_in_both_orders=[k for k,v in outcomes.items() if v["attributed_in_both_orders"]],
                verified_receipts=60,verified_frames=1680)
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("windows",type=Path);ap.add_argument("out",type=Path)
    a=ap.parse_args();a.out.write_text(json.dumps(decide(json.loads(a.windows.read_bytes())),indent=2)+"\n")
