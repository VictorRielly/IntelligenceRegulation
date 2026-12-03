"""Compare order-matched native medians for the actual first-W2 performance gate."""
import argparse
import json
from pathlib import Path


def comparison(values):
    before=[values[0],values[3]]
    after=[values[1],values[2]]
    delta=[a-b for a,b in zip(before,after)]
    relative=[d/a if a else None for d,a in zip(delta,before)]
    spread=max(abs(before[0]-before[1]),abs(after[0]-after[1]))
    return dict(parent=before,candidate=after,paired_savings=delta,paired_reductions=relative,
                pooled_reduction=1-sum(after)/sum(before) if sum(before) else None,order_spread_seconds=spread,
                both_orders_exceed_spread=min(delta)>spread and max(after)<min(before),
                both_orders_gain_at_least_5pct=all(x is not None and x>=.05 for x in relative),
                regressions_beyond_spread=[d < -spread for d in delta])


def reduce(rows):
    assert [r["setting"] for r in rows]==["parent","candidate","candidate","parent"]
    ids=[r["admission"]["guard"]["run_id"] for r in rows]
    assert len(set(ids))==4
    m={}
    for side in ("prove","check"):
        output={}
        for k in ("first_w2_wall_s","later_bat_wall_s","bat_ntt_wall_s","opening_with_wire_s","request_wall_s","request_cpu_core_s"):
            if all(k in x["sides"][side]["medians"] for x in rows):
                output[k]=comparison([x["sides"][side]["medians"][k] for x in rows])
                output[k]["within_window_ranges"]=[max(v)-min(v) for v in
                    [[e[k] for e in x["sides"][side]["repetitions"]] for x in rows]]
        output["reference_request_wall_s"]=comparison([x["sides"][side]["reference_wall_median_s"] for x in rows])
        m[side]=output
    return dict(sides=m,guards=ids)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("output",type=Path)
    opts=p.parse_args()
    data={k:reduce(json.loads((opts.directory/(k+"-results.json")).read_bytes())) for k in ("J","J31","W16R2")}
    for name,result in data.items():
        result["opening_or_whole_regressions_outside_spread"] = {
            side: {key: metric["regressions_beyond_spread"] for key, metric in result["sides"][side].items()
                   if key in ("opening_with_wire_s", "request_wall_s", "reference_request_wall_s")}
            for side in ("prove", "check")}
        if name == "W16R2":
            continue
        focus=[result["sides"][side]["first_w2_wall_s"] for side in ("prove","check")]
        result["clears_first_w2_rule"]=all(v["both_orders_exceed_spread"] and v["both_orders_gain_at_least_5pct"] for v in focus)
    opts.output.write_text(json.dumps(data,indent=2)+"\n")
