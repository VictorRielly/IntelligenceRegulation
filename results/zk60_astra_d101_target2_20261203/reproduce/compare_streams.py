"""Summarize an off/on, on/off comparison using all four matched queue-to-last-proof windows."""
import argparse
import json
from pathlib import Path
from statistics import median

def compare(rows):
    assert len(rows) == 4
    receipt_ids = [i for row in rows for i in row["receipt_ids"]]
    assert len(receipt_ids) == len(set(receipt_ids)) == 32
    primary = [r["windows"]["queue_to_last_proof"] for r in rows]
    rates = [w["positions_per_second"] for w in primary]
    off = [rates[0], rates[3]]
    on = [rates[1], rates[2]]
    pairs = [on[i]/off[i]-1 for i in range(2)]
    pooled_gain = ((primary[0]["seconds"]+primary[3]["seconds"]) /
                   (primary[1]["seconds"]+primary[2]["seconds"]) - 1)
    spread = max((max(a)-min(a))/median(a) for a in (off,on))
    assert all(w["positions"] == 768 for w in primary)
    complete = all(w["complete_gpu_union_s"] is not None for w in primary)
    union_change = None
    if complete:
        unions = [w["complete_gpu_union_s"] for w in primary]
        union_change = (unions[1]+unions[2])/(unions[0]+unions[3])-1
    off_spread = (max(off)-min(off))/median(off)
    first_on, second_on = rows[1:3]
    rss = max(r["peak_rss_gib"] for r in (first_on,second_on))
    gpu = max(r["peak_gpu_gib"] for r in (first_on,second_on))
    return dict(order=["off","on","on","off"],proving_positions_per_second=rates,
                ordered_pair_gains=pairs,pooled_proving_gain=pooled_gain,
                max_relative_within_arm_spread=spread,baseline_relative_within_arm_spread=off_spread,
                on_range_above_off=min(on)>max(off),
                all_pairs_gain_at_least_five_percent=min(pairs)>=.05,
                clears_spread=min(on)>max(off) and pooled_gain>off_spread,
                reverse_order_confirms=min(pairs)>0, pooled_gain_at_least_five_percent=pooled_gain>=0.05,
                peak_on_rss_gib=rss,peak_on_gpu_gib=gpu,within_memory_limits=rss<=64 and gpu<=32,
                complete_primary_gpu_traces=complete,pooled_gpu_union_change=union_change)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows",type=Path,nargs=4,metavar="RUN_JSON")
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args()
    values=[json.loads(p.read_bytes()) for p in args.rows]
    args.out.write_text(json.dumps(compare(values),indent=2)+"\n")
if __name__=="__main__":
    main()
