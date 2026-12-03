"""Measure the integration in both orders and fill missing GPU comparisons with complete pairs."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from compare_streams import compare


def load(path):
    return json.loads(path.read_bytes())


def sequence(driver, out, order, attempts):
    for index in range(1,4):
        trial=out.parent/(out.name+f"-{index}")
        proc=subprocess.run([sys.executable,"-B",Path(__file__).with_name("run_series.py"),
                             driver,trial,"--order",*order])
        accepted=list(sorted(trial.glob("d101-t2-*.json")))
        if proc.returncode==0:
            rows=[load(p) for p in accepted]
            assert [r["setting"] for r in rows]==list(order)
            for row in rows:
                row["sequence"]=trial.name
            return rows
        bad=[p for p in trial.glob("*/run.log") if "outside contention" in p.read_text(errors="replace").lower()]
        if not bad or index==3:
            proc.check_returncode()
        attempts.append(dict(sequence=trial.name,reason="outside contention",rejected=[p.parent.name for p in bad],
                        earlier_clean_rows=[dict(setting=r["setting"],guard_id=r["admission"]["guard"]["run_id"],
                            positions_per_second=r["windows"]["queue_to_last_proof"]["positions_per_second"])
                            for r in map(load,accepted)]))


def union(row):
    return row["windows"]["queue_to_last_proof"]["complete_gpu_union_s"]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver",type=Path)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    out=args.out.resolve()
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    attempts=[]
    groups=[]
    for label,order in (("forward",("off","a","ab")),("reverse",("ab","a","off"))):
        groups.append(sequence(args.driver,out/label,order,attempts))
    rows=groups[0]+groups[1]
    ids=[i for row in rows for i in row["receipt_ids"]]
    assert len(ids)==len(set(ids))==48
    comparisons={}
    extra=[]
    for base,candidate in (("off","a"),("off","ab"),("a","ab")):
        pair_rows=[r for r in rows if r["setting"] in (base,candidate)]
        comparison=compare(pair_rows)
        comparison["order"]=[r["setting"] for r in pair_rows]
        device=[]
        for direction,half in zip(("forward","reverse"),groups):
            pair=[r for r in half if r["setting"] in (base,candidate)]
            order=[r["setting"] for r in pair]
            for n in range(1,5):
                if all(union(r) is not None for r in pair):
                    break
                tag=f"gpu-{direction}-{base}-{candidate}-{n}"
                pair=sequence(args.driver,out/tag,order,attempts)
                extra.extend(pair)
            if not all(union(r) is not None for r in pair):
                raise RuntimeError(f"Missing primary Metal timestamps for {direction} {base}/{candidate} after paired repeats")
            device.append({r["setting"]:dict(guard_id=r["admission"]["guard"]["run_id"],sequence=r["sequence"],
                union_s=union(r),positions_per_second=r["windows"]["queue_to_last_proof"]["positions_per_second"])
                for r in pair})
        comparison["complete_device_pairs"]=device
        comparison["complete_device_union_change"]=sum(p[candidate]["union_s"] for p in device)/sum(p[base]["union_s"] for p in device)-1
        comparisons[base+"_vs_"+candidate]=comparison
    allids=[i for row in rows+extra for i in row["receipt_ids"]]
    assert len(allids)==len(set(allids))
    result=dict(primary=rows,device_only_repeats=extra,rejected_sequences=attempts,comparisons=comparisons)
    (out/"RESULT.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    main()
