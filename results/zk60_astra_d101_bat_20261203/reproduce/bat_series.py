"""Read matched parent/candidate first-W2 timings in both run orders."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def compact(record):
    result = {}
    for side in ("prove","verify"):
        measured = record["requests"]["measured"][side]
        phases = {p["phase"]:p for p in measured["phases"]}
        assert phases["w2_bat_claim_terms"]["calls"]==32
        assert phases["later_bat_claim_terms"]["calls"]>=32
        result[side] = dict(w2_bat_claim_seconds=phases["w2_bat_claim_terms"]["exclusive_s"],
                            later_bat_claim_seconds=phases["later_bat_claim_terms"]["exclusive_s"],
                            opening_seconds=measured["total_with_wire_s"],
                            opening_core_seconds=measured["d100_cpu_core_s"],
                            native_window_seconds=measured["native_window_wall_s"])
    return result


def summarize(rows):
    ids = [r["receipt_id"] for row in rows for r in row["receipts"]]
    assert len(ids)==len(set(ids))==8
    deltas = {}
    for side in ("prove","verify"):
        deltas[side]={}
        for metric in rows[0]["measured"][side]:
            val = [r["measured"][side][metric] for r in rows]
            before,after = (val[0],val[3]), (val[1],val[2])
            avg = lambda x: sum(x)/len(x)
            delta=(avg(before)-avg(after))/avg(before)
            spread=max((max(x)-min(x))/avg(x) for x in (before,after))
            deltas[side][metric]=dict(parent=before,candidate=after,
                paired_reductions=[1-a/b for a,b in zip(after,before)],mean_reduction=delta,
                max_within_arm_spread=spread,clears_observed_spread=delta>spread and max(after)<min(before))
    return deltas


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("parent",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("out",type=Path)
    a=p.parse_args()
    here=Path(__file__).resolve().parent
    out=a.out.resolve()
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    rows=[]
    sources=[json.loads((arm/"source-evidence.json").read_bytes()) for arm in (a.parent,a.candidate)]
    assert sources[0]["patch_sha256"]==sources[1]["patch_sha256"]
    for i,(setting,arm) in enumerate((("parent",a.parent),("candidate",a.candidate),
                                     ("candidate",a.candidate),("parent",a.parent)),1):
        root=arm.resolve()
        binary=Path((root/"profile/instrumented-test-bin").read_text().strip()).resolve(strict=True)
        assert sha(binary)==(root/"binary.sha256").read_text().strip()
        tag=f"d101-bat-{i}-{setting}"
        trial=out/tag
        subprocess.run([sys.executable,"-B",here/"quiet_command.py","--out",trial,"--label",tag,"--",
                        sys.executable,"-B",root/"driver.py",trial],check=True)
        evidence=out/(tag+".json")
        subprocess.run([sys.executable,"-B",root/"readback.py",trial,evidence],check=True)
        record=json.loads(evidence.read_bytes())
        row=dict(setting=setting,guard_id=record["guard_id"], receipts=record["receipts"],
                 measured=compact(record),binary_sha256=record["binary_sha256"],readback_sha256=sha(evidence))
        rows.append(row)
    (out/"comparison.json").write_text(json.dumps(dict(rows=rows,deltas=summarize(rows)),indent=2)+"\n")

if __name__=="__main__":
    main()
