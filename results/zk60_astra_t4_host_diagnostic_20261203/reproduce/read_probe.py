"""Reconcile observed host counters to the native phases and independent Metal queue stamps."""
import csv
import hashlib
import json
from pathlib import Path
import re
import sys

REPO = Path.cwd()
sys.path.insert(0, str(REPO/"results/zk60_astra_d101_target4_candidate_20261203/reproduce"))
from read_timings import serial
sys.path.insert(0, str(REPO/"results/zk60_astra_d100_20261202/reproduce/runners"))
from account import group, phases
sys.path.insert(0, str(REPO/"results/zk60_astra_d100_refresh_20261203/reproduce"))
from commit_attribution import clocks

LABELS = ("begin", "calibration", "source_setup_end", "packing_end", "masks_pads_end",
          "salt_draw_end", "output_reserve_start", "output_reserved", "output_zeroed", "session_start",
          "scratch_lock_start", "scratch_lock_acquired", "session_end", "upload_start", "upload_end", "encoding_end")
COUNTERS = ("wall_s","user_s","system_s","caller_s","minor_faults","major_faults","voluntary_switches","involuntary_switches")
UNITS = (1,1e-6,1e-6,1e-9,1,1,1,1)
DISPATCH = re.compile(r"ASTRA_T4_DISPATCH sessions=(\d+) rounds=(\d+) tiles=(\d+) entries=(\d+) declines=(\d+)")
def read(p):
    return json.loads(p.read_bytes())
def digest(path):
    with path.open("rb") as src:return hashlib.file_digest(src,"sha256").hexdigest()
def host_calls(p):
    lines = []
    with p.open() as src:
        for side,label,*values in csv.reader(src,delimiter="\t"):
            assert len(values)==len(COUNTERS)
            lines.append((side,label,[float(values[0]),*map(int,values[1:])]))
    assert len(lines)==4*52*len(LABELS),len(lines)
    calls = []
    for off in range(0,len(lines),len(LABELS)):
        block=lines[off:off+len(LABELS)]
        assert tuple(x[1] for x in block)==LABELS and len({x[0] for x in block})==1
        intervals = {}
        for (_,_,before),(_,key,after) in zip(block,block[1:]):
            diff={field:(b-a)*unit for field,a,b,unit in zip(COUNTERS,before,after,UNITS,strict=True)}
            assert all(x>=0 for x in diff.values()),(key,diff)
            intervals[key]=diff
        calls.append((block[0][0],block[0][2][0],block[-1][2][0],intervals))
    return calls
def sum_calls(calls):
    return {label:{key:sum(c[label][key] for c in calls) for key in calls[0][label]} for label in calls[0]}
def read_arm(run,mode,arm):
    baseline=serial(run,"J",arm)
    guard=baseline["admission"]["guard"]
    data=run/"instrumented"
    requests=read(data/"prove.json")
    guest=read(data/"check.json")
    assert len(requests)==len(guest)==4
    assert all(x["status"]=="proved" for x in requests)
    assert all(x["status"]=="checked" for x in guest)
    calls=host_calls(data/"commit.host.tsv")
    trace=sorted(data.glob("prove.device.*.tsv"))
    bufs=[]
    for f in trace:
        with f.open() as src:bufs.extend(csv.DictReader(src,delimiter="\t"))
    bufs.sort(key=lambda r:float(r["begin"]))
    phase_file=data/"prove.phases.tsv"
    src=sorted((p for p in phases(phase_file) if group(p)=="Block A/H commitment"),key=lambda p:p.a)
    assert len(src)==len(calls)
    stderr=data/"prove.log.err"
    dispatch=[tuple(map(int,m.groups())) for m in DISPATCH.finditer(stderr.read_text(errors="replace"))]
    assert len(dispatch)==104
    parsed=[]
    before_request=(0,0,0,0,0)
    for i,request in enumerate(requests):
        left,right=request["start"],request["end"]
        fold=[r for r in bufs if left<=float(r["begin"])<right and r["tag"]=="wide_first_fold"]
        assert len(fold)==208
        active=mode=="on"
        current=dispatch[(i+1)*26-1]
        delta=tuple(b-a for a,b in zip(before_request,current))
        assert delta[:4]==((26,182,3762304,93184) if active else (0,0,0,0)),delta
        if active:assert delta[4]==0
        if arm=="candidate" and not active:assert delta[4]==26
        before_request=current
        sums=[]
        for j in range(52):
            p=src[52*i+j]
            side,begin,end,intervals=calls[52*i+j]
            assert left<=p.a<=begin<=end<=p.b<=right
            assert side==("A" if j%2==0 else "H") and p.label.startswith(side+":")
            wide=[r for r in bufs if p.a<=float(r["begin"])<p.b]
            stats=clocks(p,wide)
            assert stats["missing"]==0
            submit=float(wide[0]["committed"])
            prefix=begin-p.a
            tail=submit-end
            assert min(prefix,tail)>=0
            assert abs(stats["before_first_submit_s"]-prefix-tail-sum(s["wall_s"] for s in intervals.values()))<1e-4
            if j<2:assert p.b<float(fold[0]["begin"])
            sums.append({**intervals,"native":stats,"unobserved":{"before_entry_s":prefix,"after_last_stamp_s":tail}})
        parsed.append(dict(first_block=sum_calls(sums[:2]),all=sum_calls(sums),a=sum_calls(sums[::2]),
                           h=sum_calls(sums[1::2]),dispatch=delta,observed_first_fold_commands=len(fold)))
    verified=sum(r["verified"] for r in baseline["receipts"].values())
    assert verified==6
    return dict(guard=guard["run_id"],verified=verified,admission=baseline["admission"],native=baseline["sides"],
                receipts=baseline["receipts"],peak_rss_gib=baseline["peak_rss_gib"],peak_gpu_gib=baseline["peak_gpu_gib"],
                inputs={p.name:digest(p) for p in [phase_file,*trace,stderr,data/"commit.host.tsv",run/"guard.json"]},
                warmup=parsed[0],measured=parsed[1:])

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("run",type=Path);p.add_argument("mode",choices=("off","on"));p.add_argument("arm",choices=("candidate","parent"))
    a=p.parse_args()
    print(json.dumps(read_arm(a.run,a.mode,a.arm),indent=2))
