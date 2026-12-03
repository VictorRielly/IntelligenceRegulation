"""Reconcile first-fold timing, resource leases and independent proof readback."""
import json
from pathlib import Path
import re
from statistics import median
import sys

repo=Path.cwd()
t3b=repo/'results/zk60_astra_d101_target3b_20261203/reproduce'
sys.path.insert(0,str(t3b))
import read_bat
LEASE=re.compile(r'D101_T4_LEASE at=([0-9]+\.[0-9]+) wait_ns=(\d+) hold_ns=(\d+)')
PHASES={'first_fold_prove':1,'first_fold_backend_begin':1,'first_fold_backend_round':7,'first_fold_backend_apply':7,'first_fold_backend_finish':1}
def read(p):
    return json.loads(p.read_bytes())
def permits(logs):
    seen={}
    for p in logs:
        with p.open(errors='replace') as stream:
            for line in stream:
                if 'D101_T4_LEASE ' not in line:continue
                m=LEASE.search(line);assert m
                a,w,h=float(m[1]),int(m[2]),int(m[3])
                assert h>0 and seen.setdefault(a,(w,h))==(w,h)
    return sorted((a,w,h) for a,(w,h) in seen.items())
def times(leases,start,end,count):
    kept=[(w,h) for at,w,h in leases if start<=at<=end]
    assert len(kept)==count,(len(kept),count)
    return dict(sessions=count,wait_s=sum(w for w,h in kept)/1e9,hold_s=sum(h for w,h in kept)/1e9)
def serial(run,profile,variant):
    row=read_bat.summarize(run,profile,variant)
    guard=row['admission']['guard']
    activity=read(run/'activity.json')
    row['peak_rss_gib']=guard['peak_rss_gib']
    row['peak_gpu_gib']=max(guard['peak_vram_mib']/1024,max(v[3] for v in activity)/2**30)
    assert row['peak_rss_gib']<=64 and row['peak_gpu_gib']<=32
    n={'J':26,'J31':32,'W16R2':0}[profile]
    if profile=='J31':
        log=run/'serial.w2.tsv'
        lease=permits([run/'serial.log'])
        ev=read(run/'serial.events.json')
        bounds=[]
        for i in range(4):
            q={r['event']:r for r in ev if r.get('request')==i}
            bounds.append((q['prove_begin']['host_s'],q['prove_end']['host_s']))
    else:
        root=run/'instrumented'
        log=root/'prove.w2.tsv'
        lease=permits([*root.glob('prove.log*'),*root.glob('pass-*/prove.log')])
        bounds=[(e['start'],e['end']) for e in read(root/'prove.json')]
    assert len(lease)==n*4 and len(bounds)==4
    chunks=read_bat.blocks(log,'prove',n*4)
    folds=[]
    for i,(left,right) in enumerate(bounds):
        b=chunks[i*n:(i+1)*n]
        assert all(all(v[k][0]==c for k,c in PHASES.items()) for v in b)
        clocks={k+'_s':sum(v[k][1] for v in b)/1e9 for k in PHASES}
        assert clocks['first_fold_prove_s']>=sum(v for k,v in clocks.items() if k!='first_fold_prove_s')
        folds.append(dict(**clocks,permit=times(lease,left,right,n)))
    row['warmup_first_fold']=folds[0]
    for rep,fold in zip(row['sides']['prove']['repetitions'],folds[1:],strict=True):
        rep.update(fold)
    for k in PHASES:
        m=k+'_s';row['sides']['prove']['medians'][m]=median(f[m] for f in folds[1:])
    return row
def stream_leases(run):
    events=read(run/'stream.events.json')
    records=permits([run/'stream.log'])
    assert len(records)==8*32
    return {wave:times(records,r['start_host_s'],r['last_proof_host_s'],n*32) for wave,n in [('warm',2),('steady',6)]
            for r in events if r['event']=='wave_end' and r['wave']==wave}
