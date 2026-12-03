"""Partition native A/H wall time around the three synchronous Metal submissions per commitment."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
from statistics import median
import sys

repo=Path.cwd()
sys.path.insert(0,str(repo/'results/zk60_astra_d100_20261202/reproduce/runners'))
sys.path.insert(0,str(repo/'results/zk60_astra_d101_target3a_20261203/reproduce'))
from account import phases,group
from compare import paired

published=repo/"results/zk60_astra_d101_target4_candidate_20261203"

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def read(p):
    return json.loads(p.read_bytes())
def write(p,obj):
    p.write_text(json.dumps(obj,indent=2,allow_nan=False)+'\n')
def clocks(phase, buffers):
    rows=[(r['tag'],*(float(r[k]) for k in ('committed','gpu_start','gpu_end','done'))) for r in buffers]
    assert len(rows)==3 and all(r[0]=='wide_commit' for r in rows)
    before=rows[0][1]-phase.a
    between=sum(b[1]-a[4] for a,b in zip(rows,rows[1:]))
    after=phase.b-rows[-1][4]
    cb=sum(x[4]-x[1] for x in rows)
    wall=phase.b-phase.a
    assert min(before,between,after,cb)>=0 and abs(wall-(before+between+after+cb))<1e-6
    bad=sum(not (0<start<stop) for tag,submit,start,stop,done in rows)
    stats=dict(wall_s=wall,cpu_core_s=phase.d-phase.c,before_first_submit_s=before,
               between_submissions_s=between,after_last_completion_s=after,submit_through_callback_s=cb,
               host_outside_buffers_s=before+between+after,command_buffers=len(rows),missing=bad)
    if not bad:
        for tag,submit,start,stop,done in rows:
            assert submit-.00005<=start<=stop<=done+.00005,(submit,start,stop,done)
        stats.update(submit_to_gpu_s=sum(start-submit for _,submit,start,stop,done in rows),
                     gpu_execution_s=sum(stop-start for _,submit,start,stop,done in rows),
                     gpu_end_to_callback_s=sum(done-stop for _,submit,start,stop,done in rows))
    return stats
def total(scopes):
    return {k:sum(v[k] for v in scopes) for k in sorted(set.intersection(*(set(v) for v in scopes)))}
def profile(work,name,report):
    evidence=read(report/(name+".json"))
    variant_rows=[]
    n={'J':26,'J31':32}[name]
    for idx,side in enumerate(('parent','candidate','candidate','parent'),1):
        rec=read(work/'timing'/f'{name}-{idx}-{side}-native.json')
        trial=work/'pinned'/side/'study'/rec['run']
        if name=='J':
            p=trial/'instrumented'
            log=p/'prove.phases.tsv';trace='prove.device.*.tsv'
            bounds=[(r['start'],r['end']) for r in read(p/'prove.json')]
        else:
            p=trial;log=p/'serial.phases.tsv';trace='serial.device.*.tsv'
            events=read(p/'serial.events.json')
            bounds=[]
            for i in range(4):
                seen={r['event']:r['host_s'] for r in events if r.get('request')==i}
                bounds.append((seen['prove_begin'],seen['prove_end']))
        record=evidence[idx-1]
        assert record['setting']==side and record['admission']['guard']['run_id']==rec['guard']
        source_files=[trial/'guard.json',log,*sorted(p.glob(trace))]
        digests={f.name:sha(f) for f in source_files}
        assert all(record['admission']['raw_data_sha256'][k]==v for k,v in digests.items())
        allph=phases(log)
        entries=[]
        for f in p.glob(trace):
            with f.open() as src:
                entries.extend(csv.DictReader(src,delimiter='\t'))
        entries.sort(key=lambda x:float(x['begin']))
        reps=[]
        for left,right in bounds:
            aa=sorted((x for x in allph if left<=x.a<=x.b<=right and group(x)=='Block A/H commitment'),key=lambda x:x.a)
            assert len(aa)==2*n and all(x.label.startswith('A:' if i%2==0 else 'H:') for i,x in enumerate(aa))
            blocks=[]
            for phase in aa:
                buf=[r for r in entries if phase.a<=float(r['begin'])<phase.b]
                assert all(float(r['begin'])==float(r['committed']) and float(r['done'])<=phase.b for r in buf)
                blocks.append(clocks(phase,buf))
            first_fold=min(float(r['begin']) for r in entries if r['tag']=='wide_first_fold' and left<=float(r['begin'])<right)
            assert aa[1].b<first_fold
            reps.append(dict(total=total(blocks),a=total(blocks[::2]),h=total(blocks[1::2]),first_block=total(blocks[:2]),
                first_pair_precedes_first_fold=True,blocks=blocks))
        variant_rows.append(dict(guard=rec['guard'],setting=side,source_sha256=digests,warmup=reps[0],repetitions=reps[1:]))
    summary={}
    for scope in ('total','a','h','first_block'):
        keys=set.intersection(*(set(q[scope]) for r in variant_rows for q in r['repetitions']))
        summary[scope]={k:paired([median(q[scope][k] for q in r['repetitions']) for r in variant_rows]) for k in sorted(keys)}
    reference=read(report/'WHOLE_PROVE_PHASES.json')[name]['phases']['Block A/H commitment']
    for key in ('parent','candidate','savings'):
        assert all(abs(a-b)<1e-6 for a,b in zip(reference[key],summary['total']['wall_s'][key]))
    short=[]
    for r in variant_rows:
        # Preserve per-request and first-block readback without duplicating hundreds of like-shaped scopes.
        compact=lambda q:{k:v for k,v in q.items() if k!='blocks'}
        short.append(dict(guard=r['guard'],setting=r['setting'],source_sha256=r['source_sha256'],warmup=compact(r['warmup']),repetitions=[compact(q) for q in r['repetitions']]))
    for k in ('wall_s','cpu_core_s','before_first_submit_s','between_submissions_s','after_last_completion_s','submit_through_callback_s','gpu_execution_s','submit_to_gpu_s','gpu_end_to_callback_s'):
        if k in summary['total']:
            v=summary['total'][k];print(name,k,*[round(x*1000,2) for x in v['savings']],round(v['max_within_setting_spread']*1000,2))
    return dict(blocks=n,arms=short,summary=summary)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('work',type=Path);ap.add_argument('out',type=Path);ap.add_argument('--report',type=Path,default=published);a=ap.parse_args()
    write(a.out,{n:profile(a.work,n,a.report) for n in ('J','J31')})
