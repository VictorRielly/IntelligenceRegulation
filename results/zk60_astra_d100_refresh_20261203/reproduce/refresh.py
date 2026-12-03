"""Recompute D100 rankings on the retained production source from the recent matched native trials."""
import argparse
import csv
import re
from pathlib import Path
from statistics import median
import subprocess
import sys
from commit_attribution import read,write,repo,published,sha
from account import three,Busy
from read_j31 import serial
sys.path.insert(0,str(repo/'results/zk60_astra_d101_target2_20261203/reproduce'))
from schedule_trace import covered
sys.path.insert(0,str(repo/'results/zk60_astra_d101_target3b_20261203/reproduce'))
from read_bat import blocks

native='ops/zkp-mvp/gpu-metal'
crates=('hashline','zkp-core','wide','multiproof','private-block-kernel','private-block-kernel-shaped')
headline=repo/'results/zk60_astra_d101_headline_20261203'
def revision(pin,report):
    git=lambda *args:subprocess.check_output(['git',*args],text=True).strip()
    comparison=read(report/'SOURCE.json')
    parent=comparison['pins']['first_parent']
    trees={k:git('rev-parse',pin+':'+native+'/'+k) for k in crates}
    for k,v in trees.items():assert v==git('rev-parse',parent+':'+native+'/'+k)
    return dict(revision=git('rev-parse',pin+'^{commit}'),measured_reference=parent,crate_trees=trees,
        native_source_sha256=comparison['parent']['native']['native_sha256'],
        source_record_sha256=sha(report/'SOURCE.json'),headline_source_sha256=sha(headline/'SOURCE.json'))
def opening_scopes(root,name,side,record):
    count={'J':26,'J31':32}[name]
    path=root/'serial.w2.tsv' if name=='J31' else root/'instrumented'/(side+'.w2.tsv')
    assert sha(path)==record['subphase_tsv_sha256']
    scopes=blocks(path,'prove' if side=='prove' else 'verify',4*count)
    result=[]
    for rep in range(1,4):
        group=scopes[rep*count:(rep+1)*count]
        labels=sorted(set().union(*(set(b) for b in group)))
        times={k:sum(b.get(k,(0,0,0))[2] for b in group)/1e9 for k in labels}
        total=sum(b['ah_total'][1] for b in group)/1e9
        assert abs(sum(times.values())-total)<1e-8
        assert abs(record['repetitions'][rep-1]['opening_with_wire_s']-total)<1e-8
        result.append(dict(total=total,exclusive=times))
    return result

def serial_profile(w,name,report):
    rows=read(report/(name+'.json'))
    source=[];all_reps={k:[] for k in ('prove','check')};refs={k:[] for k in all_reps}
    for i in (0,3):
        row=rows[i];assert row['setting']=='parent'
        rec=read(w/'timing'/f'{name}-{i+1}-parent-native.json')
        root=w/'pinned/parent/study'/rec['run']
        admission=row['admission']
        assert rec['guard']==admission['guard']['run_id']==read(root/'guard.json')['run_id']
        for f in [root/'guard.json',*root.glob('**/*.phases.tsv'),*root.glob('**/*.device.*.tsv')]:
            assert sha(f)==admission['raw_data_sha256'][f.name]
        dat=(serial if name=='J31' else three)(root)
        by_side={}
        for side in all_reps:
            reps=dat[side]['repetitions']
            assert len(reps)==3 and all(r['accepted'] in ('checked','proved',True) for r in reps)
            assert median(r['wall_s'] for r in reps)==row['sides'][side]['medians']['request_wall_s']
            by_side[side]=[]
            opening=opening_scopes(root,name,side,row['sides'][side]) if name!='W16R2' else []
            for rep,r in enumerate(reps):
                for ix,k in enumerate(('wall_s','process_cpu_s','gpu_busy_s')):
                    assert abs(sum(v[ix] for v in r['phases'].values())-r[k])<.00001
                keep={k:r[k] for k in ('wall_s','process_cpu_s','gpu_busy_s','device_intervals','invalid_device_intervals','phases','receipt_bytes','frames')}
                if opening:keep['opening']=opening[rep]
                by_side[side].append(keep);all_reps[side].append(keep)
            refs[side].extend(r['wall_s'] for r in row['sides'][side]['reference_repetitions'])
        source.append(dict(guard=rec['guard'],clean_samples=admission['contention_samples'],verified_receipts=row['receipts'],measurements=by_side))
    summary={}
    for side,reps in all_reps.items():
        phases=sorted(set().union(*(r['phases'] for r in reps)))
        valid=[r for r in reps if not r['invalid_device_intervals']]
        assert len(reps)==6 and len(valid)>0
        phase={k:[median(r['phases'].get(k,[0,0,0])[i] for r in (valid if i==2 else reps)) for i in range(3)] for k in phases}
        summary[side]=dict(native_wall_s=median(r['wall_s'] for r in reps),cpu_core_s=median(r['process_cpu_s'] for r in reps),
            gpu_union_s=median(r['gpu_busy_s'] for r in valid),complete_gpu_reps=len(valid),measured_reps=len(reps),
            ordinary_wall_s=median(refs[side]),ordinary_reps=len(refs[side]),phase_medians=phase,
            ranking={k:[p for p in sorted(phases,key=lambda x:-phase[x][i]) if phase[p][i]>1e-7]
                     for i,k in enumerate(('wall','cpu','gpu'))})
        if name!='W16R2':
            opening=[r['opening'] for r in reps]
            labels=sorted(set().union(*(set(o['exclusive']) for o in opening)))
            ms={k:median(o['exclusive'].get(k,0) for o in opening) for k in labels}
            summary[side]['opening']=dict(total=median(o['total'] for o in opening),exclusive_s=ms,
                native_minus_wire_inclusive_s=median(r['phases']['Block A/H opening and authentication'][0]-r['opening']['total'] for r in reps),
                ranking=sorted(labels,key=lambda k:-ms[k]))
    return dict(runs=source,summary=summary)
def stream(w,report):
    rows=read(report/'STREAM.json');out=[]
    for i in (0,3):
        r=rows[i];assert r['setting']=='parent'
        owner,=[d for d in (w/'timing').glob(f't4-stream-{i+1}-parent-*') if read(d/'guard.json')['run_id']==r['admission']['guard']['run_id']]
        assert sha(owner/'guard.json')==r['admission']['raw_data_sha256']['guard.json']
        wave=next(v for v in read(owner/'stream.events.json') if v['event']=='wave_end' and v['wave']=='steady')
        lo,hi=wave['start_host_s'],wave['last_proof_host_s']
        files=list(owner.glob('stream.device.*.tsv'))
        busy=Busy(files)
        assert not any(a<=hi and b>=lo for a,b in busy.invalid)
        submitted=[]
        for f in files:
            assert sha(f)==r['admission']['raw_data_sha256'][f.name]
            with f.open() as inp:
                for v in csv.DictReader(inp,delimiter='\t'):
                    a=min(float(v['committed']),float(v['gpu_start']));b=float(v['gpu_end'])
                    if 0<a<b and a<hi and b>lo:submitted.append((max(lo,a),min(hi,b)))
        queue=covered(submitted);device=busy.inside(lo,hi);t=hi-lo
        assert 0<device<=queue<=t and abs(device-r['windows']['queue_to_last_proof']['complete_gpu_union_s'])<1e-6
        slots=r['schedule']
        out.append(dict(raw_events_sha256=sha(owner/'stream.events.json'),guard=r['admission']['guard']['run_id'],verified=r['verified'],clean_samples=r['admission']['contention_samples'],
            windows=r['windows'],schedule=slots,permit_totals=r['leases'],command_buffers=len(submitted),
            traced_gpu_execution_s=device,submitted_without_execution_s=queue-device,no_traced_submission_s=t-queue,
            receipt_ids=r['receipt_ids']))
    return out
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('pin');p.add_argument('out',type=Path)
    p.add_argument("--report",type=Path,default=published)
    a=p.parse_args()
    src=revision(a.pin,a.report)
    j=read(headline/'J.json');assert sha(headline/'J.json')=='6c88e5f4a7768d543a5dbd32a7cc1074dfb1c9eb3be0e7c1f8961e35068094ce'
    assert sha(headline/'J31.json')=='f9ebac6ffe0482b2925c116a4cb2b64a519b7a41f4943b378b13a7a5f55e43c4'
    content=[r['content_tokens'] for r in j['requests'][6:]]
    assert len(content)==48 and len(set(tuple(content[i:i+8]) for i in range(0,48,8)))==1
    policy_path=native+'/hashline/src/private_block/token_io/classify.rs'
    policy=subprocess.check_output(['git','show',src['revision']+':'+policy_path],text=True)
    def array_length(name):
        match=re.search(r'const '+name+r': \[u64; (\d+)\] = \[(.*?)\];',policy,re.S)
        length=len([word for word in match[2].split(',') if word.strip()])
        assert length==int(match[1])
        return length
    assert 'policy_shieldstral_category("shieldstral-1.0-3b-moderate-sexual/1", &QUERY_SEXUAL)' in policy
    category=policy.split('fn policy_shieldstral_category(',1)[1].split('pub(crate) fn',1)[0]
    assert 'CATEGORY_TEMPLATE_HEAD.iter().chain(query.iter()).chain(CATEGORY_TEMPLATE_TAIL.iter())' in category
    prefix=sum(array_length(k) for k in ('CATEGORY_TEMPLATE_HEAD','QUERY_SEXUAL','CATEGORY_TEMPLATE_TAIL'))
    suffix=len(re.search(r'suffix: vec!\[(.*?)\]',category)[1].split(','))
    assert (prefix,suffix)==(72,1) and len(content)*128==j['windows']['steady']['proved_positions']
    assert sum(content)==j['windows']['steady']['content_positions']
    rr=dict(source=src,serial={n:serial_profile(a.work,n,a.report) for n in ('W16R2','J','J31')},stream=stream(a.work,a.report),
        headline=dict(J=j['windows'],J31=read(headline/'J31.json')['windows']),trained_token_census=dict(
            sequence=content[:8],steady_requests=48,positions=48*128,content=sum(content),prefix=48*prefix,suffix=48*suffix,pad=48*(128-prefix-suffix)-sum(content),
            serial_request_content=52))
    write(a.out,rr)
    for n,v in rr['serial'].items():
        for side,s in v['summary'].items():
            print(n,side,*[round(s[k],3) for k in ('native_wall_s','cpu_core_s','gpu_union_s','ordinary_wall_s')],s['complete_gpu_reps'],[(p,round(s['phase_medians'][p][0],3)) for p in s['ranking']['wall'][:3]])
    for r in rr['stream']:print('stream',*[round(r[k],3) for k in ('traced_gpu_execution_s','submitted_without_execution_s','no_traced_submission_s')])
if __name__=='__main__':main()
