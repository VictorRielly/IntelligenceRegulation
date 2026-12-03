"""Read the accepted D100-format windows for a pinned D101 revision."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import sys

AH = 'Block A/H opening and authentication'
profiles = ('W16R2','J','J31','stream')

def read(path):
    return json.loads(path.read_bytes())

def sha(path):
    with path.open('rb') as inp:
        return hashlib.file_digest(inp,'sha256').hexdigest()

def receipts_3b(root):
    records = {}
    for mode,n in [('reference',2),('instrumented',4)]:
        prove=read(root/mode/'prove.json')
        check=read(root/mode/'check.json')
        assert len(prove)==len(check)==n
        for i,(p,c) in enumerate(zip(prove,check)):
            assert p['index']==c['index']==i and p['status']=='proved' and c['status']=='checked'
            assert p['receipt_bytes']==c['receipt_bytes'] and p['frames']==c['frames']==28
        records[mode]=dict(verified=n,measured=n-1,frame_count=28,receipt_bytes=[p['receipt_bytes'] for p in prove],
                           reference_caller_wall_s={s:[row['wall_s'] for row in events[1:]] for s,events in [('prove',prove),('check',check)]} if mode=='reference' else None)
    return records

def receipts_j31(root):
    records={}
    for mode in ('reference','serial'):
        events=read(root/(mode+'.events.json'))
        proof={e['request']:e for e in events if e['event']=='proof_complete'}
        check={e['request']:e for e in events if e['event']=='check_end'}
        assert set(proof)==set(check)==set(range(4))
        assert len({e['receipt_id'] for e in check.values()})==4
        for i in proof:
            assert check[i]['accepted'] and check[i]['frames']==34
            assert (proof[i]['receipt_id'],proof[i]['bytes'])==(check[i]['receipt_id'],check[i]['bytes'])
        records[mode]=dict(verified=4,measured=3,frame_count=34,receipt_bytes=[check[i]['bytes'] for i in range(4)])
    return records

def summarize(arm,profile):
    from assemble import admission
    from account import three
    from read_j31 import serial,stream
    study=arm/'study'
    run=study/(study/(profile+'.window')).read_text().strip()
    record={'admission':admission(run)}
    if profile=='stream':
        details=stream(run)
        record['stream']={k:details[k] for k in ('profile','lanes','fork_workers','warm_verified','steady_verified',
            'unique_verified_receipts','logical_cpus','missing_device_timestamps','average_core_equivalents','windows','requests')}
        return record
    if profile=='J31':
        raw=serial(run)
        record['receipts']=receipts_j31(run)
    else:
        raw=three(run)
        record['receipts']=receipts_3b(run)
    record['opening']='separate legacy A and H' if profile=='W16R2' else 'compact A/H'
    record['sides']={}
    for side in ('prove','check'):
        data=raw[side]
        reps=[]
        for r in data['repetitions']:
            assert r['accepted'] in (True,'proved','checked')
            assert r['frames']==(34 if profile=='J31' else 28)
            assert r['invalid_device_intervals']==0
            aw,ac,_=r['phases'][AH]
            assert 0<aw<=r['wall_s'] and 0<ac<=r['process_cpu_s']
            reps.append(dict(ah_wall_s=aw,ah_cpu_core_s=ac,request_wall_s=r['wall_s'],request_cpu_core_s=r['process_cpu_s']))
        assert len(reps)==3
        record['sides'][side]=dict(repetitions=reps,medians={k:median(r[k] for r in reps) for k in reps[0]},
                                   reference_request_wall_s=data['reference_warm_wall_s'])
    return record

def excluded_windows(arm):
    excluded=[]
    for path in sorted((arm/'study').glob('*/guard.json')):
        guard=read(path)
        post_readback_failure=None
        if guard['exit']==0:
            events=path.parent/'stream.events.json'
            if not events.is_file():
                continue
            markers=[e for e in read(events) if e['event']=='gpu_window']
            if len(markers)==1 and markers[0]['missing_device_times']>0:
                rows=read(events)
                wave=next(e for e in rows if e['event']=='wave_end' and e['wave']=='steady')
                checks=[e for e in rows if e['event']=='check_end' and e['wave']=='steady']
                assert len(checks)==6 and all(e['accepted'] and e['frames']==34 for e in checks)
                seconds=wave['last_proof_host_s']-wave['start_host_s']
                post_readback_failure=dict(reason='Missing Metal timestamps in the steady proving interval',
                                           missing_device_timestamps=markers[0]['missing_device_times'],steady_verified=6,
                                           queue_to_last_proof_s=seconds,positions_per_second=768/seconds)
            else:
                continue
        samples=path.parent/'samples.jsonl'
        raw=[json.loads(line) for line in samples.read_text().splitlines()] if samples.is_file() else []
        contested=[]
        for i,item in enumerate(raw,1):
            if (item['foreign_heavy'] or item['active_holds']
                    or item['foreign_cpu_pct_one_core']>item['foreign_cpu_limit_one_core']):
                top=item['top_external_cpu'][0] if item['top_external_cpu'] else {}
                parents=top.get('ancestry') or [{}]
                contested.append(dict(sample=i,utc=item['utc'],outside_cpu_one_core_pct=item['foreign_cpu_pct_one_core'],
                       top_executable=top.get('executable'),top_cpu_one_core_pct=top.get('cpu_pct_one_core'),
                       top_parent_executable=parents[0].get('executable'),
                       foreign_heavy=[v['executable'] for v in item['foreign_heavy']],hold_count=len(item['active_holds'])))
        excluded.append(dict(run_id=guard['run_id'],label=guard['label'],exit=guard['exit'],samples=len(raw),
                             contested_samples=contested,post_readback_failure=post_readback_failure,
                             sample_sha256=sha(samples) if samples.is_file() else None))
    return excluded

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('arm',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('--profiles',nargs='+',choices=profiles,default=profiles)
    args=parser.parse_args()
    repo=Path(os.environ.get('D100_REPO',Path.cwd())).resolve()
    os.environ['D100_REPO']=str(repo)
    package=repo/'results/zk60_astra_d100_20261202/reproduce/runners'
    sys.path.insert(0,str(package))
    root=args.arm.resolve()
    from assemble import gdata
    runners={p.name:sha(p) for p in sorted(package.glob('*.py'))}
    assert runners=={name:sha(root/name) for name in runners}
    builds=[gdata(p) for p in sorted(root.glob('build-*/guard.json')) if read(p)['exit']==0]
    assert len({g['label'] for g in builds})==4
    record=dict(source=read(root/'source-manifest.json'),fixture=read(root/'fixture-pin.json'),runners=runners,builds=builds,excluded_windows=excluded_windows(root),
                classifier_binaries=read(root/'study/example-binaries.json'),
                j31_binaries={a:sha(Path((root/(a+'-test-bin')).read_text().strip())) for a in ('reference','instrumented')},
                windows={p:summarize(root,p) for p in args.profiles})
    args.out.write_text(json.dumps(record,indent=2)+'\n')
if __name__=='__main__':
    main()
