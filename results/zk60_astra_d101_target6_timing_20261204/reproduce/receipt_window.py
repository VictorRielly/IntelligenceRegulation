"""Verify a finished timing window, persist its frame inventory, and release checked frames."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile

ORDER=('parent','candidate','candidate','parent')
TRAINED=('J','W16R2')
J31_NAMES=('d55-head.bin', *(f'd55-fork-{i:03}.bin' for i in range(32)), 'd55-tail.bin')
TRAINED_NAMES=tuple(f'segment-{i:03}.bin' for i in range(28))

def read(p):return json.loads(p.read_bytes())

def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def canonical(value):
    return json.dumps(value,sort_keys=True,separators=(',',':')).encode()

def persist(path, value):
    path.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent,delete=False) as f:
        f.write((json.dumps(value,indent=2)+'\n').encode())
        f.flush()
        os.fsync(f.fileno())
        temp=Path(f.name)
    os.replace(temp,path)
    fd=os.open(path.parent,os.O_RDONLY)
    try:os.fsync(fd)
    finally:os.close(fd)

def calculator(repo):
    p=repo/'results/zk60_device_commit_check/keyed_blake3_vectors.py'
    spec=importlib.util.spec_from_file_location('b3_spec',p)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.spec_hash_unkeyed(b'').hex()=='af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262'
    return mod.spec_hash_unkeyed

def receipt_id(frames,synthetic,b3):
    if synthetic:
        data=bytearray(b'D100 J31 public frame inventory v1')
        for f in frames:
            data.extend(f['bytes'].to_bytes(8,'little'))
            data.extend(f['sha256'].encode('ascii'))
        return b3(bytes(data)).hex()
    return hashlib.sha256(''.join(f['sha256'] for f in frames).encode('ascii')).hexdigest()

def events_by_request(events,name,count):
    rows=[e for e in events if e['event']==name]
    out={e['request']:e for e in rows}
    assert len(rows)==count and set(out)==set(range(count))
    return out

def receipts(run,row,profile):
    if profile in TRAINED:
        for mode,count in [('reference',2),('instrumented',10)]:
            a=read(run/mode/'prove.json')
            b=read(run/mode/'check.json')
            assert len(a)==len(b)==count
            for i,(proof,check) in enumerate(zip(a,b,strict=True)):
                assert proof['index']==check['index']==i and (proof['status'],check['status'])==('proved','checked')
                assert proof['frames']==check['frames']==28 and proof['receipt_bytes']==check['receipt_bytes']
                root=run/mode/f'pass-{i}'/'public/receipt'
                statement=root/'statement/statement.json'
                digest=sha(statement)
                assert digest==check['statement_sha256']==row['receipts'][mode]['statement_sha256']['check'][i]
                assert proof['statement_sha256']==row['receipts'][mode]['statement_sha256']['prove'][i]
                pub=read(statement)
                assert (pub['T'],pub['content_length_n'],pub['blocks'],pub['verdict'])==(128,52,26,'not-flagged')
                assert pub['whole_run_floor_bits']>=97
                yield root,TRAINED_NAMES,dict(arm=mode,request=i,bytes=check['receipt_bytes'],floor_bits=pub['whole_run_floor_bits'],
                                               verified_statement_sha256=digest)
        return
    assert profile in ('STREAM','J31')
    modes=[('stream',8)] if profile=='STREAM' else [('reference',4),('serial',10)]
    for mode,count in modes:
        rows=read(run/(mode+'.events.json'))
        config,=[e for e in rows if e['event']=='config']
        slots=2 if mode=='stream' else 1
        measured=9 if mode=='serial' else 3
        assert config['mode']==mode and config['slots']==slots and config['warm_per_slot']==1
        assert config['measured_per_slot']==measured and count==slots*(1+measured)
        made,checked,floors=[events_by_request(rows,event,count) for event in ('proof_complete','check_end','prove_end')]
        for i in range(count):
            p,c=made[i],checked[i]
            root=run/mode/f'q{i}'
            ident=(root/'receipt.id').read_text()
            assert c['accepted'] and c['frames']==34 and c['bytes']==p['bytes']
            assert c['slot']==i%slots and c['wave']==('warm' if i<slots else 'steady')
            assert ident==p['receipt_id']==c['receipt_id'] and floors[i]['floor_bits']>=97
            if profile=='STREAM':assert ident in row['receipt_ids']
            else:assert ident in row['receipts'][mode]['verified_inventory_ids']
            yield root/'frames',J31_NAMES,dict(arm=mode,request=i,bytes=c['bytes'],floor_bits=floors[i]['floor_bits'],
                                               native_receipt_id=ident,lane=c['slot'],wave=c['wave'])

def validate_frames(items,names,info,synthetic,b3):
    assert [f['file'] for f in items]==list(names)
    assert all(len(bytes.fromhex(f['sha256']))==32 and f['bytes']>0 for f in items)
    assert sum(f['bytes'] for f in items)==info['bytes']
    ident=receipt_id(items,synthetic,b3)
    if synthetic:assert ident==info['native_receipt_id']
    return ident

def stamp(path):
    assert path.resolve(strict=True)==path and path.is_file()
    s=path.stat()
    return s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns

def release_excluded(repo,run,profile,side,index,revision,folder,release=True):
    run=run.resolve(strict=True)
    g=read(run/'guard.json')
    assert g['exit']==1 and 'outside contention' in (run/'run.log').read_text(errors='replace').lower()
    samples=[json.loads(line) for line in (run/'samples.jsonl').open()]
    bad=[s for s in samples if s['active_holds'] or s['foreign_heavy'] or s['foreign_cpu_pct_one_core']>s['foreign_cpu_limit_one_core']]
    assert bad
    row=dict(setting=side,order=index,revision=revision,admission=dict(guard={'run_id':g['run_id']},contested_samples=len(bad)),receipts={})
    if profile in TRAINED:
        for mode in ('reference','instrumented'):
            row['receipts'][mode]=dict(statement_sha256={s:[r['statement_sha256'] for r in read(run/mode/(s+'.json'))] for s in ('prove','check')})
    else:
        for mode in (('stream',) if profile=='STREAM' else ('reference','serial')):
            ids=[r['receipt_id'] for r in read(run/(mode+'.events.json')) if r['event']=='check_end']
            if mode=='stream':row['receipt_ids']=ids
            else:row['receipts'][mode]=dict(verified_inventory_ids=ids)
    return window(repo,run,row,profile,folder,release=release,excluded=True)

def window(repo,run,row,profile,folder,release=False,excluded=False):
    run=run.resolve(strict=True)
    side,index=row['setting'],row['order']
    assert 1<=index<=4 and ORDER[index-1]==side and profile in (*TRAINED,'J31','STREAM')
    guard=read(run/'guard.json')
    if release and not excluded:
        for prior in row.get('excluded',[]):
            if 'run' in prior:
                previous=run.parent/prior['run']
                assert previous.parent==run.parent and read(previous/'guard.json')['run_id']==prior['guard']
            else:
                previous,=[p for p in run.parent.glob(f't6-ordinary-stream-{index}-{side}-*') if (p/'guard.json').is_file() and read(p/'guard.json')['run_id']==prior['run_id']]
            release_excluded(repo,previous,profile,side,index,row['revision'],folder)
    assert guard['exit']==(1 if excluded else 0) and guard['run_id']==row['admission']['guard']['run_id']
    assert (row['admission']['contested_samples']>0)==excluded
    assert not any(guard.get(k) for k in (
        'guard_killed','refused','guard_error','gpu_telemetry_lost','gpu_drain_failed','stragglers_killed','hard_killed'))
    activity=run/'activity.json'
    vram=max(guard['peak_vram_mib']/1024,max(s[3] for s in read(activity))/2**30)
    assert 0<vram<=32 and 0<guard['peak_rss_gib']<=64
    path=folder/f'{profile}-{index}-{side}.json'
    if excluded:path=folder/'excluded'/f"{profile}-{index}-{side}-{guard['run_id']}.json"
    b3=calculator(repo)
    specs=list(receipts(run,row,profile))
    common=dict(profile=profile,order=index,setting=side,revision=row['revision'],run_id=guard['run_id'],rss_gib=guard['peak_rss_gib'],
                gpu_gib=vram,guard_sha256=sha(run/'guard.json'),activity_sha256=sha(activity))
    if excluded:
        common.update(eligible_for_comparison=False,reason='outside contention',contested_samples=row['admission']['contested_samples'],samples_sha256=sha(run/'samples.jsonl'))
    existing=path.is_file()
    verified={}
    if existing:
        pack=read(path)
        body=pack['window']
        assert hashlib.sha256(canonical(body)).hexdigest()==pack['window_sha256']
        assert all(body[k]==v for k,v in common.items()) and len(body['receipts'])==len(specs)
    else:
        assert release, 'Expected a recorded window for replay'
        body=dict(**common,receipts=[])
    seen=set()
    for i,(root,names,info) in enumerate(specs):
        assert root.is_relative_to(run) and root==root.resolve(strict=True)
        physical=root.glob('segment-*.bin') if profile in TRAINED else root.iterdir()
        present={p.name for p in physical}
        if existing:
            assert present<=set(names)
            receipt=body['receipts'][i]
            assert all(receipt[k]==val for k,val in info.items())
            frames=receipt['frames']
        else:
            assert present==set(names)
            frames=[]
        for j,name in enumerate(names):
            f=root/name
            if name not in present:continue
            before=stamp(f)
            item=dict(file=name,bytes=before[2],sha256=sha(f))
            assert stamp(f)==before and f not in verified
            if existing:assert item==frames[j]
            else:frames.append(item)
            verified[f]=before
        ident=validate_frames(frames,names,info,profile not in TRAINED,b3)
        assert ident not in seen
        seen.add(ident)
        if existing:assert ident==receipt['receipt_id']
        else:body['receipts'].append(dict(**info,receipt_id=ident,frames=frames))
    if profile=='STREAM':
        assert len(seen)==8 and seen==set(row['receipt_ids'])
    if not existing:
        persist(path,dict(window=body,window_sha256=hashlib.sha256(canonical(body)).hexdigest()))
        assert read(path)['window']==body
    if release:
        # All files have been read, all native checks passed, and the complete manifest is durable.
        for f,s in verified.items():assert stamp(f)==s
        for f in verified:f.unlink()
        assert all(not f.exists() for f in verified)
        print(profile,index,side,'verified',len(seen),'receipts;',len(verified),'checked frame files released',flush=True)
    return body
