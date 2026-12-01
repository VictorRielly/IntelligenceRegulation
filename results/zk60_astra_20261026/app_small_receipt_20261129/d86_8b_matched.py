"""Source-only preparation and measurement driver for the matched T128 8B experiment."""
import argparse
from concurrent.futures import Future
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import d86_8b_workload as w
from d86_inference import file_id, save, shared_clock
from d86_8b_workload import need, read, digest

CLOCK_FIELDS=('amortized','steady')
SHA=re.compile('[0-9a-f]{64}')

def start_event(row, role, pins):
    need(row.get('event')=='serve-start' and row['role']==role and row['block_profile']==w.BLOCK and
         row['run_profile']==pins['run_profile'] and row['trained_statement_identity']==pins['trained_statement_identity'] and
         row['token_profile_digest']==pins['token_profile_digest'] and row['export_profile_sha256']==w.PROFILE_SHA and
         row['endpoint']==w.ENDPOINT and row['endpoint_sha256']==pins['endpoint_sha256'] and row['protocol']=='D55',
         'trained D55 start and full token endpoints')
    if role=='prover':
        need(row['backend']=='Metal' and row['schedule']==w.SCHEDULE and
             all(type(row['schedule'][k]) is type(v) for k,v in w.SCHEDULE.items()) and row['witness_source']=='fresh from request token IDs',
             'resident Metal, calibrated schedule and fresh witness construction')
    else:
        need(row['backend']=='CPU' and row['min_bits']>=95,'independent CPU guest')

def arm_slot(role):
    expected_class='cpu' if role=='guest' else 'gpu'
    jobs=json.loads(subprocess.check_output([sys.executable,w.REPO/'scripts/zk60_resource_guard.py','status','--json']))
    heavy=[j for j in jobs['live_guarded_jobs'] if j['class'] in ('cpu','gpu','build')]
    run_id=os.environ.get('ZK60_GUARD_RUN_ID')
    need(run_id and not jobs['heavy_lock_free'] and len(heavy)==1 and heavy[0]['run_id']==run_id and
         heavy[0]['class']==expected_class and heavy[0]['label']=='astra-b6b-d86-8b-'+role,'actual exclusive resource guard')
    if role=='raw':
        names=subprocess.check_output(['/bin/ps','-axo','comm='],text=True).splitlines()
        need(not any(Path(s.strip()).name.startswith(('zk60_classify','zk60_token_io','d84_first_block_fixture','hashline-')) for s in names),
             'raw inference runs alone')
    return run_id

def checked_work(root):
    plan=read(root/'workload.json')
    need(plan==w.workload() and plan['sequence_sha256']=='76ab6e457e5b43450619e54dbb1adbadf6f99ad90825fe8c1f44a8813668bfff','frozen ordered T128 IDs')
    return plan

def send(server, request):
    future=Future()
    def received(event, _wall):
        future.set_result((shared_clock(),event))
    server.send(request,received)
    return future

def frame_set(directory, names):
    entries=sorted(p.name for p in directory.glob('segment-*.bin'))
    need(entries==names and all(not (directory/n).is_symlink() and (directory/n).stat().st_size>0 for n in entries),'canonical complete receipt files')
    h=hashlib.sha256()
    for name in entries:
        h.update(name.encode()+b'\0'+bytes.fromhex(digest(directory/name)))
    return h.hexdigest()

def pins_for(root, pin_sha):
    path=root/'adapter.json'
    need(SHA.fullmatch(pin_sha or '') and digest(path)==pin_sha,'reviewed native adapter manifest digest')
    p=read(path)
    need(p['block_profile']==w.BLOCK and p['schedule']==w.SCHEDULE and p['endpoint']==w.ENDPOINT and
         p['source_export_sha256']==w.PROFILE_SHA and p['endpoint_sha256']==w.admission()['endpoint_sha256'],
         'adapter admits only the frozen trained endpoint and schedule')
    need(all(SHA.fullmatch(p[k]) for k in ('trained_statement_identity','token_profile_digest','native_source_sha256')) and
         p['run_profile'] and p['protocol']=='D55' and p['max_receipt_bytes']>0,'qualified adapter and profile')
    names=p['segment_names']
    need(len(names)>=34 and names==[f'segment-{i:03d}.bin' for i in range(len(names))],'all trained stages in canonical segments')
    need(p['prover']['sha256']!=p['guest']['sha256'],'distinct independently built binaries')
    for role in ('prover','guest'):
        exe=Path(p[role]['path']).resolve(strict=True)
        need(digest(exe)==p[role]['sha256'] and ('Metal.framework' in subprocess.check_output(['otool','-L',exe],text=True))==(role=='prover'),'actual executable pin and backend')
    return p

def raw_worker(root):
    from importlib.metadata import version
    import mlx.core as mx
    from mlx_lm.utils import load_model
    arm_slot('raw')
    plan=read(root/'workload.json')
    need(mx.metal.is_available(),'Metal for original BF16')
    mx.set_default_device(mx.gpu)
    mx.reset_peak_memory()
    model,cfg=load_model(w.CHECKPOINT,lazy=False,strict=True)
    need(len(model.model.layers)==32 and cfg['model_type']=='llama' and not cfg['tie_word_embeddings'] and
         all(t.dtype==mx.bfloat16 for t in (model.model.embed_tokens.weight,model.lm_head.weight,model.model.layers[0].mlp.up_proj.weight)) and
         tuple(model.lm_head.weight.shape)==(128256,4096),'complete BF16 model and trained untied head')
    clock=[]
    tokens=[]
    for offset in range(0,54,6):
        begin=shared_clock()
        group=[plan['prompts'][i] for i in plan['request_order'][offset:offset+6]]
        hidden=model.model(mx.array(group,dtype=mx.int32))
        need(hidden.shape==(6,128,4096),'32 layers over all T128 positions')
        logits=model.lm_head(hidden[:,-1,:])
        need(logits.shape==(6,128256),'full-vocabulary output at row 127')
        values=mx.argmax(logits,axis=-1).tolist()
        clock.append(dict(first=offset,start=begin,end=shared_clock()))
        tokens.extend(values)
    save(root/'raw-output.json',dict(sequence_sha256=plan['sequence_sha256'],batches=clock,next_tokens=tokens,
         peak_mlx_mib=mx.get_peak_memory()/2**20,mlx=version('mlx'),mlx_lm=version('mlx-lm')))

def activities(root, role, samples, ranges):
    save(root/(role+'-samples.json'),samples.rows)
    result={}
    for name,(begin,end,count) in ranges.items():
        item=samples.window(begin,end)
        item.update(start=begin,end=end,positions=count*128,positions_per_s=count*128/(end-begin))
        result[name]=item
    return result

def raw(root, pin_sha):
    from d65_stream import Activity
    plan=checked_work(root)
    guard=arm_slot('raw')
    files=sorted(w.CHECKPOINT.glob('model-*-of-*.safetensors'))
    states=[file_id(f) for f in files]
    with Activity(clock=shared_clock) as trace:
        start=shared_clock()
        env=dict(os.environ,HF_HUB_OFFLINE='1',TRANSFORMERS_OFFLINE='1')
        subprocess.run([w.MLX_PY,'-IB',__file__,'raw-worker',root,'--adapter-sha256',pin_sha],check=True,env=env)
    need(arm_slot('raw')==guard and states==[file_id(f) for f in files],'same isolated BF16 weights')
    source=read(w.RECOVERY/'evidence/source.json')['files']
    need(all(digest(f)==source[f.name]['sha256'] for f in files) and states==[file_id(f) for f in files],'original shard bytes checked after timing')
    r=read(root/'raw-output.json')
    b=r['batches']
    need([p['first'] for p in b]==list(range(0,54,6)) and all(p['start']<p['end'] for p in b) and
         all(i['end']<=j['start'] for i,j in zip(b,b[1:])) and r['sequence_sha256']==plan['sequence_sha256'],'actual nonoverlapping raw waves')
    windows=activities(root,'raw',trace,dict(amortized=(start,b[-1]['end'],54),steady=(b[1]['start'],b[-1]['end'],48)))
    save(root/'raw.json',dict(guard_id=guard,windows=windows,sequence_sha256=plan['sequence_sha256'],
         next_tokens=r['next_tokens'],samples_sha256=digest(root/'raw-samples.json')))

def event_rows(path):
    return [json.loads(line) for line in path.read_bytes().splitlines() if line.startswith(b'{')]

def run_service(root, role, pins):
    from d65_stream import Activity, bench, completed
    plan=checked_work(root)
    guard=arm_slot(role)
    prove=role=='prover'
    prior=None if prove else read(root/'prover.json')
    if prove:
        need(shutil.disk_usage(root).free>54*pins['max_receipt_bytes']+6_000_000_000,'space for all receipts pending CPU verification')
    export=Path(pins[role]['export'])
    need(digest(export/'profile.json')==w.PROFILE_SHA and
         not any(export.glob('seq_*')) and (prove or export.resolve()!=Path(pins['prover']['export']).resolve()),'separately supplied trained public export')
    exe=Path(pins[role]['path'])
    cmd=[exe,'serve' if prove else 'check-serve','--export',export,'--emb',export/'token_io','--head',export/'token_io',
         '--token-protocol','w16r2-d55-dev','--expect-statement',pins['trained_statement_identity'],
         '--expect-token-profile',pins['token_profile_digest']]
    env={k:v for k,v in os.environ.items() if not k.startswith(('HL_','DYLD_','A26_FIXED_'))}
    env.update(HL_GPU='1' if prove else '0',HL_GPU_REQUIRED='1' if prove else '0')
    if prove:
        cmd.extend(['--lanes','2','--fork-workers','6','--seal-pool','8','--witness-budget-gib','32'])
        env.update(HL_A35_BOUNDS_AHEAD='1',HL_METAL_FUSED_RS='1',HL_METAL_SPARSE_FOLD='1',HL_PB_ORACLE='0')
    else:
        cmd.extend(['--min-bits','95'])
    rows=[]
    log=root/(role+'-serve.log')
    # The prover, guest and MLX worker share Darwin’s POSIX monotonic clock.
    with Activity(clock=shared_clock) as trace:
        start=shared_clock()
        srv=bench.NativeServer(list(map(str,cmd)),log,env)
        try:
            need(srv.ready.wait(900) and srv.start,'native service started')
            start_event(srv.start,role,pins)
            for lo,hi in ((0,6),(6,54)) if prove else ((0,54),):
                arrival=shared_clock()
                todo=[]
                for i in range(lo,hi):
                    folder=root/f'q{i:03d}'
                    receipt=folder/'public/receipt'
                    owner=folder/'owner'
                    prompt=folder/'prompt.ids'
                    ids=plan['prompts'][i%8]
                    ident=f'{role}-{i}'
                    if prove:
                        (folder/'public').mkdir(parents=True,mode=0o700)
                        prompt.write_text(','.join(map(str,ids))+'\n')
                        prompt.chmod(0o600)
                    else:
                        need(prompt.read_text().split()==[','.join(map(str,ids))] and
                             not (receipt/'statement').exists(),'same ordered owner prompt and first CPU acceptance')
                    request=dict(id=ident,request_index=i,prompt_file=str(prompt),owner_dir=str(owner))
                    request['out' if prove else 'artifact']=str(receipt)
                    todo.append((i,ident,send(srv,request)))
                for i,ident,future in todo:
                    finish,e=completed(future,srv,'proved' if prove else 'checked',ident,timeout=7200)
                    need(e['request_index']==i and e['prompt_sha256']==plan['prompt_sha256'][i%8] and
                         e['trained_statement_identity']==pins['trained_statement_identity'],'native receipt links to its prompt and trained identity')
                    row=dict(index=i,arrival=arrival,done=finish,prompt_sha256=e['prompt_sha256'])
                    if prove:
                        need(e['trained_blocks']==32 and e['fresh_witness'] is True and e['frame_count']==len(pins['segment_names']) and e['lane'] in (0,1),'full fresh trained proof')
                        row['lane']=e['lane']
                    else:
                        need(e['published_by_this_guest'] is True and e['input_owner_checked'] is True and e['output_owner_checked'] is True and
                             e['frames_verified']==len(pins['segment_names']) and e['whole_run_floor_bits']>=95 and
                             type(e['next_token']) is int and 0<=e['next_token']<128256,'complete independent guest and both owners')
                        row['next_token']=e['next_token']
                    rows.append(row)
        finally:
            srv.close()
    terminal=event_rows(log)
    need(srv.p.returncode==0 and len(terminal)==56 and terminal[-1]['event']=='serve-end' and
         terminal[-1]['accepted']==terminal[-1]['requests']==54 and terminal[-1]['other']==0,'complete native response ledger')
    if prove:
        need({r['lane'] for r in rows}=={0,1},'both resident lanes produced proofs')
    end=max(r['done'] for r in rows)
    ranges=dict(amortized=(start,end,54))
    if prove:
        ranges['steady']=(rows[6]['arrival'],end,48)
    windows=activities(root,role,trace,ranges)
    for row in rows:
        receipt=root/f"q{row['index']:03d}"/'public/receipt'
        row['frame_set_sha256']=frame_set(receipt,pins['segment_names'])
        if prove:
            need(not (receipt/'statement').exists() and Path(str(receipt)+'.unverified-statement/statement.json').is_file(),'fresh unverified publication')
        else:
            st=read(receipt/'statement/statement.json')
            need(row['frame_set_sha256']==prior['rows'][row['index']]['frame_set_sha256'] and
                 st['trained_statement_identity']==pins['trained_statement_identity'] and st['block_profile']==w.BLOCK and
                 st['run_profile']==pins['run_profile'] and st['token_profile_digest']==pins['token_profile_digest'] and st['blocks']==32 and
                 st['export_profile_sha256']==w.PROFILE_SHA and st['tables']['V']==128256 and st['tables']['d']==4096 and
                 all(st['tables'][key]==pins['endpoint_sha256'][filename] for key,filename in (('embedding_int16_sha256','embedding_int16.bin'),('head_int8_perrow_sha256','head_int8_perrow.bin'),('head_mult12_sha256','head_mult12.bin'))) and
                 st['whole_run_floor_bits']>=95,'CPU-published trained statement and unchanged frame bytes')
            row['statement_sha256']=digest(receipt/'statement/statement.json')
    need(len({r['frame_set_sha256'] for r in rows})==54 and (prove or len({r['statement_sha256'] for r in rows})==54),'distinct complete receipts')
    save(root/(role+'.json'),dict(guard_id=guard,windows=windows,rows=rows,sequence_sha256=plan['sequence_sha256'],
         binary_sha256=digest(exe),native_log_sha256=digest(log),samples_sha256=digest(root/(role+'-samples.json'))))

def collect(root, pins):
    plan=checked_work(root)
    result={}
    guards={}
    for role in ('raw','prover','guest'):
        a=read(root/(role+'.json'))
        path=root/f'd86-8b-{role}.guard.json'
        g=read(path)
        need(g['label']=='astra-b6b-d86-8b-'+role and g['class']==('cpu' if role=='guest' else 'gpu') and
             g['run_id']==a['guard_id'] and g['exit']==g['child_rc']==0 and g['guard_killed'] is None and
             not any(g.get(k) for k in ('refused','guard_error','gpu_drain_failed','gpu_telemetry_lost')) and
             a['sequence_sha256']==plan['sequence_sha256'] and a['samples_sha256']==digest(root/(role+'-samples.json')),'successful measured guard')
        if role!='raw':
            need(a['binary_sha256']==pins[role]['sha256'] and a['native_log_sha256']==digest(root/(role+'-serve.log')),'actual native executable and log')
        for key,v in a['windows'].items():
            need(v['positions']==(6144 if key=='steady' else 6912) and abs((v['end']-v['start'])-v['seconds'])<.001 and
                 abs(v['positions']/v['seconds']-v['positions_per_s'])<.00001 and
                 0<=v['device_gpu_busy_fraction']<=1 and v['peak_sampled_gpu_mib']>0,'complete sampled window')
        result[role]=a
        end=datetime.fromisoformat(g['ts_end'].replace('Z','+00:00')).timestamp()
        guards[role]=dict(run_id=g['run_id'],start=end-g['child_wall_seconds'],end=end,peak_rss_gib=g['peak_rss_gib'],peak_gpu_mib=g['peak_vram_mib'])
    need(guards['raw']['end']<=guards['prover']['start']+1 and guards['prover']['end']<=guards['guest']['start']+1 and
         len({g['run_id'] for g in guards.values()})==3,'separate guards and CPU checks after all proofs')
    raw_answers=result['raw']['next_tokens']
    guest_answers=[r['next_token'] for r in result['guest']['rows']]
    need(result['guest']['windows']['amortized']['start']>=result['prover']['windows']['amortized']['end'] and
         result['prover']['windows']['steady']['end']==max(r['done'] for r in result['prover']['rows']) and
         result['prover']['windows']['steady']['start']==result['prover']['rows'][6]['arrival'], 'ordered actual primary and verification clocks')
    need(len(raw_answers)==len(guest_answers)==54 and all(type(t) is int and 0<=t<128256 for t in raw_answers+guest_answers),'54 independently retrieved full-head decisions per implementation')
    score=w.classify(result['raw']['windows']['steady']['positions_per_s'],result['prover']['windows']['steady']['positions_per_s'])
    score.update(cold_factor=result['raw']['windows']['amortized']['positions_per_s']/result['prover']['windows']['amortized']['positions_per_s'],
                 through_last_check_factor=result['raw']['windows']['amortized']['positions_per_s']*(result['guest']['windows']['amortized']['end']-result['prover']['windows']['amortized']['start'])/6912,
                 source=w.admission(full=True),sequence_sha256=plan['sequence_sha256'],guard_resources=guards,
                 windows={k:v['windows'] for k,v in result.items()},verified_receipts=54,
                 mismatched_decision_indices=[i for i,(a,b) in enumerate(zip(raw_answers,guest_answers)) if a!=b])
    return score

def cli():
    policy=argparse.ArgumentParser(description=__doc__)
    policy.add_argument('stage',choices=('prepare','plan','raw','raw-worker','prover','guest','collect'))
    policy.add_argument('work',type=Path)
    policy.add_argument('--adapter-sha256')
    a=policy.parse_args()
    os.umask(0o077)
    root=a.work.resolve(strict=True)
    need(root.is_dir() and not root.is_relative_to(w.REPO) and root.stat().st_mode&0o077==0,'owner-only work directory')
    if a.stage=='prepare':
        need(not (root/'workload.json').exists(),'fresh benchmark workload')
        save(root/'inputs.json',w.admission())
        save(root/'workload.json',w.workload())
        print('Prepared the matched public T128 inputs.')
        return
    if a.stage=='raw-worker':
        pins_for(root, a.adapter_sha256)
        raw_worker(root)
        return
    pins=pins_for(root,a.adapter_sha256)
    checked_work(root)
    if a.stage=='plan':
        jobs={}
        for role,kind,need_gib,cap_gib in [('raw','gpu',24,48),('prover','gpu',100,160),('guest','cpu',24,64)]:
            jobs[role]=[sys.executable,'-IB',str(w.REPO/'scripts/zk60_resource_guard.py'),'run',
                        '--class',kind,'--label','astra-b6b-d86-8b-'+role,'--need-gib',str(need_gib),'--cap-gib',str(cap_gib),
                        '--max-secs','14400','--result-json',str(root/f'd86-8b-{role}.guard.json'),
                        '--log',str(root/f'd86-8b-{role}.log'),'--',sys.executable,'-IB',str(Path(__file__).resolve()),
                        role,str(root),'--adapter-sha256',a.adapter_sha256]
        print(json.dumps(jobs,indent=2))
    elif a.stage=='raw':
        raw(root,a.adapter_sha256)
    elif a.stage=='collect':
        result=collect(root,pins)
        save(root/'D86_MATCHED_8B_RESULT.json',result)
        print(json.dumps(result,indent=2))
    else:
        prerequisite='raw' if a.stage=='prover' else 'prover'
        g=read(root/f'd86-8b-{prerequisite}.guard.json')
        need(g['exit']==g['child_rc']==0 and not g['guard_killed'] and g['run_id']==read(root/(prerequisite+'.json'))['guard_id'],'terminal preceding arm')
        run_service(root,a.stage,pins)

if __name__=='__main__':
    cli()
