"""Rehearse both resident waves with fixture events and text files, without executing a native binary or model."""
import copy
import io
import json
from pathlib import Path
import sys
import tempfile
import threading
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import d86_8b_matched as run
import d86_8b_workload as w

def rehearse(root):
    import d65_stream as stream
    admitted=w.admission()
    workload=w.workload()
    run.save(root/'workload.json',workload)
    run.checked_work(root)
    pins=dict(run_profile='synthetic-rehearsal-only',trained_statement_identity='1'*64,token_profile_digest='2'*64,
              endpoint_sha256=admitted['endpoint_sha256'],segment_names=[f'segment-{i:03d}.bin' for i in range(34)],
              max_receipt_bytes=8192,protocol='D55')
    for role in ('prover','guest'):
        export=root/(role+'-export')
        export.mkdir()
        (export/'profile.json').symlink_to(w.EXPORT/'profile.json')
        identity=root/(role+'-inert-file')
        identity.write_text('Unexecutable synthetic '+role)
        pins[role]=dict(export=str(export),path=str(identity),sha256=w.digest(identity))
    starts={}
    for role in ('prover','guest'):
        starts[role]=dict(event='serve-start',role=role,block_profile=w.BLOCK,run_profile=pins['run_profile'],
                          trained_statement_identity=pins['trained_statement_identity'],token_profile_digest=pins['token_profile_digest'],
                          export_profile_sha256=w.PROFILE_SHA,endpoint=w.ENDPOINT,endpoint_sha256=pins['endpoint_sha256'],
                          protocol='D55',schedule=w.SCHEDULE,backend='Metal' if role=='prover' else 'CPU',
                          min_bits=97,witness_source='fresh from request token IDs')
    class Activity:
        def __init__(self,clock): self.rows=[]
        def __enter__(self): return self
        def __exit__(self,*args): pass
        def window(self,a,b):
            return dict(seconds=b-a,peak_sampled_gpu_mib=1,device_gpu_busy_fraction=0.5,host_cpu_busy_fraction=0.5)
    class Server:
        def __init__(self,argv,log_file,env):
            self.role='prover' if argv[1]=='serve' else 'guest'
            self.start=starts[self.role]
            self.ready=threading.Event()
            self.ready.set()
            self.ended=threading.Event()
            self.p=type('RehearsalProcess',(),{'returncode':0})()
            self.log=log_file.open('x')
            self.log.write(json.dumps(self.start)+'\n')
        def send(self,msg,cb):
            i=msg['request_index']
            ids=list(map(int,Path(msg['prompt_file']).read_text().strip().split(',')))
            event=dict(event='served',id=msg['id'],request_index=i,prompt_sha256=w.prompt_digest(ids),
                       trained_statement_identity=pins['trained_statement_identity'])
            directory=Path(msg.get('out') or msg['artifact'])
            if self.role=='prover':
                directory.mkdir()
                unverified=Path(str(directory)+'.unverified-statement')
                unverified.mkdir()
                (unverified/'statement.json').write_text(json.dumps({'synthetic_request':i}))
                for k,name in enumerate(pins['segment_names']):
                    (directory/name).write_text(f'SYNTHETIC {i} {k}')
                event.update(status='proved',trained_blocks=32,fresh_witness=True,frame_count=34,lane=i%2)
            else:
                statement=directory/'statement'
                statement.mkdir()
                h=pins['endpoint_sha256']
                st=dict(synthetic_request=i,block_profile=w.BLOCK,run_profile=pins['run_profile'],blocks=32,
                        whole_run_floor_bits=97,trained_statement_identity=pins['trained_statement_identity'],
                        token_profile_digest=pins['token_profile_digest'],export_profile_sha256=w.PROFILE_SHA,
                        tables=dict(V=128256,d=4096,embedding_int16_sha256=h['embedding_int16.bin'],
                        head_int8_perrow_sha256=h['head_int8_perrow.bin'],head_mult12_sha256=h['head_mult12.bin']))
                (statement/'statement.json').write_text(json.dumps(st))
                event.update(status='checked',published_by_this_guest=True,input_owner_checked=True,output_owner_checked=True,
                             frames_verified=34,whole_run_floor_bits=97,next_token=i%8)
            self.log.write(json.dumps(event)+'\n')
            cb(event,0)
        def close(self):
            self.log.write(json.dumps(dict(event='serve-end',accepted=54,requests=54,other=0))+'\n')
            self.log.close()
            self.ended.set()
    with patch.object(stream,'Activity',Activity),patch.object(stream.bench,'NativeServer',Server),patch.object(run,'arm_slot',lambda role:role):
        for role in ('prover','guest'):
            run.run_service(root,role,pins)
    primary=w.read(root/'prover.json')
    checked=w.read(root/'guest.json')
    w.need(len(primary['rows'])==len(checked['rows'])==54 and primary['windows']['steady']['positions']==6144 and
           primary['windows']['amortized']['positions']==6912 and primary['windows']['steady']['end']<checked['windows']['amortized']['start'],
           'two complete synthetic proof waves, distinct later guest')
    rejects=[]
    def rejected(label,fn):
        try:
            fn()
        except (ValueError,KeyError,FileNotFoundError):
            rejects.append(label)
        else:
            raise RuntimeError(f'negative control accepted: {label}')
    for key,val in [('block_profile','W16R3'),('protocol','serial'),('export_profile_sha256','legacy-v1'),
                    ('backend','CPU'),('witness_source','cached'),('trained_statement_identity','test weights'),
                    ('endpoint',dict(w.ENDPOINT,output_row=126)),('endpoint',dict(w.ENDPOINT,vocabulary=2)),
                    ('schedule',dict(w.SCHEDULE,prover_lanes=1)),('schedule',dict(w.SCHEDULE,fork_workers=1)),
                    ('endpoint_sha256',dict(pins['endpoint_sha256'],**{'head_int8_perrow.bin':'absent'}))]:
        row=dict(starts['prover'])
        row[key]=val
        rejected(key+'='+str(val),lambda:run.start_event(row,'prover',pins))
    rejected('GPU guest',lambda:run.start_event(dict(starts['guest'],backend='Metal'),'guest',pins))
    altered=copy.deepcopy(workload)
    altered['prompts'][0][2]+=1
    (root/'workload.json').write_text(json.dumps(altered))
    rejected('altered prompt',lambda:run.checked_work(root))
    rc=root/'q000/public/receipt'
    file=rc/pins['segment_names'][0]
    file.rename(file.with_suffix('.omitted'))
    rejected('missing proof segment',lambda:run.frame_set(rc,pins['segment_names']))
    rejected('unqualified adapter manifest',lambda:run.pins_for(root,'0'*64))
    for label,raw,proof,passed,direction in [('central',1558,38,True,False),('offsetting misses',2000,50,False,False),
            ('raw lower bound',1246,40,True,False),('raw upper bound',1870,40,True,False),('proof lower bound',1500,33.7,True,False),
            ('proof upper bound',1500,43.1,True,False),('factor lower bound',1249.9,43.1,True,False),
            ('factor upper bound',1887.2,33.7,False,False),('direction exact',2836,40,False,True),
            ('direction below',2835.999,40,False,False)]:
        score=w.classify(raw,proof)
        w.need(score['quantitative_pass']==passed and score['direction_refuted']==direction,label)
        if label=='factor upper bound': w.need(score['in_frozen_bands']['factor'],'inclusive 56 threshold')
    for bad in (0,-1,float('nan'),float('inf')):
        rejected('invalid rate '+str(bad),lambda:w.classify(bad,40))
    return dict(scope='Source and fixture-event rehearsal. No model load, native build, proof, benchmark rate or measured factor.',
                source=admitted,prediction_sha256=w.PREDICTION_SHA,matched_sequence_sha256=workload['sequence_sha256'],
                public_text_sha256=w.LICENSE_SHA,tokenizer_sha256=w.TOKENIZER_SHA,unique_prompts=8,warm=6,timed=48,
                endpoints=w.ENDPOINT,required_resident_schedule=w.SCHEDULE,simulated_request_and_check_pairs=54,
                simulated_distinct_frame_inventories=54,threshold_checks=10,rejected_controls=rejects,
                adapter_status='Native trained W16R2/D55 token adapter required; no executable qualified.',
                source_sha256={p.name:w.digest(p) for p in (Path(__file__).resolve(),Path(run.__file__),Path(w.__file__))})

if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='astra-d86-8b-rehearsal-') as directory:
        print(json.dumps(rehearse(Path(directory)),indent=2))
