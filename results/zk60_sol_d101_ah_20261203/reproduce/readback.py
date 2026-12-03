"""Audit and reduce a guarded D101 A/H subphase diagnostic."""
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path
import csv
import hashlib
import json
import os
import statistics
import sys

home=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve(strict=True)
report=Path(sys.argv[2])
repo=Path(os.environ.get('D100_REPO',Path.cwd())).resolve(strict=True)
package=repo/'results/zk60_astra_d100_20261202/reproduce/runners'
sys.path.insert(0,str(package))
from account import phases, Busy

def load(path): return json.loads(path.read_bytes())
def sha(path):
    with path.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def seconds(ns): return ns/1e9

guard=load(root/'guard.json')
assert guard['exit']==0 and not any(guard.get(k) for k in ('guard_killed','refused','guard_error','gpu_telemetry_lost','gpu_drain_failed','stragglers_killed','hard_killed'))
admissions=[json.loads(s) for s in (root/'admission.jsonl').read_text().splitlines()]
contention=[json.loads(s) for s in (root/'samples.jsonl').read_text().splitlines()]
sys.path.insert(0,str(repo/'results/zk60_astra_20261026/app_small_receipt_20261129'))
from admission import quiet, occupied
assert admissions and quiet(admissions[-1]) and contention and not any(map(occupied,contention))
gate=admissions[-1]
record={'source':load(home/'source-evidence.json'),'binary_sha256':(home/'binary.sha256').read_text().strip(),
        'guard_id':guard['run_id'],'quiet_samples':len(contention),'admission':{
            k:gate[k] for k in ('utc','idle_pct','gpu_busy_pct','throttled','foreign_cpu_limit_one_core')},
        'peak_outside_cpu_pct_one_core':max(s['foreign_cpu_pct_one_core'] for s in contention),
        'receipts':[],'requests':{}}
events=load(root/'serial.events.json')
ev={(e['request'],e['event']):e for e in events if e['event'] not in ('fork_core','fork_phase','wave_begin','wave_end')}
assert [e['request'] for e in events if e['event']=='check_end']==[0,1]
for idx in (0,1):
    p=ev[idx,'proof_complete'];c=ev[idx,'check_end']
    assert c['accepted'] and c['frames']==34 and p['bytes']==c['bytes'] and p['receipt_id']==c['receipt_id']
    record['receipts'].append({'request':idx,'wave':c['wave'],'frames':c['frames'],'bytes':c['bytes'],'receipt_id':c['receipt_id']})

with (root/'subphases.tsv').open() as f:
    rows=list(csv.DictReader(f,delimiter='\t'))
for row in rows:
    for field in ('ordinal','calls','inclusive_ns','exclusive_ns'): row[field]=int(row[field])
blocks=[(i,list(vs)) for i,vs in groupby(rows,key=lambda x:x['ordinal'])]
assert len(blocks)==128 and [i for i,_ in blocks]==list(range(128))
scopes=phases(root/'serial.phases.tsv')
files=sorted(root.glob('serial.device.*.tsv'))
assert files
busy=Busy(files)

for q,name in enumerate(('warmup','measured')):
    record['requests'][name]={}
    for s,side in enumerate(('prove','verify')):
        per=blocks[(2*q+s)*32:(2*q+s+1)*32]
        assert all(v['side']==side for _,group in per for v in group)
        wall=defaultdict(lambda:[0,0,0])
        worker=defaultdict(lambda:[0,0])
        per_block=[]
        for i,current in per:
            native=[v for v in current if v['kind']=='wall']
            keys={v['phase']:v for v in native}
            assert len(keys)==len(native)
            assert keys['ah_total']['calls']==1 and keys['tower_'+side]['calls']==1
            assert keys['wire_'+('encode' if side=='prove' else 'decode')]['calls']==1
            assert sum(v['exclusive_ns'] for v in native)==keys['ah_total']['inclusive_ns']
            assert all(v['exclusive_ns']<=v['inclusive_ns'] for v in native)
            for v in native:
                for j,f in enumerate(('calls','inclusive_ns','exclusive_ns')): wall[v['phase']][j]+=v[f]
            for v in current:
                if v['kind']=='worker':
                    k=(v['group'],v['phase'])
                    worker[k][0]+=v['calls']
                    worker[k][1]+=v['inclusive_ns']
            per_block.append({'sequential_block':len(per_block),'root_ns':keys['ah_total']['inclusive_ns'],
                 'exclusive_sum_ns':sum(v['exclusive_ns'] for v in native)})
        for walk,q_per_block in [('first_replay_walk',275),('later_replay_walk',258)]+([('base_replay_walk',120)] if side=='verify' else []):
            assert worker[walk,'folded_column_or_horner'][0]==32*q_per_block,(side,walk,worker)
            twice=2 if walk in ('first_replay_walk','base_replay_walk') else 1
            assert worker[walk,'column_leaf'][0]==worker[walk,'merkle_path'][0]==32*q_per_block*twice
        a,b=('prove_begin','prove_end') if side=='prove' else ('readback_end','check_end')
        lo,hi=ev[q,a]['host_s'],ev[q,b]['host_s']
        native=[r for r in scopes if r.family=='scope' and r.label=='compact A/H opening' and lo<=r.a<r.b<=hi]
        assert len(native)==32,(side,name,len(native))
        native.sort(key=lambda row:row.a)
        assert all(x.b<=y.a for x,y in zip(native,native[1:]))
        d100_wall=sum(r.b-r.a for r in native)
        tower_wall=seconds(wall['tower_'+side][1])
        assert abs(d100_wall-tower_wall)<0.01,(name,side,d100_wall,tower_wall)
        total=wall['ah_total'][1]
        assert sum(v[2] for v in wall.values())==total
        phase_rows=[dict(phase=k,calls=v[0],inclusive_s=seconds(v[1]),exclusive_s=seconds(v[2]),exclusive_fraction=v[2]/total)
                    for k,v in sorted(wall.items(),key=lambda item:-item[1][2])]
        invalid=sum(1 for a,b in busy.invalid if any(r.a<b and a<r.b for r in native))
        rounds=dict(d100_wall_s=d100_wall,d100_cpu_core_s=sum(r.d-r.c for r in native),tower_wall_s=tower_wall,
            total_with_wire_s=seconds(total),native_window_wall_s=hi-lo,
            traced_metal_busy_in_d100_scope_s=sum(busy.inside(r.a,r.b) for r in native),
            invalid_metal_intervals_touching_d100_scope=invalid,
            median_block_total_s=seconds(statistics.median(v['root_ns'] for v in per_block)),
            phases=phase_rows,worker_elapsed=[dict(walk=k[0],phase=k[1],calls=v[0],summed_worker_elapsed_s=seconds(v[1]))
                for k,v in sorted(worker.items())],blocks=per_block)
        record['requests'][name][side]=rounds
        if name=='measured':
            print(side,'tower',f'{tower_wall:.4f}','including wire',f'{seconds(total):.4f}','core-s',f'{rounds["d100_cpu_core_s"]:.3f}',
                  'traced device',f'{rounds["traced_metal_busy_in_d100_scope_s"]:.3f}', 'invalid',invalid)
            for row in phase_rows[:15]:
                print(' ',row['phase'],f'{row["exclusive_s"]:.4f}',f'{row["exclusive_fraction"]:.1%}')
record['trace_sha256']={p.name:sha(p) for p in [root/'subphases.tsv',root/'serial.events.json',root/'serial.phases.tsv',
         root/'guard.json',root/'samples.jsonl',root/'admission.jsonl',*files]}
report.write_text(json.dumps(record,indent=2)+'\n')
