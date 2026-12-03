"""Measure ordinary, activation, and allocation-only fixed-coin controls on authenticated binaries."""
import argparse
import json
from pathlib import Path
import re
import tempfile
import sys
from stage_pair import read, save, run, sha

PROFILES={'W16R2':('legacy',0),'/1':('v1',26),'/2':('v2',26),'J':('joint',26),'J31':('j31',32)}
MEM=re.compile(r'D101_T4_EQ_MEMORY a=(\d+) h=(\d+) width=(\d+) extent=(\d+) rounds=(\d+) cached_tiles=(\d+) buffers=tiles,partials,points,weights logical=(\[[^\]]+\]) allocated=(\[[^\]]+\])')

def sizes(root,variant,baseline):
    directory=root/'positive-controls'; inventory=read(directory/'ordered-frames.json')
    profiles={}
    for name,(tag,count) in PROFILES.items():
        rec=inventory[name]
        log,=[p for p in directory.glob(tag+'-*/native.log') if sha(p)==rec['native_log_sha256']]
        measured=[]
        other_shapes={}
        assert rec['honest_verified']
        ref=baseline[name]['blocks']
        for line in log.read_text().splitlines():
            if 'D101_T4_EQ_MEMORY ' not in line: continue
            m=MEM.search(line)
            assert m
            shape=tuple(map(int,m.groups()[:5]))
            selection={}
            if variant=='candidate':
                fields=re.fullmatch(r' entries=(\d+) plan_flatten_ns=(\d+)',line[m.end():])
                assert fields
                entries,elapsed=map(int,fields.groups())
                assert entries%256==0
                selection=dict(selected_suffix_groups=entries//256,table_entries=entries,table_bytes=entries*16,
                               plan_and_flatten_ns=elapsed)
            logical,physical=json.loads(m[7]),json.loads(m[8])
            assert len(logical)==len(physical)==4
            assert all(type(v) is int and v>=0 for v in logical+physical)
            if shape!=(36,40,2**20,128,7):
                assert int(m[6])==0
                key=','.join(map(str,shape))
                other_shapes[key]=other_shapes.get(key,0)+1
                continue
            src=ref[len(measured)]
            cached=src['bounded_planner']['cached_tiles'] if variant=='candidate' else 0
            assert int(m[6])==cached
            if variant=='candidate':
                assert selection['selected_suffix_groups']==src['bounded_planner']['selected_groups']==14
                assert selection['plan_and_flatten_ns']>0
            n=src['counts']['t4_tiles']
            expected_points=src['counts']['t4_eq_old_point_bytes'] if variant=='parent' else src['bounded_planner']['serialized_metadata_bytes']-src['fixed_descriptor_partial_weight_bytes']
            assert logical==[n*48,n*48,expected_points,76*16]
            measured.append(dict(cached_tiles=cached,buffer_lengths=logical,metal_allocated_sizes=physical,
                                  total_length=sum(logical),total_allocated=sum(physical),**selection))
        assert len(measured)==count
        profiles[name]=dict(calls=count,uncached_other_geometries=other_shapes,native_log_sha256=rec['native_log_sha256'],binary_sha256=rec['binary_sha256'],blocks=measured)
    return profiles

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=('build','compute'));p.add_argument('stage',type=Path)
    args=p.parse_args();w=args.stage.resolve();repo=Path.cwd();here=Path(__file__).resolve().parent
    shared=repo/'results/zk60_astra_d101_20261202/reproduce'
    sys.path.insert(0,str(repo/'results/zk60_astra_d100_20261202/reproduce/runners'))
    from assemble import gdata
    for tag in ('ordinary-parent','ordinary-candidate','activation','size-parent','size-candidate'):
        arm=w/tag;out=arm/'positive-controls';guard=out/(args.action+'.guard.json')
        if not guard.exists():
            run(shared/'positive_controls.py',args.action,arm)
        g=gdata(guard)
        for n in (3,8):
            b=read(out/f'bin-{n}.json')
            assert sha(Path(b['path']))==b['sha256']
        print(args.action,tag,g['run_id'],flush=True)
    if args.action=='build':return
    records=w/'evidence';records.mkdir(exist_ok=True)
    for l,r,title in [('ordinary-parent','ordinary-candidate','PARITY'),('ordinary-candidate','activation','ACTIVATION_PARITY'),
                      ('ordinary-parent','size-parent','PARENT_ALLOCATION_PARITY'),('ordinary-candidate','size-candidate','CANDIDATE_ALLOCATION_PARITY')]:
        run(shared/'check_controls.py',w/l,w/r,records/(title+'.json'))
    solver=here/'sol/check_first_fold_activation.py'
    assert sha(solver)=='bfd946eddf2e704765ccfca0dd7628876b20f3519aa420600e6af51fd3b8c786'
    with tempfile.TemporaryDirectory(dir=w) as td:
        temp=Path(td)/'ACTIVATION.json';run(solver,w/'activation',temp)
        active=read(temp)
    baseline=read(repo/'results/zk60_astra_d101_target4_20261203/CENSUS.json')
    for k,(_,n) in PROFILES.items():
        expected=sum(7*b['bounded_planner']['cached_tiles'] for b in baseline[k]['blocks'])
        assert active[k]['observed_eval_tiles']==expected==n*7*20672
    save(records/'ACTIVATION.json',active)
    allocation={v:sizes(w/('size-'+v),v,baseline) for v in ('parent','candidate')}
    save(records/'METAL_ALLOCATION.json',allocation)
    print('actual workgroups', {k:v['observed_eval_tiles'] for k,v in active.items()},flush=True)
    for v in allocation: print(v,allocation[v]['J']['blocks'][0],flush=True)
if __name__=='__main__':main()
