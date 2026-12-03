"""Recover outer proof phase clocks to diagnose a whole-request change."""
from pathlib import Path
from statistics import median
import sys
from stage_pair import read,save
repo=Path.cwd()
sys.path.insert(0,str(repo/'results/zk60_astra_d101_target3a_20261203/reproduce'))
from compare import paired
sys.path.insert(0,str(repo/'results/zk60_astra_d100_20261202/reproduce/runners'))
from account import three
from read_j31 import serial

def phase_deltas(stage,output,profile):
    rows=read(output/(profile+'-results.json'))
    samples=[]
    for row in rows:
        label=f"{profile}-{row['order']}-{row['setting']}-native.json"
        meta=read(output/label)
        assert meta['guard']==row['admission']['guard']['run_id']
        trial=stage/row['setting']/'study'/meta['run']
        rr=(serial if profile=='J31' else three)(trial)['prove']['repetitions']
        assert len(rr)==3
        assert median(r['wall_s'] for r in rr)==row['sides']['prove']['medians']['request_wall_s']
        samples.append(rr)
    out={}
    for kind in ('phases','native_labels'):
        keys=sorted(set().union(*(s[kind] for group in samples for s in group)))
        out[kind]={k:paired([median(s[kind].get(k,[0.,0.,0.])[0] for s in group) for group in samples]) for k in keys}
    return out
if __name__=='__main__':
    stage,output=map(Path,sys.argv[1:3])
    out=phase_deltas(stage,output,sys.argv[3])
    save(output/(sys.argv[3]+'-phase-deltas.json'),out)
    for name,group in out.items():
        print(name)
        for k,v in sorted(group.items(),key=lambda x:x[1]['mean_saving'])[:5]:
            print(k,*[round(1000*s,2) for s in v['savings']],round(1000*v['max_within_setting_spread'],2))
