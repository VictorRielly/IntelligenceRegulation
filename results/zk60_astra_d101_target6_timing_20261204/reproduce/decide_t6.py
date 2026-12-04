"""Score the registered Target 6 serial-candidate crossover on completed ordinary and diagnostic windows."""
import argparse
import importlib.util
import json
from pathlib import Path
import sys

from salt_metrics import summary

PINS={'parent':'562f38edf5feae435aee15444c4d8f5e2327e394','candidate':'740bca7b50afe58554934ba5e15d376c2fa7befe'}
ORDER=['parent','candidate','candidate','parent']


def read(path):return json.loads(path.read_bytes())


def pair(values, floor=None):
    assert len(values)==4 and all(value>=0 for value in values)
    parent=[values[0],values[3]];candidate=[values[1],values[2]]
    gain=[p-c for p,c in zip(parent,candidate)]
    spread=max(abs(parent[1]-parent[0]),abs(candidate[1]-candidate[0]))
    score=[g>=-spread if floor is None else g>=floor and g>spread for g in gain]
    return dict(parent=parent,candidate=candidate,parent_minus_candidate=gain,within_side_spread=spread,
                required_gain_floor=floor,each_order_passes=score,passed=all(score))


def score(stage,timing,profile):
    windows=read(timing/(profile+'-results.json'))
    assert [r['setting'] for r in windows]==ORDER and [r['order'] for r in windows]==[1,2,3,4]
    assert all(r['revision']==PINS[r['setting']] and r['admission']['contested_samples']==0 for r in windows)
    guards=[r['admission']['guard']['run_id'] for r in windows];assert len(set(guards))==4
    clocks={};attribution={};salt=[];peaks=[]
    if profile=='STREAM':
        for metric in ('queue_to_last_proof','queue_through_last_check'):
            clocks[metric]=pair([r['windows'][metric]['seconds'] for r in windows])
        assert len({i for r in windows for i in r['receipt_ids']})==32
        for row in windows:
            slots=row['schedule']['slot_activity']
            assert row['schedule']['slots']==8 and slots['peak_active']<=8 and slots['peak_lanes']==2 and slots['acquisitions']==192
            peaks.append((row['peak_rss_gib'],row['peak_gpu_gib']))
    else:
        nblocks={'J':26,'J31':32,'W16R2':0}[profile]
        for row,side in zip(windows,ORDER):
            num=row['order']; run_name=read(timing/f'{profile}-{num}-{side}-native.json')['run']
            folder=stage/side/'study'/run_name
            log=folder/('serial.salt.tsv' if profile=='J31' else 'instrumented/prove.salt.tsv')
            salt.append(summary(log,nblocks))
            guard=read(folder/'guard.json');assert guard['exit']==0 and guard['run_id']==guards[num-1]
            peaks.append((guard['peak_rss_gib'],max(guard['peak_vram_mib']/1024,max(s[3] for s in read(folder/'activity.json'))/2**30)))
        if nblocks:
            for key in salt[0]['measured_median']:
                values=[record['measured_median'][key] for record in salt]
                if profile=='J' and key=='aggregate_wall_s':
                    clocks['aggregate_salt_draw_wall_s']=pair(values,1.)
                else:
                    attribution['salt_'+key]=pair(values)
        for role in ('prove','check'):
            clocks['ordinary_'+role+'_s']=pair([r['sides'][role]['reference_wall_median_s'] for r in windows],
                                               .5 if (profile,role)==('J','prove') else None)
            attribution['diagnostic_'+role+'_s']=pair([r['sides'][role]['medians']['request_wall_s'] for r in windows])
    for i,metric in enumerate(('peak_rss_gib','peak_gpu_gib')):
        values=[peak[i] for peak in peaks]
        assert max(values) <= (64,32)[i]
        clocks[metric]=pair(values)
    failed=[k for k,v in clocks.items() if not v['passed']]
    hold=[k for k,v in attribution.items() if k.startswith('diagnostic_') and not v['passed']]
    return dict(profile=profile,guards=guards,registered=clocks,attribution=attribution,salt_observations=salt,
                missed_lines=failed,diagnostic_regressions_for_attribution=hold)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stage',type=Path);p.add_argument('timing',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--profile',choices=('J','J31','W16R2','STREAM'));a=p.parse_args()
    profiles=[a.profile] if a.profile else ['J','J31','W16R2','STREAM']
    results={k:score(a.stage.resolve(),a.timing.resolve(),k) for k in profiles}
    a.output.write_text(json.dumps(dict(revisions=PINS,order=ORDER,profiles=results),indent=2)+'\n')
