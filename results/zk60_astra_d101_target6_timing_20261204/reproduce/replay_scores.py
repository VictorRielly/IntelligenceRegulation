"""Recalculate the paired clocks from portable native window records and the original salt trace files."""
import argparse
import hashlib
import json
from pathlib import Path
from statistics import median
from salt_metrics import summary

ORDER=('parent','candidate','candidate','parent')
TOTALS={'J':(48,1344),'J31':(56,1904),'W16R2':(48,1344),'STREAM':(32,1088)}

def read(path):return json.loads(path.read_bytes())

def inventory(root,entry):
    path=root/'receipts'/entry['inventory']
    assert hashlib.sha256(path.read_bytes()).hexdigest()==entry['inventory_sha256']
    packed=read(path)
    body=packed['window']
    canonical=json.dumps(body,sort_keys=True,separators=(',',':')).encode()
    assert hashlib.sha256(canonical).hexdigest()==packed['window_sha256']
    assert len(body['receipts'])==entry['verified_receipts']
    if body['profile'] in ('J','W16R2'):
        for receipt in body['receipts']:
            frames=receipt['frames']
            assert [f['file'] for f in frames]==[f'segment-{i:03}.bin' for i in range(28)]
            assert all(len(bytes.fromhex(f['sha256']))==32 and f['bytes']>0 for f in frames)
            assert sum(f['bytes'] for f in frames)==receipt['bytes']
            assert hashlib.sha256(''.join(f['sha256'] for f in frames).encode()).hexdigest()==receipt['receipt_id']
    return body

def paired(values,floor=None):
    p=[values[0],values[3]]
    c=[values[1],values[2]]
    benefit=[a-b for a,b in zip(p,c)]
    spread=max(abs(p[0]-p[1]),abs(c[0]-c[1]))
    each=[v>=-spread if floor is None else v>=floor and v>spread for v in benefit]
    return dict(parent=p,candidate=c,parent_minus_candidate=benefit,within_side_spread=spread,
                required_gain_floor=floor,each_order_passes=each,passed=all(each))

def verify(root):
    report=read(root/'COMPARISON.json')
    comparison=report['profiles']
    audit=read(root/'AUDIT.json')
    assert set(comparison) in ({'J'},set(TOTALS)) and set(audit['profiles'])==set(comparison)
    assert report['order']==list(ORDER)
    unique=set()
    nframes=0
    excluded_guards=set()
    for tag in comparison:
        data=read(root/'windows'/(tag+'-results.json'))
        assert [r['setting'] for r in data]==list(ORDER)
        score=comparison[tag]
        guards=[r['admission']['guard']['run_id'] for r in data]
        assert guards==score['guards']
        assert len(set(guards))==4
        for row in data:
            assert row['revision']==report['revisions'][row['setting']] and row['admission']['contested_samples']==0
            excluded_guards.update(r.get('guard') or r['run_id'] for r in row.get('excluded',[]))
        caps=audit['profiles'][tag]
        assert [r['run_id'] for r in caps]==guards
        clocks={}
        for clock,field in [('peak_rss_gib','rss_gib'),('peak_gpu_gib','gpu_gib')]:
            clocks[clock]=paired([r[field] for r in caps])
        for cap,row in zip(caps,data,strict=True):
            body=inventory(root,cap)
            assert (cap['run_id'],tag,row['revision'])==(body['run_id'],body['profile'],body['revision'])
            for key in ('guard','activity'):
                assert body[key+'_sha256']==cap[key+'_sha256']==row['admission']['raw_data_sha256'][key+'.json']
            for r in body['receipts']:
                assert r['receipt_id'] not in unique and r['floor_bits']>=97 and sum(f['bytes'] for f in r['frames'])==r['bytes']
                if tag in ('J','W16R2'):
                    assert r['verified_statement_sha256']==row['receipts'][r['arm']]['statement_sha256']['check'][r['request']]
                unique.add(r['receipt_id']);nframes+=len(r['frames'])
        if tag=='STREAM':
            for metric in ('queue_to_last_proof','queue_through_last_check'):
                clocks[metric]=paired([r['windows'][metric]['seconds'] for r in data])
        else:
            for role in ('prove','check'):
                ordinary=[];diagnostic=[]
                for r in data:
                    s=r['sides'][role]
                    assert len(s['repetitions'])==9 and len(s['reference_repetitions'])==(3 if tag=='J31' else 1)
                    ordinary.append(median(p['wall_s'] for p in s['reference_repetitions']))
                    diagnostic.append(median(p['request_wall_s'] for p in s['repetitions']))
                floor=.5 if (tag,role)==('J','prove') else None
                clocks['ordinary_'+role+'_s']=paired(ordinary,floor)
                assert score['attribution']['diagnostic_'+role+'_s']==paired(diagnostic)
            blocks={'J':26,'J31':32,'W16R2':0}[tag]
            snapshots=[summary(root/'salt-traces'/f'{tag}-{i}-{side}.tsv',blocks) for i,side in enumerate(ORDER,1)]
            assert snapshots==score['salt_observations']
            if blocks:
                for key in snapshots[0]['measured_median']:
                    inputs=[s['measured_median'][key] for s in snapshots]
                    if tag=='J' and key=='aggregate_wall_s':
                        clocks['aggregate_salt_draw_wall_s']=paired(inputs,1)
                    else:assert score['attribution']['salt_'+key]==paired(inputs)
        assert clocks==score['registered']
        assert sorted(k for k,v in clocks.items() if not v['passed'])==sorted(score['missed_lines'])
        assert sorted(k for k,v in score['attribution'].items() if k.startswith('diagnostic_') and not v['passed'])==sorted(score['diagnostic_regressions_for_attribution'])
    assert len(unique)==audit['unique_verified']==sum(TOTALS[tag][0] for tag in comparison)
    assert nframes==audit['verified_frames']==sum(TOTALS[tag][1] for tag in comparison)
    assert {r['guard'] for r in audit['excluded_attempts']}==excluded_guards
    for entry in audit['excluded_attempts']:
        body=inventory(root,entry)
        assert body['run_id']==entry['guard'] and body['eligible_for_comparison'] is False
        assert body['contested_samples']==entry['contested_samples']>0
        assert all(r['receipt_id'] not in unique for r in body['receipts'])
    print(f'Verified both orders, registered clocks, {len(unique)} timed receipts, {nframes} frames and {len(excluded_guards)} excluded attempts.')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('root',type=Path)
    verify(parser.parse_args().root.resolve())
