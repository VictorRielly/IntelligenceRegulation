"""Check the registered keep criteria and publish the timing and five-profile evidence."""
import argparse
from pathlib import Path
import statistics
import sys
from stage_pair import read,save,sha
repo=Path.cwd()
sys.path.insert(0,str(repo/'results/zk60_astra_d101_target3a_20261203/reproduce'))
from compare import paired

def add_metric(rows,func):
    return paired([func(r) for r in rows])
def serial_summary(rows):
    assert [r['setting'] for r in rows]==['parent','candidate','candidate','parent']
    out={}
    for side in ('prove','check'):
        keys=rows[0]['sides'][side]['medians']
        summary={k:add_metric(rows,lambda r:r['sides'][side]['medians'][k]) for k in keys if
                 all(isinstance(r['sides'][side]['medians'].get(k),(float,int)) for r in rows)}
        summary['reference_request_wall_s']=add_metric(rows,lambda r:r['sides'][side]['reference_wall_median_s'])
        out[side]=summary
    for key in ('wait_s','hold_s'):
        out['prove']['permit_'+key]=add_metric(rows,lambda r:statistics.median(q['permit'][key] for q in r['sides']['prove']['repetitions']))
    for key in ('peak_rss_gib','peak_gpu_gib'):
        out[key]=add_metric(rows,lambda r:r[key])
    return out
def stream_summary(rows):
    assert [r['setting'] for r in rows]==['parent','candidate','candidate','parent']
    summary={k:dict(wall=add_metric(rows,lambda r:r['windows'][k]['seconds']),
                    rates=[r['windows'][k]['positions_per_second'] for r in rows]) for k in rows[0]['windows']}
    for k in ('wait_s','hold_s'):
        summary['permit_'+k]=add_metric(rows,lambda r:r['leases']['steady'][k]/6)
    for k in ('peak_rss_gib','peak_gpu_gib'):
        summary[k]=add_metric(rows,lambda r:r[k])
    return summary
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('stage',type=Path);p.add_argument('times',type=Path);p.add_argument('out',type=Path)
    args=p.parse_args();w=args.stage.resolve();out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    correct=w/'evidence'
    for name in ('PARITY','ACTIVATION_PARITY','PARENT_ALLOCATION_PARITY','CANDIDATE_ALLOCATION_PARITY','ACTIVATION','METAL_ALLOCATION'):
        save(out/(name+'.json'),read(correct/(name+'.json')))
    sources=dict(pins=read(w/'pins.json'),integration_gate=read(w/'GATE.json'),baseline_census_sha256=sha(repo/'results/zk60_astra_d101_target4_20261203/CENSUS.json'),
                 activation_and_allocation_recipes={p.name:sha(p) for p in sorted((Path(__file__).parent/'sol').glob('*.py'))})
    assert sources['integration_gate']['revision']==sources['pins']['integration'] and sources['integration_gate']['passed']>0 and sources['integration_gate']['failed']==0
    for side in ('parent','candidate'):
        s=w/side
        sources[side]=dict(native=read(s/'source-manifest.json'),timing=read(s/'validated-binaries.json'),fixture=read(s/'fixture-pin.json'))
    sys.path.insert(0,str(repo/'results/zk60_astra_d100_20261202/reproduce/runners'))
    from assemble import gdata
    sources['controls']={}
    for arm in ('ordinary-parent','ordinary-candidate','activation','size-parent','size-candidate'):
        root=w/arm
        inventory=read(root/'refusal-source-manifest.json')
        controls=root/'positive-controls'
        sources['controls'][arm]=dict(source=inventory,build=gdata(controls/'build.guard.json'),
            compute=gdata(controls/'compute.guard.json'),ordered_frames_sha256=sha(controls/'ordered-frames.json'),
            binary_sha256={str(n):read(controls/f'bin-{n}.json')['sha256'] for n in (3,8)})
    assert sources['parent']['fixture']==sources['candidate']['fixture']
    if (w/'ordinary-parent/reuse.json').exists():sources['ordinary_parent_reuse']=read(w/'ordinary-parent/reuse.json')
    checks={}; totals=[];ids=[];trained_ids=[]
    for name in ('J','J31','W16R2','STREAM'):
        rows=read(args.times/(name+'-results.json'))
        assert len(rows)==4 and all(row['revision']==sources[row['setting']]['native']['revision'] for row in rows)
        totals+=rows
        save(out/(name+'.json'),rows)
        checks[name]=stream_summary(rows) if name=='STREAM' else serial_summary(rows)
        if name=='STREAM':
            for r in rows:
                assert r['schedule']['release_before_join'] and r['schedule']['slots']==8 and len(r['receipt_ids'])==r['verified']==8
                ids+=r['receipt_ids']
        elif name=='J31':
            for r in rows:
                for v in r['receipts'].values():ids+=v['verified_inventory_ids']
        else:
            for r in rows:
                for block in r['receipts'].values():
                    verified=block['statement_sha256']['check']
                    assert len(verified)==block['verified'] and all(len(v)==64 for v in verified)
                    trained_ids.extend(verified)
    assert len(ids)==len(set(ids))==64 and len(trained_ids)==len(set(trained_ids))==48
    assert len({r['admission']['guard']['run_id'] for r in totals})==16 and all(r['admission']['contested_samples']==0 for r in totals)
    lines={}
    for n in ('J','J31'):
        prove=checks[n]['prove'];rounds=prove['first_fold_backend_round_s']
        lines[n]=dict(rounds_both_at_least_100ms=min(rounds['savings'])>=.1,rounds_both_beyond_spread=rounds['both_savings_exceed_spread'],
            full_fold_regressed=prove['first_fold_prove_s']['paired_regressions_beyond_spread'],
            whole_prove_regressed={key:prove[key]['paired_regressions_beyond_spread'] for key in ('reference_request_wall_s','request_wall_s')})
    lines['STREAM']={k:checks['STREAM'][k]['wall']['paired_regressions_beyond_spread'] for k in ('queue_to_last_proof','queue_through_last_check')}
    lines['resource_regressions_to_explain']={}
    for profile in ('J','J31','W16R2','STREAM'):
        row=checks[profile]
        lease=row if profile=='STREAM' else row['prove']
        lines['resource_regressions_to_explain'][profile]={
            k:value['paired_regressions_beyond_spread']
            for k,value in [('peak_rss_gib',row['peak_rss_gib']),('peak_gpu_gib',row['peak_gpu_gib']),
                            ('permit_wait_s',lease['permit_wait_s']),('permit_hold_s',lease['permit_hold_s'])]}
    from reservations import read_windows
    sources['reservations']=read_windows(repo/'ops/zkp-mvp/RECOVERY_COORDINATION.md',totals)
    from phase_deltas import phase_deltas
    save(out/'WHOLE_PROVE_PHASES.json',{name:phase_deltas(w,args.times,name) for name in ('J','J31','W16R2')})
    checks['registered_lines']=lines
    checks['verification']=dict(trained=len(trained_ids),distinct_verified_trained_statements=len(set(trained_ids)),distinct_synthetic=len(set(ids)),accepted_guards=16,
        clean_samples=sum(r['admission']['contention_samples'] for r in totals),
        peak_rss_gib=max(r['admission']['guard']['peak_rss_gib'] for r in totals),
        peak_gpu_gib=max([r['admission']['guard']['peak_vram_mib']/1024 for r in totals]+[r['peak_gpu_gib'] for r in totals if 'peak_gpu_gib' in r]),
        excluded=[g for r in totals for g in r['excluded']])
    save(out/'COMPARISON.json',checks);save(out/'SOURCE.json',sources)
    for f in out.glob('*.json'): assert not any(s in f.read_bytes() for s in (b'/Users/',b'/private/tmp/'))
    print(lines,checks['verification'],flush=True)
if __name__=='__main__':main()
