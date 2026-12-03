"""Verify both stream readbacks and recompute the numerator, denominator and rates."""
import argparse
from pathlib import Path
import sys
from headline import results,t2,astra,agy,repo,RAW8,read,save,sha

def accepted(w,name):
    trials=sorted(w.glob(name+'-[0-9]'))
    ok=[p for p in trials if read(p/'guard.json')['exit']==0]
    out,=ok
    rejects=[]
    for p in trials:
        if p!=out:
            assert 'outside contention' in (p/'run.log').read_text(errors='replace').lower()
            rejects.append(read(p/'guard.json')['run_id'])
    return out,rejects

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    w=a.work.resolve()
    sys.path[:0]=[str(agy),str(t2),str(results/'zk60_astra_d100_20261202/reproduce/runners')]
    import run_j_matched_stream as j
    from assemble import admission
    from stream_result import stream_result
    from schedule_trace import schedule_trace
    cfg=read(w/'config.json')['small']
    sources=read(w/'SOURCES.json')
    jr,rejectj=accepted(w,'J')
    ar=jr/'small'
    m=read(ar/'measurement.json')
    ev=m['requests']
    assert m['source_commit']==cfg['commit']==sources['integrated']
    assert m['profile']==cfg['profile'] and m['first_fold_slots']==1 and m['input_sha256']==j.sol_d86.POST_HASH
    dims=('warm_requests','timed_requests','verified_receipts','prover_lanes','prover_threads_per_lane','checker_lanes','checker_threads_per_lane','witness_workers')
    assert tuple(m[k] for k in dims)==(6,48,54,6,8,3,4,2)
    assert len(ev)==len({r['statement_sha256'] for r in ev})==len({r['frame_inventory_sha256'] for r in ev})==54
    raw=read(astra/'D86_BF16_RESULT.json')
    assert sha(astra/'D86_BF16_RESULT.json')==sources['raw_3b_sha256']==j.BF16_SHA
    assert raw['measurements']['workload_sha256']==sources['ordered_trained_workload_sha256']
    assert m['source_overlay_sha256']==sources['trained_resident_patch']==j.PATCH_SHA
    assert sha(astra/'D65_MATCHED_STREAM.json')==j.PRIOR_D65_SHA
    prior=read(astra/'D65_MATCHED_STREAM.json')['arms']['small']['requests']
    verdicts=['flagged' if r['flagged'] else 'not-flagged' for r in raw['reference_verdicts']]
    for i,(q,orig) in enumerate(zip(ev,prior,strict=True)):
        assert q['index']==i and q['post_index']==i%8 and q['content_tokens']==orig['content_tokens']
        assert q['verdict']==orig['verdict']==verdicts[i%8]
        assert q['phase']==('warm' if i<6 else 'steady')
        clocks=[q[k] for k in j.CLOCKS]
        assert clocks==sorted(clocks) and 0<q['proof_bytes']<=j.J_MAX_FRAME_BYTES
    logs={role:j.sol_arm.read_responses(ar/name,role,m,cfg) for role,name in [('prover','serve.log'),('guest','check-serve.log')]}
    sample=read(ar/'activity.json')
    assert sha(ar/'activity.json')==m['activity_trace_sha256']
    start=ev[6]['arrival_s']
    proof=max(q['proved_s'] for q in ev)
    check=max(q['checked_s'] for q in ev)
    assert all(q['arrival_s']==start for q in ev[6:]) and max(q['proved_s'] for q in ev[:6])<=start and min(q['checked_s'] for q in ev)>=proof
    windows={}
    for name,left,right,n,rawname in [('steady',start,proof,48,'steady'),('amortized',0,proof,54,'amortized'),('through_all_checks',0,check,54,'amortized')]:
        mw=m['windows'][name]
        content=sum(q['content_tokens'] for q in ev[-n:])
        rate=j.sol_d86.rate(mw,n,content,right-left,'proved_positions',name)
        j.sol_arm.activity(sample,mw,left,right)
        rr=raw['measurements']['windows'][rawname]
        assert (rr['padded_positions'],rr['content_positions'])==(128*n,content)
        rawrate=rr['padded_positions']/rr['seconds']
        assert abs(rawrate-rr['padded_positions_per_second'])<1e-8
        windows[name]=dict(**mw,raw_padded_positions_per_s=rawrate,matched_raw_over_proved=rawrate/rate)
    jres=dict(windows=windows,admission=admission(jr),excluded=rejectj,verified=54,verified_steady=48,
              source=sources['integrated'],workload_sha256=sources['ordered_trained_workload_sha256'],native_log_sha256=logs,
              binary_sha256={r:cfg[r]['sha256'] for r in ('prover','guest')},
              activity_sha256=m['activity_trace_sha256'],measurement_sha256=sha(ar/'measurement.json'),requests=ev)
    sr,rejects=accepted(w,'J31')
    syn=stream_result(sr,repo)
    syn['schedule']=schedule_trace(read(sr/'stream.events.json'),1,8)
    b8=read(RAW8)
    assert sha(RAW8)==sources['raw_8b_sha256']
    rw=b8['windows']['raw']['steady']
    raw8=rw['positions']/rw['seconds']
    assert abs(raw8-b8['raw_positions_per_s'])<1e-8 and rw['positions']==48*128
    rate=syn['windows']['queue_to_last_proof']['positions_per_second']
    syn.update(excluded=rejects,raw_trained_8b_padded_positions_per_second=raw8,architecture_only_raw_over_proved=raw8/rate)
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    save(out/'J.json',jres);save(out/'J31.json',syn);save(out/'SOURCE.json',sources)
    for f in out.glob('*.json'):
        assert not any(k in f.read_bytes() for k in (b'/private/tmp/',b'/Users/',b'/var/folders/'))
    print('J',windows['steady']['proved_positions_per_second'],windows['steady']['matched_raw_over_proved'],'J31',rate,raw8/rate)
if __name__=='__main__':
    main()
