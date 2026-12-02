"""Assemble portable evidence from accepted trials, excluding private prove/check payloads."""
from pathlib import Path
import hashlib,json,os,statistics,sys
from account import three
from read_j31 import serial,stream
repo=Path(os.environ.get('D100_REPO',Path.cwd())).resolve()
sys.path.insert(0,str(repo/'results/zk60_astra_20261026/app_small_receipt_20261129'))
def read(p):return json.loads(p.read_bytes())
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def gdata(p):
    g=read(p)
    assert g['exit']==0 and not any(g.get(k) for k in ('guard_killed','refused','guard_error','gpu_drain_failed','gpu_telemetry_lost','stragglers_killed','hard_killed'))
    return {k:g.get(k) for k in ('run_id','label','class','ts_end','child_wall_seconds','peak_rss_gib','peak_vram_mib','min_mem_available_gib')}
def admission(r):
    s=[json.loads(l) for l in (r/'samples.jsonl').read_text().splitlines()]
    assert s and all(not (v['active_holds'] or v['foreign_heavy'] or v['foreign_cpu_pct_one_core']>v['foreign_cpu_limit_one_core']) for v in s)
    g=json.loads((r/'admission.jsonl').read_text().splitlines()[-1]);assert g['idle_pct']>=90 and g['gpu_busy_pct']<=10 and not g['throttled']
    return dict(guard=gdata(r/'guard.json'),first_contention_sample_utc=s[0]['utc'],last_contention_sample_utc=s[-1]['utc'],admission_cpu_idle_pct=g['idle_pct'],admission_gpu_busy_pct=g['gpu_busy_pct'],outside_cpu_limit_one_core_pct=s[0]['foreign_cpu_limit_one_core'],max_outside_cpu_one_core_pct=max(v['foreign_cpu_pct_one_core'] for v in s),contention_samples=len(s),contested_samples=0,max_contention_sample_interval_s=max((b['monotonic_s']-a['monotonic_s'] for a,b in zip(s,s[1:])),default=0.),
       raw_data_sha256={p.name:digest(p) for p in [r/'admission.jsonl',r/'samples.jsonl',r/'activity.json',r/'guard.json',*sorted(r.glob('**/*.phases.tsv')),*sorted(r.glob('**/*.device.*.tsv'))]})
def summary(profile,values):
    top={}
    for side in ('prove','check'):
        v=values[side];m=v['medians'];w=m['totals'][0]
        overhead_wall=statistics.median(x.get('caller_wall_s',x['wall_s']) for x in v['repetitions'])
        v['instrumented_warm_wall_for_control_s']=overhead_wall
        v['traced_over_reference_wall_ratio']=overhead_wall/v['reference_warm_wall_s']
        top[side]={}
        for j,k in enumerate(('wall_s','process_cpu_s','gpu_busy_s')):
            top[side][k]=[n for n,y in sorted(m['phases'].items(),key=lambda y:(-y[1][j],y[0])) if y[j]>1e-7]
    return dict(profile=profile,resources_ranked_by_phase=top,**values)
if __name__=='__main__':
    # Paths are explicit to keep every comparison tied to its accepted guard.
    if len(sys.argv)==3:
        root,out=map(Path,sys.argv[1:])
        rw,rj,rs,rt=(root/'study'/(root/'study'/(a+'.window')).read_text().strip() for a in ('W16R2','J','J31','stream'))
        control=root/'controls'
    else:
        root,rw,rj,rs,rt,control,out=map(Path,sys.argv[1:])
    ports=read(root/'study/example-binaries.json')
    jbins={a:digest(Path((root/(a+'-test-bin')).read_text().strip())) for a in ['reference','instrumented']}
    testbins={k:{'sha256':v['sha256']} for k,v in read(control/'binaries.json').items()}
    fix=read(control/'parity.json')
    guard=[gdata(r/'guard.json') for r in sorted(root.glob('build-*-*')) if (r/'guard.json').exists() and read(r/'guard.json')['exit']==0]
    historical={}
    for k,path in [('trained_8B_D86','results/zk60_agy_b6b_speed_20261129/d86_8b/D86_8B_STAGE3_V2_MATCHED_RESULT.json'),('batch6','results/zk60_h132_batched_forward_20261116/BATCH6_HEAD_PROFILE_METRICS.json'),('batch7','results/zk60_claude_review_20261116/STREAM_GPU_PHASES.md'),('D65','results/zk60_astra_20261026/app_small_receipt_20261129/D65_MATCHED_STREAM.json'),('J','results/zk60_astra_d89_20261202/J_STREAM_TIMING.json'),('J31','results/zk60_astra_d89_20261202/J31_PROVING_WALL.json')]:
        historical[k]=dict(path=path,sha256=digest(repo/path))
    key='07b1fefac36408d5a42721d4c09207073bdcb5cb'
    result=dict(schema='zk60-d100-compute-v1',source_commit=key,native_tree='f066328a64d3b062b705e45040765378c58968eb',
        training='Installed trained 3B classifier, and public synthetic D90 8B-shaped block stack at 32 blocks and T128.',units=['wall seconds','process CPU core-seconds','GPU command-buffer union seconds'],
        guard_policy='One exclusive heavy job, at least 90% host idle and at most 10% device busy on admission. Any outside compiler, HOLD, or outside CPU above 320 one-core percent invalidates a timing set.',
        bins=dict(classifier=ports,j31=jbins,controls=testbins),build_guards=guard,
        resource_records={k:admission(r) for k,r in [('W16R2',rw),('J',rj),('J31',rs),('J31_stream',rt)]},
        serial={k:summary(k,three(r) if k!='J31' else serial(r)) for k,r in [('W16R2',rw),('J',rj),('J31',rs)]},
        j31_stream=stream(rt),fixed_coin_controls=dict(build=gdata(control/'build.guard.json'),compute=gdata(control/'compute.guard.json'),profiles=fix),
        historical=historical)
    for k in ('W16R2','J'):
        rows=[read(r/side/(op+'.json')) for side in ('reference','instrumented') for op in ('prove','check') for r in [rw if k=='W16R2' else rj]]
        for p,v in [(rows[0],rows[1]),(rows[2],rows[3])]:
            assert [x['index'] for x in p]==[x['index'] for x in v]
            assert all(x['receipt_bytes']==y['receipt_bytes'] and x['frames']==y['frames']==28 and x['status']=='proved' and y['status']=='checked' for x,y in zip(p,v))
            assert len({y['statement_sha256'] for y in v})==len(v)
    import platform
    result['platform']=dict(machine=platform.machine(),system=platform.system(),kernel=platform.release(),macos=platform.mac_ver()[0],logical_cpu_count=os.cpu_count())
    result['selector_patch']=dict(path='results/zk60_agy_b6b_speed_20261129/j_stream/stream_resident_w16b6j.patch',sha256='6c5e251fbc56d83f3e8aa3ec5b5aebc31289ba14aecd29ce07c238069e8599b0')
    assert digest(repo/result['selector_patch']['path'])==result['selector_patch']['sha256']
    result['trials']=dict(serial_warmup=1,serial_repetitions=3,trained_blocks=26,trained_input_tokens=52,proved_positions=128,
       trained_prover_lane_threads=8,trained_verifier_lane_threads=4,j31_blocks=32,j31_serial_workers=1,j31_stream_slots=2,j31_stream_fork_workers=6)
    h=read(repo/historical['trained_8B_D86']['path'])
    raw=h['windows']['raw']['steady']['positions_per_s']
    proof=result['j31_stream']['windows']['steady_queue_to_last_proof']['positions_per_second']
    result['j31_stream']['architecture_only_comparison']=dict(trained_D86_raw_positions_per_s=raw,synthetic_proved_positions_per_s=proof,raw_over_synthetic=raw/proof,
        difference='Historical trained BF16 language model with 48 measured token requests versus six synthetic D90 block stacks with distinct input activations; J31 excludes embedding and LM head. A matched trained-model overhead factor requires the trained J31 stream.')
    result['source_manifest']=read(root/'source-manifest.json')
    result['fixture']=read(root/'fixture-pin.json')
    out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
