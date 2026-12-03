"""Stage or run fresh current-head J and J31 stream measurements on the D86 host."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

repo=Path(os.environ.get('D100_REPO', Path.cwd())).resolve()
results=repo/'results'
t2=results/'zk60_astra_d101_target2_20261203/reproduce'
astra=results/'zk60_astra_20261026/app_small_receipt_20261129'
agy=results/'zk60_agy_b6b_speed_20261129/j_stream'
RAW8=results/'zk60_agy_b6b_speed_20261129/d86_8b/D86_MATCHED_8B_V2_RESULT.json'
def read(p):
    return json.loads(p.read_bytes())
def save(p,value):
    p.write_text(json.dumps(value,indent=2)+'\n')
def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def setup(w,source,trace,driver):
    sys.path.insert(0,str(agy))
    import run_j_matched_stream as j
    import d86_inference as bf
    from assemble import gdata
    native=read(source/'source-manifest.json')
    pin=native['revision']
    t2src=read(trace/'source-manifest.json')
    assert native['native_sha256']==t2src['native_source_sha256']
    assert native['resident_patch_sha256']==j.PATCH_SHA
    build,=[p for p in source.glob('build-reference-examples-*/guard.json') if read(p)['exit']==0]
    cfg=dict(commit=pin,overlay_sha256=j.PATCH_SHA,profile=j.J_PROFILE,identity=j.J_IDENTITY,
             flag=j.J_FLAG,max_frame_bytes=j.J_MAX_FRAME_BYTES, first_fold_slots=1)
    bins=read(source/'study/example-binaries.json')
    for role,backend in [('prover','metal'),('guest','cpu')]:
        exe=source/f'target-reference-{backend}/release/examples/zk60_classify'
        b=bins['reference-'+backend]
        assert sha(exe)==b['sha256'] and b['source_sha256']==native['resident_sha256']
        libs=subprocess.check_output(['otool','-L',exe],text=True)
        assert ('Metal.framework' in libs)==(role=='prover')
        assert j.check_release_binary(exe)['sha256']==b['sha256']
        cfg[role]=dict(path=str(exe),sha256=b['sha256'])
    assert cfg['prover']['sha256']!=cfg['guest']['sha256']
    exe=Path((driver/'instrumented-test-bin').read_text().strip())
    adapter=read(driver/'driver.json')
    assert sha(exe)==adapter['binary_sha256'] and sha(driver/'j31.py')==adapter['adapted_driver_sha256']
    assert sha(astra/'d65_stream.py')=='b1458fbd9f49f3952b1ee5cdf8dee815f3089470fbf640ed35c6b20e2f37bc00'
    assert sha(astra/'D86_BF16_RESULT.json')==j.BF16_SHA
    raw=read(astra/'D86_BF16_RESULT.json')
    workload=hashlib.sha256((json.dumps(bf.inputs(),indent=2)+'\n').encode()).hexdigest()
    assert workload==raw['measurements']['workload_sha256'] and raw['all_54_verdicts_match']
    r8=read(RAW8)
    assert r8['windows']['raw']['steady']['positions']==48*128
    assert r8['raw_positions_per_s']==r8['windows']['raw']['steady']['positions_per_s']
    w.mkdir(mode=0o700,parents=True,exist_ok=True)
    save(w/'config.json',{'small':cfg})
    save(w/'driver.json',dict(j31=str(driver/'j31.py'), binary=str(exe)))
    keys=['HL_D101_RELEASE_BEFORE_JOIN','HL_D101_FORK_SLOTS']
    save(w/'SOURCES.json',dict(integrated=pin,native_sha256=native['native_sha256'],published_stream_revision=t2src['revision'],
         trained_release=bins,trained_resident_patch=j.PATCH_SHA,trained_driver_sha256=sha(astra/'d65_stream.py'),
         j31_source=t2src,j31_driver=adapter,build_guards=dict(J=gdata(build),J31=gdata(trace/'build-guard.json')),
         schedule=dict(zip(keys,[1,8])),raw_3b_sha256=j.BF16_SHA,raw_8b_sha256=sha(RAW8),ordered_trained_workload_sha256=workload))
def trained(w,p):
    assert os.environ.get('ZK60_GUARD_RUN_ID')
    sys.path.insert(0,str(astra))
    import d65_stream as d65
    # Its native launcher drops all inherited HL_ variables. Add only the two audited
    # switches to the prover's settings and have the unchanged CPU guest discard them.
    flags={'HL_D101_RELEASE_BEFORE_JOIN':'1','HL_D101_FORK_SLOTS':'8'}
    d65.NATIVE_SETTINGS={**d65.NATIVE_SETTINGS,**flags}
    d65.PROVER_ONLY_SETTINGS=(*d65.PROVER_ONLY_SETTINGS,*flags)
    d65.measure(p,'small',read(w/'config.json'))
def run(w):
    src=read(w/'SOURCES.json')
    paths=read(w/'driver.json')
    assert sha(Path(paths['j31']))==src['j31_driver']['adapted_driver_sha256']
    assert sha(Path(paths['binary']))==src['j31_driver']['binary_sha256']
    for name,need,cap in [('J',128,190),('J31',36,64)]:
        label='d101-current-stream-'+name.lower()
        for i in range(1,4):
            p=w/(name+'-'+str(i))
            guard=p/'guard.json'
            if not p.exists():
                p.mkdir(mode=0o700)
                native=[Path(__file__).resolve(),'trained',w,p] if name=='J' else [paths['j31'],'stream',p]
                env=dict(os.environ,D100_REPO=str(repo),ZK60_GUARD_HISTORY=str(p/'guard-history.jsonl'),
                         ZK60_GUARD_VRAM_CAP_MIB='32768',ASTRA_RELEASE_BEFORE_JOIN='1',ASTRA_FORK_SLOTS='8')
                subprocess.run([sys.executable,'-B',repo/'scripts/zk60_resource_guard.py','run','--class','gpu','--label',label,
                    '--need-gib',str(need),'--cap-gib',str(cap),'--max-secs','3600','--wait-secs','900',
                    '--result-json',guard,'--log',p/'run.log','--',sys.executable,'-B',t2/'quiet_command.py','--leaf',
                    '--out',p,'--label',label,'--',sys.executable,'-B',*native],env=env)
            g=read(guard)
            if g['exit']==0:
                assert not any(g.get(k) for k in ('guard_killed','guard_error','refused','gpu_telemetry_lost','gpu_drain_failed','stragglers_killed','hard_killed'))
                print(name,'accepted',g['run_id'],flush=True)
                break
            if i==3 or 'outside contention' not in (p/'run.log').read_text(errors='replace').lower():
                raise RuntimeError(f"{name} guard {g['run_id']} failed")
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('setup','run','trained'))
    parser.add_argument('work',type=Path)
    parser.add_argument('paths',nargs='*',type=Path)
    args=parser.parse_args()
    sys.path.insert(0,str(results/'zk60_astra_d100_20261202/reproduce/runners'))
    os.umask(0o077)
    if args.action=='setup': setup(args.work.resolve(),*[p.resolve() for p in args.paths])
    elif args.action=='run': run(args.work.resolve())
    else: trained(args.work.resolve(),args.paths[0].resolve())
if __name__=='__main__':
    main()
