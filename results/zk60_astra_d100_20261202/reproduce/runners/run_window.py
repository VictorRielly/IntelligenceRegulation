import json,os,sys,tempfile,time,subprocess as sp
from pathlib import Path
r=Path(__file__).resolve().parent
repo=Path(os.environ.get('D100_REPO',Path.cwd())).resolve()
sys.path.insert(0,str(repo/'results/zk60_astra_20261026/app_small_receipt_20261129'))
from admission import host_gate, quiet, occupied, ps_sample
import d65_stream as d65
python=Path(sys.executable)
os.umask(0o077)
arm=sys.argv[1]
assert arm in ('W16R2','J','J31','stream')
if len(sys.argv)==2:
    work=Path(tempfile.mkdtemp(prefix=arm+'-',dir=r/'study'))
    print(work,flush=True)
    cmd=[python,repo/'scripts/zk60_resource_guard.py','run','--class','gpu','--label','d100-'+arm,'--need-gib','36','--cap-gib','96','--wait-secs','900','--max-secs','3600','--log',work/'run.log','--result-json',work/'guard.json','--',python,'-B',__file__,arm,work]
    env=dict(os.environ,D100_REPO=str(repo),ZK60_GUARD_HISTORY=str(work/'guard-history.jsonl'))
    sp.run(cmd,env=env,check=True)
    g=json.loads((work/'guard.json').read_bytes())
    assert g['exit']==0 and not any(g[k] for k in ('guard_killed','refused','guard_error','gpu_telemetry_lost','gpu_drain_failed','stragglers_killed','hard_killed'))
    (r/'study'/(arm+'.window')).write_text(work.name+'\n')
else:
    work=Path(sys.argv[2])
    for attempt in range(90):
        gate=host_gate()
        with (work/'admission.jsonl').open('a') as f:f.write(json.dumps(gate)+'\n')
        if quiet(gate):break
        time.sleep(3)
    else:raise RuntimeError('quiet admission timeout')
    env=dict(os.environ)
    cmd=[python,'-B',r/('threeb.py' if arm in ('W16R2','J') else 'j31.py'),arm,work]
    samples=[]
    with d65.Activity() as act:
        child=sp.Popen(cmd,env=env)
        try:
            while True:
                sample=ps_sample(child.pid)
                samples.append(sample)
                with (work/'samples.jsonl').open('a') as f:f.write(json.dumps(sample)+'\n')
                try:rc=child.wait(timeout=1.85);break
                except sp.TimeoutExpired:pass
        finally:
            if child.poll() is None:child.terminate();child.wait()
    (work/'activity.json').write_text(json.dumps(act.rows))
    print('child',rc,'samples',len(samples),'contested',sum(occupied(v) for v in samples),flush=True)
    assert rc==0
    assert not any(map(occupied,samples)),'outside contention'
