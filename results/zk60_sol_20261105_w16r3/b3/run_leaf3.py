#!/usr/bin/env python3
"""Run one immutable B1 leaf specification through shared admission/guard."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
GUARD=ROOT/'scripts/zk60_resource_guard.py'


def record(path,data):
    data.update(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),controller_pid=os.getpid())
    tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(path)


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--spec',type=Path,required=True);a=ap.parse_args()
    raw=a.spec.read_bytes();spec=json.loads(raw);label=spec['label']
    assert label and all(c.isalnum() or c=='-' for c in label)
    with (HERE/f'LAUNCHED-{label}.json').open('x') as f:json.dump({'pid':os.getpid(),'spec_sha256':hashlib.sha256(raw).hexdigest()},f)
    live=HERE/f'LIVE-{label}.json';pins=json.loads((HERE/spec['source_manifest']).read_text())['files']
    def check():
        assert a.spec.read_bytes()==raw,'leaf specification changed'
        assert hashlib.sha256((HERE/'guard_gap_exec.py').read_bytes()).hexdigest()==spec['gap_helper_sha256'], 'guard gap helper changed'
        for name,pin in pins.items():
            data=(HERE/spec.get('source_root','source')/name).read_bytes()
            assert len(data)==pin['bytes'] and hashlib.sha256(data).hexdigest()==pin['sha256'],name
    check()
    check()
    cmd=[sys.executable,str(GUARD),'run','--class',spec['class'],'--label','sol-r3-b3-'+label,
         '--need-gib',str(spec['need_gib']),'--cap-gib',str(spec['cap_gib']),
         '--wait-secs','7200','--max-secs',str(spec.get('max_secs',1800)),
         '--log',str(HERE/f'logs/{label}.log'),'--done',str(HERE/f'logs/{label}.done'),
         '--result-json',str(HERE/f'logs/{label}.guard.json'),'--',sys.executable,str(HERE/'guard_gap_exec.py'),*spec['command']]
    env={k:v for k,v in os.environ.items() if not k.startswith('HL_')}
    env.update(CARGO_TARGET_DIR=str(HERE/'target'),CARGO_BUILD_JOBS='2',RAYON_NUM_THREADS='2',
               OMP_NUM_THREADS='2',OPENBLAS_NUM_THREADS='2',ZK60_GUARD_POLL_SECS='0.05')
    env.update(spec.get('env',{}))
    with (HERE/f'logs/{label}.guard.out').open('x') as out:
        child=subprocess.Popen(cmd,cwd=HERE/spec['cwd'],env=env,stdout=out,stderr=subprocess.STDOUT)
        record(live,dict(state='guard live',guard_pid=child.pid,command=cmd));rc=child.wait()
    result=json.loads((HERE/f'logs/{label}.guard.json').read_text())
    check();record(live,dict(state='terminal',exit=rc,guard_result=result))
    print(json.dumps(dict(exit=rc,guard=result),indent=2))
    assert rc==result['exit']==result['child_rc']==0 and not result.get('guard_killed'),result


if __name__=='__main__':main()
