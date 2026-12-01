#!/usr/bin/env python3
"""One guarded build and four CPU gates; preserve terminal native evidence."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import traceback

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
load = lambda n: json.loads((HERE/n).read_text())


def write(name,data):
    with (HERE/name).open('x') as f:
        json.dump(data,f,indent=2); f.write('\n')


def record(stage,**extra):
    data = {'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'pid':os.getpid(),'stage':stage,**extra}
    p=HERE/'PACKED_23.tmp'; p.write_text(json.dumps(data,indent=2)+'\n'); p.replace(HERE/'PACKED_23.json')
    # Durable file is authoritative; no output pipe dependency.


def main():
    write('PACKED_23.LAUNCHED.json',{'pid':os.getpid(),'script_sha256':sha(Path(__file__))})
    prep=load('PACKED_PREPARATION_22.json')
    assert sha(ROOT/'scripts/zk60_resource_guard.py')==prep['guard_sha256']
    for n,p in prep['pins'].items(): assert sha(HERE/n)==p['sha256'],n
    source=load('SOURCE-packed-22.json')
    def check_source():
        for n,p in source['files'].items():
            f=HERE/source['source_root']/n
            assert f.stat().st_size==p['bytes'] and sha(f)==p['sha256'],n
    def run(label):
        record('running '+label)
        with (HERE/f'logs/{label}.controller.out').open('x') as f:
            subprocess.run([sys.executable,str(HERE/'run_leaf3.py'),'--spec',str(HERE/(label+'.spec.json'))],check=True,stdout=f,stderr=subprocess.STDOUT)
        g=load(f'logs/{label}.guard.json')
        assert g['exit']==g['child_rc']==0 and not g['guard_killed'] and not g['stragglers_killed']
        assert (HERE/f'logs/{label}.done').read_text().strip()=='0'
    check_source(); run('packed-build-23')
    artifacts=[]
    for line in (HERE/'logs/packed-build-23.log').read_text().splitlines():
        if not line.startswith('{'): continue
        j=json.loads(line)
        if j.get('reason')=='compiler-artifact' and j.get('target',{}).get('name')=='hashline' and j.get('target',{}).get('kind')==['lib'] and j.get('profile',{}).get('test') and j.get('executable'):
            artifacts.append(Path(j['executable']))
    assert len(artifacts)==1
    directory=HERE/'binaries-packed-23'; directory.mkdir()
    binary=directory/'hashline'
    with artifacts[0].open('rb') as src,binary.open('xb') as dst: shutil.copyfileobj(src,dst)
    binary.chmod(0o755); assert sha(binary)==sha(artifacts[0])
    write('binaries-packed-23/MANIFEST.json',{'source':'SOURCE-packed-22.json','binary':str(binary),
          'bytes':binary.stat().st_size,'sha256':sha(binary),'compiled_path':str(artifacts[0])})
    for label in ['packed-cfs-23','packed-map-23','packed-census-23','packed-sum-23','packed-ragged-23']:
        run(label)
        raw=(HERE/f'logs/{label}.log').read_text()
        assert 'test result: ok. 1 passed; 0 failed; 0 ignored;' in raw,label
    assert 'B3-LIFTED native arithmetic only: 4 CFS-masked main+extension comparisons' in (HERE/'logs/packed-cfs-23.log').read_text()
    assert 'B3-RAGGED full T32/F3584 block and actual A/H/M/PCS verify' in (HERE/'logs/packed-ragged-23.log').read_text()
    assert 'B3-LAYOUT real coordinate bijections' in (HERE/'logs/packed-map-23.log').read_text()
    check_source()
    assert sha(binary)==load('binaries-packed-23/MANIFEST.json')['sha256']
    names=['SOURCE-packed-22.json','PACKED_PREPARATION_22.json','binaries-packed-23/MANIFEST.json']
    for label in ['packed-build-23','packed-cfs-23','packed-map-23','packed-census-23','packed-sum-23','packed-ragged-23']:
        names += [label+'.spec.json',f'logs/{label}.log',f'logs/{label}.guard.json',f'logs/{label}.done']
    write('PACKED_NATIVE_23.json',{'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'status':'PASS_NATIVE_B3_RAGGED_BLOCK_GATES','source_files_rehashed':324,
          'native_CFS_comparisons':4,'pins':{n:{'bytes':(HERE/n).stat().st_size,'sha256':sha(HERE/n)} for n in names},
          'scope':'Draft compact B3 CPU block integration: production implicit evaluator/CFS parity, actual row/query map, named-source census, real T32/F3584 block/PCS roundtrip and six boundary mutation refusals. Full8B CPU/Metal/IR/table-word/rank/matched/legacy/performance/final privacy gates still owed; no stage or production acceptance.'})
    record('terminal',exit=0,status='NATIVE_RAGGED_BLOCK_GATES_RECORDED')
    (HERE/'PACKED_23.done').write_text('0\n')


if __name__=='__main__':
    if '--detach' in sys.argv:
        with (HERE/'logs/PACKED_23.controller.out').open('x') as stream:
            child=subprocess.Popen([sys.executable,str(Path(__file__).resolve())],
                stdin=subprocess.DEVNULL,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
        print(json.dumps({'pid':child.pid,'state':'launched','source':'SOURCE-packed-22.json'}))
        sys.exit(0)
    try: main()
    except BaseException as exc:
        record('terminal',exit=1,error=repr(exc)); (HERE/'PACKED_23.done').write_text('1\n')
        traceback.print_exc(); raise
