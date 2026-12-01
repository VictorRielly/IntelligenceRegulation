#!/usr/bin/env python3
"""One approval boundary for the prepared B3 and Lean checks; no status prompts."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import traceback

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
FORMAL=ROOT/'formal'
LEAN=ROOT/'results/zk60_sol_20261111_mac_validation/RootCut.lean'
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()


def save(name,data):
    p=HERE/(name+'.tmp');p.write_text(json.dumps(data,indent=2)+'\n');p.replace(HERE/name)


def main():
    with (HERE/'VALIDATION_26.LAUNCHED.json').open('x') as f:
        json.dump({'utc':now(),'pid':os.getpid(),'script_sha256':sha(Path(__file__))},f)
    prep=json.loads((HERE/'VALIDATION_PREPARATION_26.json').read_text())
    for n,pin in prep['pins'].items():assert sha(ROOT/n)==pin,n
    save('VALIDATION_26.json',{'utc':now(),'pid':os.getpid(),'stage':'B3 native batch23'})
    with (HERE/'logs/validation26-native.out').open('x') as f:
        native=subprocess.run([sys.executable,str(HERE/'run_packed23.py')],
                              stdout=f,stderr=subprocess.STDOUT).returncode
    save('VALIDATION_26.json',{'utc':now(),'pid':os.getpid(),'stage':'Lean root-cut candidate',
                              'native_exit':native})
    # Pin the formal sources and cached project interfaces used by this check.
    # A kernel rebuild of the entire project remains a separate integration gate.
    paths=[LEAN,*sorted(FORMAL.glob('ZK60Formal/*.lean')),
           FORMAL/'lake-manifest.json',FORMAL/'lakefile.toml',
           FORMAL/'.lake/build/lib/lean/ZK60Formal/BlockLookBase.olean']
    formal_pins={str(p.relative_to(ROOT)):sha(p) for p in paths}
    save('LEAN_ROOT_INPUTS_26.json',{'utc':now(),'files':formal_pins,'max_lean_heap_mb':4096,'threads':1})
    cmd=[sys.executable,str(ROOT/'scripts/zk60_resource_guard.py'),'run','--class','cpu',
         '--label','sol-claude-rootcut26','--need-gib','4.8','--cap-gib','7',
         '--wait-secs','7200','--max-secs','180',
         '--log',str(HERE/'logs/rootcut26.log'),'--done',str(HERE/'logs/rootcut26.done'),
         '--result-json',str(HERE/'logs/rootcut26.guard.json'),'--',
         sys.executable,str(HERE/'guard_gap_exec.py'),'lake','env','lean','-M','4096','-j','1',str(LEAN)]
    with (HERE/'logs/rootcut26.guard.out').open('x') as f:
        lean=subprocess.run(cmd,cwd=FORMAL,stdout=f,stderr=subprocess.STDOUT).returncode
    for n,pin in formal_pins.items():assert sha(ROOT/n)==pin,n
    for n,pin in prep['pins'].items():assert sha(ROOT/n)==pin,n
    result={'utc':now(),'pid':os.getpid(),'stage':'terminal','native_exit':native,'lean_exit':lean,
        'no_live_owned_guard':True,
        'scope':'B3 ragged CPU component and generic root-cut lemma only; no current-main/full8B/Metal/whole-app Lean/privacy acceptance.'}
    save('VALIDATION_26.json',result)
    (HERE/'VALIDATION_26.done').write_text(f'{int(bool(native or lean))}\n')


if __name__=='__main__':
    if '--detach' in sys.argv:
        with (HERE/'logs/VALIDATION_26.controller.out').open('x') as stream:
            child=subprocess.Popen([sys.executable,str(Path(__file__).resolve())],stdin=subprocess.DEVNULL,
                stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
        print(json.dumps({'pid':child.pid,'state':'launched','live':'VALIDATION_26.json','done':'VALIDATION_26.done'}))
    else:
        try:main()
        except BaseException as exc:
            save('VALIDATION_26.json',{'utc':now(),'pid':os.getpid(),'stage':'terminal','error':repr(exc)})
            (HERE/'VALIDATION_26.done').write_text('1\n');traceback.print_exc();raise
