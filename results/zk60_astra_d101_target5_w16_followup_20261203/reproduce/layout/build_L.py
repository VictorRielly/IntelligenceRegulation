"""Build only two W16 classifier observers, with the archived example flags."""
from pathlib import Path
import json
import os
import shutil
import subprocess

assert os.environ['ZK60_GUARD_RUN_ID']
work = Path(os.environ["T5_LAYOUT_WORK"]).resolve()
p = Path(os.environ["T5_TIMING_STAGE"]).resolve() / "parent"
crate = work / 'example-src-L/ops/zkp-mvp/gpu-metal/hashline'
env = {k:v for k,v in os.environ.items() if not k.startswith(('HL_','RUSTFLAGS','DYLD_'))}
env.update(CARGO_NET_OFFLINE='true', CARGO_INCREMENTAL='0')
evidence = dict(compiler=subprocess.check_output(['rustc','-vV'],env=env,text=True),
                cargo=subprocess.check_output(['cargo','-V'],env=env,text=True), commands={})
for role in ('metal','cpu'):
    target = work / f'target-instrumented-{role}'
    cmd = ['cargo','build','--manifest-path',str(crate/'Cargo.toml'),'--release','--offline',
           '--locked','--no-default-features','--target-dir',str(target),'-j','3']
    if role == 'metal':
        cmd += ['--features','gpu-metal']
    cmd += ['--example','zk60_classify']
    evidence['commands'][role] = cmd
    subprocess.run(cmd,cwd=crate,env=env,check=True)
(work/'build-L.json').write_text(json.dumps(evidence,indent=2)+'\n')
