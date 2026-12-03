"""Compare ordered fixed-coin frame bytes for the D89 four trained selectors and public J31."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile

def digest(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source,'sha256').hexdigest()

def save(path, value):
    path.write_text(json.dumps(value,indent=2)+'\n')

def build(root,out):
    for size in (3,8):
        manifest=root/f'parity{size}-reference/ops/zkp-mvp/gpu-metal/hashline/Cargo.toml'
        name='joint_fixed_caller' if size==3 else 'hashline'
        flags=['--test',name] if size==3 else ['--lib']
        command=['cargo','test','--release','--locked','--offline','--no-default-features','--features','gpu-metal',
                '-j','3','--manifest-path',manifest,*flags,'--no-run','--message-format=json-render-diagnostics',
                '--target-dir',root/f'target-control-{size}']
        env={k:v for k,v in os.environ.items() if not k.startswith(('HL_','DYLD_','RUSTFLAGS','RUSTC_WRAPPER','CARGO_ENCODED_RUSTFLAGS'))}
        env.update(CARGO_INCREMENTAL='0',CARGO_NET_OFFLINE='true')
        result=subprocess.check_output(command,cwd=manifest.parent,env=env,text=True)
        events=[json.loads(line) for line in result.splitlines() if line.startswith('{')]
        binary,=[Path(e['executable']) for e in events if e.get('reason')=='compiler-artifact' and e.get('executable') and e['target']['name']==name and e['profile']['test']]
        save(out/f'bin-{size}.json',dict(path=str(binary),sha256=digest(binary)))
        print('control build',size,'complete',flush=True)

def compute(root,out):
    sys.path.insert(0,str(root))
    import parity_reader as reader
    from inputs import boundary_run,fixture_root
    reader.PROFILES.update(v1=('w16b6b-dev-only/1',45801072),v2=('w16b6b-dev-only/2',46176920))
    results={}
    for label,selector in [('W16R2','legacy'),('/1','v1'),('/2','v2'),('J','joint'),('J31','j31')]:
        size=8 if label=='J31' else 3
        info=json.loads((out/f'bin-{size}.json').read_bytes())
        binary=Path(info['path'])
        assert digest(binary)==info['sha256']
        previous=out/(selector+'-accepted.json')
        if previous.is_file():
            done=json.loads(previous.read_bytes())
            if done['binary_sha256']==info['sha256']:
                results[label]=done
                continue
        case=Path(tempfile.mkdtemp(prefix=selector+'-',dir=out))
        (case/'tmp').mkdir()
        env=reader.clean_env(case)
        env.update(D101_REFUSALS='1',HL_GPU='1',HL_GPU_REQUIRED='1',HL_B6B_WIDE_COMMIT='metal',HL_B6B_WIDE_NTT='metal',
                   HL_B6B_FIRST_FOLD='metal',HL_PB_TIMING='0',HL_PB_ORACLE='0')
        if size==3:
            (case/'public').mkdir()
            env.update(HL_CLASSIFY_HOST_FAST='0',HL_HOST_FAST='1',HL_METAL_FUSED_RS='1',HL_METAL_SPARSE_FOLD='1',
                       HL_OWNER_PRIVATE_DIR=str(case/'diagnostic'),ZK60_MODELS=str(reader.NATIVE_MODELS),RUST_MIN_STACK='16777216',
                       D89_EXPORT=str(boundary_run.local_export('prove')),D89_FIXTURE=str(fixture_root()),D89_LABEL=reader.CONTEXT,
                       D89_DEST=str(case),D89_PROFILE=selector)
            with (case/'native.log').open('x') as log:
                subprocess.run([binary,'--exact','d89_caller::trained','--ignored','--nocapture','--test-threads=1'],
                               cwd=case,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
            verified=reader.case_result(case,'candidate',selector)
            frames=[dict(index=int(v[0]),size=int(v[1]),sha256=v[2]) for v in verified['markers']['frames']]
        else:
            env['D89_ARM']='candidate'
            with (case/'native.log').open('x') as log, socketpair_context() as pipes:
                receive,send=pipes
                env['D89_FRAME_FD']=str(send.fileno())
                with subprocess.Popen([binary,'--exact',reader.TEST,'--ignored','--nocapture','--test-threads=1'],
                                    cwd=case,env=env,stdout=log,stderr=subprocess.STDOUT,pass_fds=(send.fileno(),)) as child:
                    send.close()
                    with receive.makefile('rb') as handle:
                        raw=reader.read_frames(handle)
                    assert child.wait()==0
                frames=[dict(index=i,size=len(frame),sha256=hashlib.sha256(frame).hexdigest()) for i,frame in enumerate(raw)]
        assert len(frames)==(34 if size==8 else 28)
        lines=(case/'native.log').read_text().splitlines()
        assert lines.count('D101-HONEST|accepted')==1
        refusals={}
        for line in lines:
            if line.startswith('D101-REFUSAL|'):
                _,tag,frame_hash,error_hex=line.split('|')
                error=bytes.fromhex(error_hex).decode()
                assert tag not in refusals and len(bytes.fromhex(frame_hash))==32 and error
                refusals[tag]=dict(damaged_frame_sha256=frame_hash,exact_verifier_error=error)
        assert set(refusals)=={'truncated_head','damaged_block','damaged_tail'}
        results[label]=dict(frames=frames,total_bytes=sum(f['size'] for f in frames),
                            honest_verified=True,refusals=refusals,binary_sha256=info['sha256'],native_log_sha256=digest(case/'native.log'))
        save(previous,results[label])
        print(label,'fixed-coin frames',len(frames),flush=True)
    save(out/'ordered-frames.json',results)

from contextlib import contextmanager
@contextmanager
def socketpair_context():
    a,b=socket.socketpair()
    with a,b:
        yield a,b

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('build','compute'))
    parser.add_argument('arm',type=Path)
    parser.add_argument('--guarded-leaf',action='store_true')
    args=parser.parse_args()
    arm=args.arm.resolve()
    repo=Path(os.environ.get('D100_REPO',Path.cwd())).resolve()
    os.environ['D100_REPO']=str(repo)
    os.umask(0o077)
    out=arm/'positive-controls'
    out.mkdir(mode=0o700,exist_ok=True)
    if args.guarded_leaf:
        assert os.environ['ZK60_GUARD_RUN_ID']
        if args.action=='build':
            build(arm,out)
        else:
            compute(arm,out)
    else:
        action=args.action
        kind='build' if action=='build' else 'gpu'
        subprocess.run([sys.executable,repo/'scripts/zk60_resource_guard.py','run','--class',kind,
                      '--label',f'd101-{arm.name}-{action}-fixed-coin','--need-gib','32','--cap-gib','64',
                      '--wait-secs','900','--max-secs','3600','--log',out/(action+'.log'),
                      '--result-json',out/(action+'.guard.json'),'--',sys.executable,'-B',__file__,action,arm,'--guarded-leaf'],check=True)
if __name__=='__main__':
    main()
