"""Guarded, isolated instrumentation parity. Store only ordered frame digests."""
from pathlib import Path
import hashlib,json,os,socket,subprocess as sp,sys,tempfile,importlib.util
r=Path(__file__).resolve().parent
from inputs import REPO as repo, export, fixture_root
import parity_reader as gate
def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save(p,o):p.write_text(json.dumps(o,indent=2)+'\n')
def load(p):return json.loads(p.read_bytes())
def build(work):
    results={}
    for acc in ('reference','instrumented'):
        for shape in ('3','8'):
            src=r/('parity'+shape+'-'+acc)/'ops/zkp-mvp/gpu-metal'
            which=['--test','joint_fixed_caller'] if shape=='3' else ['--lib']
            cmd=['cargo','test','--release','--locked','--offline','--no-default-features','--features','gpu-metal','-j','3','--manifest-path',src/'hashline/Cargo.toml',*which,'--no-run','--message-format=json-render-diagnostics','--target-dir',r/('target-parity'+shape+'-'+acc)]
            out=sp.check_output(cmd,cwd=src,env=dict(os.environ,CARGO_INCREMENTAL='0',CARGO_NET_OFFLINE='true'))
            exe,=[Path(x['executable']) for x in map(json.loads,out.splitlines()) if x.get('reason')=='compiler-artifact' and x.get('executable') and x['profile']['test']]
            results[acc+shape]=dict(path=str(exe),sha256=sha(exe))
            print('built',acc,shape,flush=True)
    save(work/'binaries.json',results)
def compute(work):
    bins=load(work/'binaries.json')
    results={}
    for key,selector,model in [('W16R2','legacy','3'),('J','joint','3'),('J31','8b','8')]:
        pair={}
        for acc in ('reference','instrumented'):
            out=work/(acc+'-'+key);out.mkdir()
            (out/'tmp').mkdir()
            exe=Path(bins[acc+model]['path']);assert sha(exe)==bins[acc+model]['sha256']
            env=gate.clean_env(out);env.update(HL_GPU='1',HL_GPU_REQUIRED='1',HL_B6B_WIDE_COMMIT='metal',HL_B6B_WIDE_NTT='metal',HL_B6B_FIRST_FOLD='metal',HL_PB_TIMING='0',HL_PB_ORACLE='0')
            if acc=='instrumented':
                env.update(HL_PB_TIMING='1',D100_PHASE_FILE=str(out/'phases.tsv'),HL_A27_GPU_TRACE=str(out/'device'))
            if model=='3':
                (out/'public').mkdir()
                env.update(HL_CLASSIFY_HOST_FAST='0',HL_HOST_FAST='1',HL_METAL_FUSED_RS='1',HL_METAL_SPARSE_FOLD='1',HL_OWNER_PRIVATE_DIR=str(out/'diagnostic'),ZK60_MODELS=str(gate.NATIVE_MODELS),RUST_MIN_STACK='16777216',D89_EXPORT=str(export('prove')),D89_FIXTURE=str(fixture_root()),D89_LABEL=gate.CONTEXT,D89_DEST=str(out),D89_PROFILE=selector)
                with (out/'native.log').open('x') as log:
                    sp.run([exe,'--exact','d89_caller::trained','--ignored','--nocapture','--test-threads=1'],cwd=out,env=env,stdout=log,stderr=sp.STDOUT,check=True)
                row=gate.case_result(out,'candidate',selector)
                frames=[dict(index=int(v[0]),size=int(v[1]),sha256=v[2]) for v in row['markers']['frames']]
            else:
                env['D89_ARM']='candidate'
                with (out/'native.log').open('x') as log:
                    a,b=socket.socketpair()
                    with a,b:
                        env['D89_FRAME_FD']=str(b.fileno())
                        with sp.Popen([exe,'--exact',gate.TEST,'--ignored','--nocapture','--test-threads=1'],cwd=out,env=env,stdout=log,stderr=sp.STDOUT,pass_fds=(b.fileno(),)) as child:
                            b.close()
                            with a.makefile('rb') as reader:raw=gate.read_frames(reader)
                            assert child.wait()==0
                    frames=[dict(index=i,size=len(v),sha256=hashlib.sha256(v).hexdigest()) for i,v in enumerate(raw)]
                    del raw
            assert len(frames)==(28 if model=='3' else 34)
            if acc=='instrumented':
                assert (out/'phases.tsv').stat().st_size>0 and any(f.stat().st_size for f in out.glob('device.*.tsv'))
            pair[acc]=frames
            print('compared',key,acc,flush=True)
        assert pair['reference']==pair['instrumented']
        results[key]=dict(frames=pair['reference'],total_bytes=sum(v['size'] for v in pair['reference']),pass_fixed_coin_byte_parity=True)
    save(work/'parity.json',results)
os.umask(0o077)
step=sys.argv[1]
assert step in ('build','compute')
work=Path(sys.argv[2]).resolve(strict=True)
if len(sys.argv)==3:
    kind='build' if step=='build' else 'gpu'
    cmd=[sys.executable,repo/'scripts/zk60_resource_guard.py','run','--class',kind,'--label','d100-parity-'+step,'--need-gib','16','--cap-gib','48','--wait-secs','900','--max-secs','3600','--result-json',work/(step+'.guard.json'),'--log',work/(step+'.log'),'--',sys.executable,'-B',__file__,step,work,'leaf']
    sp.run(cmd,check=True)
else:
    assert os.environ['ZK60_GUARD_RUN_ID']
    (build if step=='build' else compute)(work)
