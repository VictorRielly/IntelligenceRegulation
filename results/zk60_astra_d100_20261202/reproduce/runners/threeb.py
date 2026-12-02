"""Profile a serial trained classifier request and independent CPU check."""
from pathlib import Path
import json,os,sys,time
repo=Path(os.environ['D100_REPO']).resolve(strict=True)
root=Path(__file__).resolve().parent
sys.path.insert(0,str(repo/'results/zk60_astra_20261026/app_small_receipt_20261129'))
import d65_stream as d
from boundary_run import PILOT
from inputs import export as model_export, NATIVE_MODELS, fixture_root
sys.path.insert(0,str(repo/'results/zk60_agy_b6b_speed_20261129/j_stream'))
import run_j_matched_stream as j
work=Path(sys.argv[2]).resolve()
arm=sys.argv[1]
fix=fixture_root()
ids=(fix/'content.ids').read_text().strip().split(',')
assert len(ids)==52
if arm=='J':
 flag,profile,identity=j.J_FLAG,j.J_PROFILE,j.J_IDENTITY
else:
 assert arm=='W16R2'
 flag='--dev-w16r2-public-content-only'
 idrec=json.loads((PILOT/'native/c0.sexual.native.json').read_bytes())['verified']
 identity=idrec['trained_statement_identity']
 profile=json.loads((d.HERE/'D65_MATCHED_STREAM.json').read_bytes())['arms']['installed']['profile']

def each_role(build, role, count):
    prove=role=='prove'
    metal='metal' if prove else 'cpu'
    exe=root/('target-'+build+'-'+metal)/'release/examples/zk60_classify'
    path=work/build;path.mkdir(exist_ok=True)
    diag=path/(role+'-diagnostics');diag.mkdir()
    env={k:v for k,v in os.environ.items() if not k.startswith(('HL_','DYLD_','A26_FIXED_','D100_PHASE_FILE'))}
    env.update(d.NATIVE_SETTINGS,ZK60_MODELS=str(NATIVE_MODELS),HL_PB_ORACLE='0',HL_GPU='1' if prove else '0',
               HL_GPU_REQUIRED='0',HL_OWNER_PRIVATE_DIR=str(diag),HL_A28_SEAL_AHEAD='0',HL_B6B_FIRST_FOLD_SLOTS='1')
    # Native driver clocks and GPU timestamps are restricted to the diagnostic build.
    measured=build=='instrumented'
    env['HL_PB_TIMING']='1' if measured else '0'
    if measured:
        env['D100_PHASE_FILE']=str(path/(role+'.phases.tsv'))
        if prove:env['HL_A27_GPU_TRACE']=str(path/(role+'.device'))
    if not prove:
        for key in d.PROVER_ONLY_SETTINGS:env.pop(key,None)
    export=model_export('prove' if prove else 'verify')
    command='serve' if prove else 'check-serve'
    opts=['--witness-cache-gib','16'] if prove else ['--expect-statement',identity,'--min-bits','97']
    argv=[str(exe),command,'--export',str(export),'--tables',str(export/'token_io'),'--policies',d.POLICY,
          '--label',d.CONTEXT,'--lanes','1','--lane-threads','8' if prove else '4',*opts,flag]
    server=d.bench.NativeServer(argv,path/(role+'.log'),env)
    records=[]
    try:
        assert server.ready.wait(900) and server.start.get('run_profile')==profile and server.start['trained_statement_identity']==identity
        for i in range(count):
            q=path/f'pass-{i}';key=f'{role}-{i}';pub=q/'public/receipt'
            if prove:
                (q/'public').mkdir(parents=True)
                req=dict(id=key,content_file=str(fix/'content.ids'),policy=d.POLICY,chunk=0,seq_dir=str(fix/'activations/chunk'),out=str(pub),owner_dir=str(q/'owner'),log=str(q/'prove.log'))
            else:
                req=dict(id=key,policy=d.POLICY,expect_total=len(ids),content_file=str(fix/'content.ids'),chunks=[dict(artifact=str(pub),decommitment=str(q/'owner/input.dec'))],log=str(q/'verify.log'))
            cpu0=d.bench.cpu_seconds(server.p.pid)
            start=time.monotonic()
            end,ev=d.completed(d.response(server,req),server,'proved' if prove else 'checked',key)
            cpu1=d.bench.cpu_seconds(server.p.pid)
            assert cpu0 is not None and cpu1 is not None
            frames=sorted(pub.glob('segment-*.bin'))
            assert [f.name for f in frames]==[f'segment-{k:03}.bin' for k in range(28)]
            statement=Path(str(pub)+'.unverified-statement')/'statement.json' if prove else pub/'statement/statement.json'
            st=json.loads(statement.read_bytes())
            assert (st['run_profile'],st['trained_statement_identity'],st['content_length_n'],st['T'])==(profile,identity,len(ids),128)
            records.append(dict(index=i,role=role,start=start,end=end,wall_s=end-start,cpu_s=cpu1-cpu0,
                                service_s=ev['seconds'],statement_sha256=d.sha(statement),frames=len(frames),receipt_bytes=sum(f.stat().st_size for f in frames),status=ev['status']))
            print(arm,build,role,i,'ok',flush=True)
    finally:server.close()
    (path/(role+'.json')).write_text(json.dumps(records,indent=2)+'\n')
for build,n in [('reference',2),('instrumented',4)]:
    for role in ('prove','check'):each_role(build,role,n)
