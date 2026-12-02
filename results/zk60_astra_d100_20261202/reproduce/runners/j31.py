"""Run isolated J31 diagnostics or its two-lane stream in the admitted guard leaf."""
from pathlib import Path
import hashlib,json,os,subprocess as sp,sys
root=Path(__file__).resolve().parent
arm,work=sys.argv[1],Path(sys.argv[2])
assert arm in ('J31','stream') and os.environ['ZK60_GUARD_RUN_ID']
test='private_block::run::fork::tests::d100_j31::d100_j31_study'
for mode in (('reference','serial') if arm=='J31' else ('stream',)):
    acc='reference' if mode=='reference' else 'instrumented'
    binary=Path((root/(acc+'-test-bin')).read_text().strip())
    env={k:v for k,v in os.environ.items() if not k.startswith(('HL_','DYLD_','A26_FIXED_','D100_PHASE_'))}
    env.update(HL_GPU='1',HL_GPU_REQUIRED='1',HL_PB_ORACLE='0',HL_D100_MODE=mode,HL_D100_PER_SLOT='3',
               HL_D100_OUT=str(work/mode),HL_METAL_FUSED_RS='1',HL_METAL_SPARSE_FOLD='1',
               HL_B6B_WIDE_NTT='metal',HL_B6B_WIDE_COMMIT='metal',HL_B6B_FIRST_FOLD='metal',
               HL_B6B_FIRST_FOLD_SLOTS='1',RAYON_NUM_THREADS='8',HL_PB_TIMING='1' if mode=='serial' else '0')
    if mode=='serial':env['D100_PHASE_FILE']=str(work/(mode+'.phases.tsv'))
    if mode!='reference':env['HL_A27_GPU_TRACE']=str(work/(mode+'.device'))
    cmd=[binary,'--exact','--ignored','--nocapture','--test-threads=1',test]
    with (work/(mode+'.log')).open('x') as log:sp.run(cmd,cwd=work,env=env,stdout=log,stderr=sp.STDOUT,check=True)
    lines=[json.loads(s[5:]) for s in (work/(mode+'.log')).read_text().splitlines() if s.startswith('D100 ')]
    proof={v['request']:v for v in lines if v['event']=='proof_complete'}
    check={v['request']:v for v in lines if v['event']=='check_end'}
    assert len(proof)==(8 if mode=='stream' else 4) and len(check)==len(proof)
    assert len({p['receipt_id'] for p in proof.values()})==len(proof)
    for k,p in proof.items():
        v=check[k]
        assert v['accepted'] and v['frames']==34 and v['bytes']==p['bytes'] and v['receipt_id']==p['receipt_id']
    (work/(mode+'.events.json')).write_text(json.dumps(lines))
    print(mode,len(proof),'unique accepted receipts',flush=True)
