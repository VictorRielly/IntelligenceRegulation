"""One warm and one measured serial J31 proof; fail closed on differing readback."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

home=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve(strict=True)
assert os.environ.get('ZK60_GUARD_RUN_ID')
bin=Path((home/'profile/instrumented-test-bin').read_text().strip()).resolve(strict=True)
env={k:v for k,v in os.environ.items() if not k.startswith(('HL_','DYLD_','A26_FIXED_','D100_PHASE_','D101_AH_'))}
env.update(HL_GPU='1',HL_GPU_REQUIRED='1',HL_PB_ORACLE='0',HL_D100_MODE='serial',HL_D100_PER_SLOT='1',
           HL_D100_OUT=str(out/'serial'),HL_METAL_FUSED_RS='1',HL_METAL_SPARSE_FOLD='1',
           HL_B6B_WIDE_NTT='metal',HL_B6B_WIDE_COMMIT='metal',HL_B6B_FIRST_FOLD='metal',
           HL_B6B_FIRST_FOLD_SLOTS='1',RAYON_NUM_THREADS='8',HL_PB_TIMING='1',
           D100_PHASE_FILE=str(out/'serial.phases.tsv'),HL_A27_GPU_TRACE=str(out/'serial.device'),
           D101_AH_SUBPHASE=str(out/'subphases.tsv'))
with bin.open('rb') as f:
    sha=hashlib.file_digest(f,'sha256').hexdigest()
assert sha==(home/'binary.sha256').read_text().strip()
test='private_block::run::fork::tests::d100_j31::d100_j31_study'
with (out/'serial.log').open('x') as log:
    subprocess.run([bin,'--exact','--ignored','--nocapture','--test-threads=1',test],
                   cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
lines=(out/'serial.log').read_text().splitlines()
assert any('test result: ok. 1 passed; 0 failed' in v for v in lines)
events=[json.loads(s[5:]) for s in lines if s.startswith('D100 ')]
p={v['request']:v for v in events if v['event']=='proof_complete'}
c={v['request']:v for v in events if v['event']=='check_end'}
assert set(p)==set(c)=={0,1}
assert len({p[k]['receipt_id'] for k in p})==2
for k in (0,1):
    assert p[k]['wave']==c[k]['wave']==('warm' if k==0 else 'steady')
    assert c[k]['accepted'] and c[k]['frames']==34
    assert p[k]['bytes']==c[k]['bytes'] and p[k]['receipt_id']==c[k]['receipt_id']
assert (out/'subphases.tsv').stat().st_size>0
(out/'serial.events.json').write_text(json.dumps(events)+'\n')
print('J31 one warmup, one measurement, two uniquely reconstructed 34-frame receipts',flush=True)
