"""Authenticate the fixed N16 projector and derive native geometry/bounds; no proof claim."""
import os
for k in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS']:os.environ[k]='1'
import datetime,hashlib,json,resource,sys
from pathlib import Path
import numpy as np
B=Path(__file__).resolve().parent
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
    prev=B.parent/'a4_norm16_projector_20261105';base=B.parent/'a4_integer_projector_20261104'
    profile=prev/'profile.json';meta=json.loads(profile.read_text());audit=json.loads((prev/'audit.json').read_text())
    assert audit['status']=='pass' and sha(profile)==audit['profile_sha256']
    params=Path(meta['source_parameters_path']);assert sha(params)==meta['source_parameters_sha256']
    original=Path(meta['source_profile_path']);assert sha(original)==meta['source_profile_sha256']
    sys.path.insert(0,str(prev));import projector16 as P
    old=json.loads(original.read_text())['constants'];c=meta['constants'];assert c==P.lift_constants(old)
    assert c['input_unit']==2.0**-1
    assert [c['cn'],c['tn'],c['ceps'],c['merge']['shift'],c['linear1']['shift'],c['linear2']['shift']]==[1024,2,1,16,10,9]
    geometry={'gamma':(1024,),'merger':(1024,4096),'linear1':(3072,1024),'linear2':(3072,3072),'activation':(256,)}
    tables={}
    with np.load(params,allow_pickle=False) as z:
        assert set(z.files)==set(geometry)
        for key,shape in geometry.items():
            a=z[key];assert a.shape==shape
            assert a.dtype==(np.int16 if key=='activation' else np.int8)
            assert a.min()>=(-32768 if key=='activation' else -127)
            tables[key]=dict(shape=list(shape),dtype=str(a.dtype),min=int(a.min()),max=int(a.max()))
        assert int(z['activation'][128])==0,'literal GELU zero needed for padded channels'
    # Complete channel/patch ordering check, with a valid full-I16 test vector.
    idx=np.arange(256*1024).reshape(256,1024)
    actual=idx.reshape(8,2,8,2,1024).transpose(0,2,4,1,3).reshape(64,4096)
    rows=np.arange(64)[:,None];cols=np.arange(4096)[None,:]
    want=((2*(rows//8)+(cols%4)//2)*16+2*(rows%8)+cols%2)*1024+cols//4
    assert np.array_equal(actual,want) and np.array_equal(np.sort(actual.ravel()),np.arange(256*1024))
    words=(idx%65536)-32768;assert np.array_equal(P.merge16(words),words.ravel()[want])
    d=(1<<24)-1;q=32768;eps=(1<<40)-1;limb=(1<<24)-1
    bounds=dict(isqrt_lower=1024*q*q+eps+d*d+limb,isqrt_upper=4*d,
        norm_quotient=2*q*127*(1<<20)+(d<<2)+2*(d<<2)*q+limb,
        merge_quotient=4096*q*127+(1<<15)+128*(1<<16)+((1<<16)-1),
        linear1_quotient=1024*128*127+(1<<15)+128*(1<<16)+((1<<16)-1),
        linear2_padded_quotient=4096*q*127+(1<<23)+q*(1<<24)+((1<<24)-1))
    assert all(0<v<1<<50 for v in bounds.values())
    sources=[Path(__file__),profile,prev/'audit.json',prev/'projector16.py',original,params,base/'projector.py',
        B.parent/'a4_integer_frontend_v2_20261104/frontend.py',
        B.parent/'a4_norm16_text_20261105/bridge.py',B.parent/'a4_native_encoder_chain_20261115/RESULT.json']
    result=dict(schema='astra-native-projector-preparation/1',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        status='authenticated metadata, merge permutation and conditional bounds only; native implementation/proof pending',
        source_pins={str(p):sha(p) for p in sources},tables=tables,
        calibration_digest=hashlib.sha256(profile.read_bytes()+original.read_bytes()).hexdigest(),
        input=dict(tokens=256,width=1024,scale=-1,signed_bits=16),
        output=dict(tokens=64,width=3072,padded_width=4096,signed_bits=16,unit=c['output_unit'],endpoint_scale='raw integers; bind exact unit metadata for adapter'),
        constants={k:v for k,v in c.items() if k!='norm_fold'},merge_permutation_words=262144,
        merge_formula='merged[r,4*c+2*dy+dx] = norm[(2*(r//8)+dy)*16+2*(r%8)+dx,c]',
        conditional_integer_residual_bounds=bounds,largest_bound=max(bounds.values()),
        proof_caveats=['Eliminate field DSQ using its square constraint before lifting the isqrt residual to integers.',
            'Prove all I16/N16 ranges including -32768 for projector norm; encoder norm excludes it.',
            'Prove channel padding and merge permutation; final width3072 must not silently become4096 active channels.',
            'Bind literal GELU table, all trained weights/scalars and arbitrary output unit; image adapter is a separate relation.'],
        next=['Implement bounded native N16 norm, patch merge, three exact matrix products and GELU table lookup.',
            'Compare every word with unchanged Projector16 reference using complete native encoder outputs on black/white/coordinates.',
            'Add coherent local relation controls, then committed projector stage and signed-Hadamard/Q24 scale/splice stage.'],
        peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,native_proof=False,installed=False,task_quality_claim=False)
    (B/'PLAN.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['status','merge_permutation_words','largest_bound','peak_rss_bytes','native_proof']}))
if __name__=='__main__':main()
