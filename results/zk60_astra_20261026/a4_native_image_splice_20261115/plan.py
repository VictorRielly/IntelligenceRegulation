"""Authenticate the fixed image adapter and full public prompt layout; no native proof claim."""
import os
for k in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS']:os.environ[k]='1'
import datetime,hashlib,importlib.util,json,resource,struct
from fractions import Fraction
from pathlib import Path
import numpy as np
B=Path(__file__).resolve().parent
ROOT=B.parents[2]
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
    old=B.parent/'a4_norm16_text_20261105';comparison=old/'comparison';native=ROOT/'results/zk60_shieldstral_export_20261026/native_low_h24_t128';token=native/'token_io'
    prior=B.parent/'a4_native_projector_20261115';pack=json.loads((prior/'PACKAGE.json').read_text())
    for rel,e in pack['files'].items():assert sha(prior/rel)==e['sha256'],rel
    qualified=json.loads((prior/'RESULT.json').read_text());assert qualified['passed']
    complete=json.loads((comparison/'complete.json').read_text());assert sha(comparison/'plan.json')==complete['plan_sha256']
    plan=json.loads((comparison/'plan.json').read_text())
    assert sha(comparison/'bridge.json')==plan['bridge_sha256'];bridge=json.loads((comparison/'bridge.json').read_text())
    assert sha(token/'complete.json')==plan['token_tables_complete_sha256'];tc=json.loads((token/'complete.json').read_text())
    assert sha(native/'profile.json')==tc['profile_sha256']==plan['base_native_profile_sha256']
    for name in ['token_io.json','embedding_int16.bin']:assert sha(token/name)==tc['files'][name]
    tm=json.loads((token/'token_io.json').read_text());signs_path=native/'rotation_sign.bin';assert sha(signs_path)==tm['rotation']['sign_sha256']
    signs64=np.fromfile(signs_path,dtype='<f8');assert signs64.shape==(3072,) and np.isin(signs64,[-1.,1.]).all()
    pmeta=json.loads((B.parent/'a4_norm16_projector_20261105/profile.json').read_text());assert bridge['projector_unit']==pmeta['constants']['output_unit'] and bridge['decoder_unit']==tm['s_x_in_layer0']
    spec=importlib.util.spec_from_file_location('fixed_image_adapter_reference',old/'bridge.py');M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
    assert bridge==M.scale_spec(bridge['projector_unit'],bridge['decoder_unit'],1024)
    ratio=Fraction(bridge['projector_unit'])/Fraction(bridge['decoder_unit'])/32
    assert ratio==Fraction(bridge['exact_ratio_numerator'],bridge['exact_ratio_denominator']) and bridge['multiplier']==14463
    prompts=B.parent/'a4_integer_projector_20261104/comparison';assert sha(prompts/'complete.json')==plan['prompts_complete_sha256']
    pm=json.loads((prompts/'complete.json').read_text());rows={x['name']:x for x in pm['cases']}
    embedding=np.memmap(token/'embedding_int16.bin',dtype='<i2',mode='r',shape=(131072,3072))
    sources=[Path(__file__),old/'bridge.py',comparison/'complete.json',comparison/'plan.json',comparison/'bridge.json',native/'profile.json',
        token/'complete.json',token/'token_io.json',token/'embedding_int16.bin',signs_path,prompts/'complete.json',prior/'RESULT.json',prior/'PACKAGE.json']
    cases=[]
    for name,source_name in [('black','black'),('white','white'),('coordinates','black')]:
        p=prompts/source_name/'prompt.json';assert sha(p)==rows[source_name]['files']['prompt.json'];sources.append(p)
        prompt=json.loads(p.read_text());ids=np.array(prompt['ids'],dtype=np.int64);pos=M.image_positions(ids)
        assert pos.tolist()==prompt['image_positions'] and len(ids)==149
        public=np.asarray(embedding[ids]);case=next(c for c in qualified['cases'] if c['case']==name)
        cases.append(dict(case=name,prompt_source=source_name,prompt_path=str(p),prompt_sha256=sha(p),tokens=len(ids),image_tokens=len(pos),public_tokens=len(ids)-len(pos),
            image_positions=pos.tolist(),public_rows_sha256=hashlib.sha256(public.astype('<i2').tobytes()).hexdigest(),
            native_projector_output_sha256=case['output_sha256'],coordinates_prompt_note='reuse fixed black-case prompt as a numerical development fixture' if name=='coordinates' else None))
    h=1024*32768;full_multiplier=(1<<31)-1
    bounds=dict(hadamard_sum_abs=h,full_class_quotient_residual=h*full_multiplier+(1<<23)+32768*(1<<24)+((1<<24)-1),
        fixed_multiplier_quotient_residual=h*14463+(1<<23)+32768*(1<<24)+((1<<24)-1))
    assert bounds['full_class_quotient_residual']<1<<58
    result=dict(schema='astra-native-image-splice-preparation/1',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        status='authenticated adapter, exact scale and public prompt geometry only; native implementation pending',source_pins={str(p):sha(p) for p in sources},
        bridge=bridge,projector_unit_bits=struct.unpack('<Q',struct.pack('<d',bridge['projector_unit']))[0],
        decoder_unit_bits=struct.unpack('<Q',struct.pack('<d',bridge['decoder_unit']))[0],
        width=3072,blocks=3,hadamard_block=1024,image_rows=64,reference_native_profile_max_tokens=tm['T'],required_context_capability=256,
        padding_rule='preserve all149 real tokens and all break/end tokens; any T256 padding must be explicitly constrained',cases=cases,conditional_integer_bounds=bounds,
        next=['Implement native signed Hadamard sums, exact metadata/Q24 coefficient validation, Euclidean requantization and canonical image-token splice.',
            'Extend the qualified native encoder/projector stream without reference substitution; compare rotation, quotient/remainders and every149x3072 spliced word.',
            'Add missing/duplicated/reordered marker, wrong sign/coefficient, foreign public row, range and altered witness controls.',
            'Then implement committed projector/adapter and full T256-capable image/text proof; the installed T128 app is not qualified by these numerical checks.'],
        peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,native_proof=False,installed=False,task_quality_claim=False)
    (B/'PLAN.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['status','reference_native_profile_max_tokens','required_context_capability','conditional_integer_bounds','peak_rss_bytes']}))
if __name__=='__main__':main()
