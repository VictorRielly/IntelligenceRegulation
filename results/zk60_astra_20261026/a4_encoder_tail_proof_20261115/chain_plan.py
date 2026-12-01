"""Authenticate all 24 layer tables/units and derive the next complete-chain topology."""
import os
for key in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS']:os.environ[key]='1'
import datetime,hashlib,json,math,resource
from pathlib import Path
import numpy as np
B=Path(__file__).resolve().parent
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
    base=B.parent/'a4_norm16_encoder_20261105/baseline_n16';pins={}
    def pin(p,want=None):
        p=Path(p);h=sha(p);assert want is None or h==want,str(p);pins[str(p)]=h;return h
    reference=B.parent/'a4_attention_proof_20261114/NEXT_STAGE.json'
    pin(reference,'b18587c5235cfc4f1847762a80a760ba8cf49719e7791c4069e9e76b7443caf5')
    for p,h in json.loads(reference.read_text())['source_pins'].items():pin(p,h)
    complete=json.loads((base/'complete.json').read_text())
    shapes={**{k:(1024,1024) for k in ['wq','wk','wv','wo']},'gamma_a':(1024,),'gamma_m':(1024,),
            'wg_t':(1024,4096),'wu_t':(1024,4096),'wd_t':(4096,1024),'exp':(256,),'act':(256,)}
    layers=[];previous=-11;stages=[dict(index=0,kind='frontend',input_edge=0,output_edge=1)]
    edges=[dict(index=0,kind='pixel-endpoint',words=262144,commitment_rows=69,scale=0),
           dict(index=1,kind='X0-boundary',words=262144,commitment_rows=70,scale=-11)]
    for i in range(24):
        folder=base/f'layer_{i:02d}';cp=folder/'complete.json';pin(cp,complete['layer_records'][f'layer_{i:02d}/complete.json'])
        c=json.loads(cp.read_text());assert c['layer']==i
        mp=folder/'parameters.json';pin(mp,c['parameters_sha256']);m=json.loads(mp.read_text())
        pin(m['source_parameters_path'],m['source_parameters_sha256']);pin(m['source_metadata_path'],m['source_metadata_sha256'])
        scales=[round(math.log2(m[k])) for k in ['input_unit','output_unit']]
        assert all(2.**s==m[k] for s,k in zip(scales,['input_unit','output_unit']))
        assert scales[0]==previous;previous=scales[1];v=m['constants']
        assert scales[1]==scales[0]+v['sh_r2'] and 0<=v['sh_r2']<=7
        assert 1<=v['cn_a']<=2**20 and 1<=v['cn_m']<=2**20 and 0<=v['tn']<=2 and 1<=v['ceps']<2**40
        assert v['norm_wrho']==24 and v['sh_rope']==v['f_ro']==7 and v['f_e']==9 and v['f_p']==12
        assert all(0<=v[k]<=16 for k in ['sh_qkv','sh_s','sh_o','sh_ao','sh_g','sh_u','sh_h','sh_z'])
        tables={}
        with np.load(m['source_parameters_path'],allow_pickle=False) as z:
            assert set(z.files)==set(shapes)
            for name,shape in shapes.items():
                a=z[name];assert a.shape==shape and a.dtype.kind in 'iu'
                lo,hi=int(a.min()),int(a.max())
                if name=='exp':assert lo>=0 and hi<=512 and a[0]==512 and np.all(a[1:]<=a[:-1])
                elif name=='act':assert -32767<=lo<=hi<=32767
                else:assert -127<=lo<=hi<=127
                tables[name]=dict(shape=list(shape),dtype=str(a.dtype),min=lo,max=hi)
        cal=hashlib.sha256(mp.read_bytes()+Path(m['source_metadata_path']).read_bytes()).hexdigest()
        layers.append(dict(layer=i,input_scale=scales[0],output_scale=scales[1],calibration_digest=cal,constants=v,tables=tables))
        for offset,kind in enumerate(['norm-QKVX','attention-OX','encoder-tail']):
            stage=1+3*i+offset;stages.append(dict(index=stage,layer=i,kind=kind,input_edge=stage,output_edge=stage+1))
        edges.extend([dict(index=3*i+2,kind='QKVX-boundary',words=1048576,commitment_rows=262,scale=0,layer=i),
                      dict(index=3*i+3,kind='OX-boundary',words=524288,commitment_rows=134,scale=0,layer=i),
                      dict(index=3*i+4,kind='output-endpoint' if i==23 else 'next-X-boundary',words=262144,
                           commitment_rows=69 if i==23 else 70,scale=scales[1],layer=i)])
    assert len(stages)==73 and len(edges)==74
    assert [x['index'] for x in stages]==list(range(73)) and [x['index'] for x in edges]==list(range(74))
    assert all(s['input_edge']==s['index'] and s['output_edge']==s['index']+1 for s in stages)
    pin(Path(__file__));pin(B/'SOURCES.json')
    result=dict(schema='astra-full-encoder-chain-plan/1',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        status='metadata/table-domain/topology audit only; 73-stage proof not implemented or qualified',
        source_pins=pins,layers=layers,stages=stages,edges=edges,
        rescale_layers=[dict(layer=x['layer'],input_scale=x['input_scale'],output_scale=x['output_scale']) for x in layers if x['input_scale']!=x['output_scale']],
        verified_layers=24,stage_count=73,root_count=74,internal_boundaries=72,first_input_scale=-11,final_output_scale=previous,
        required_work=['Generalize run statement/frame ordinals and model vector to all73 stages; absorb all74 roots/specs before stage challenges.',
                       'Retain one two-site joint opening per internal edge; tail output mask64 fits next-layer70-row X boundary.',
                       'Require per-layer calibration identities and explicit X unit continuity; never reuse hardcoded -11 after layer13.',
                       'Stream/recompute per-layer witness planes; keep all prepared boundary roots/owners but avoid retaining every A/H witness.',
                       'Authenticate original complete reference at every layer on retained canvases, including previously untested coordinates canvas.',
                       'Stream frame verification and record ordinal/digest/trailer chain without creating multi-gigabyte duplicate fixture archives.',
                       'Controls must include foreign/missing/reordered layer frames/models, swapped boundaries and wrong scale at both transitions.',
                       'Then implement/projector/splice and end-to-end image proof; actual task quality, privacy, composed soundness and Lean remain open.'],
        peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,native_proof=False,task_quality_claim=False)
    (B/'NEXT_CHAIN_PLAN.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['verified_layers','stage_count','root_count','internal_boundaries','rescale_layers','peak_rss_bytes','native_proof']}))
if __name__=='__main__':main()
