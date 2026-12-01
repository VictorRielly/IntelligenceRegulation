"""Versioned N16 normalization experiment; unchanged downstream numeric classes."""
from dataclasses import replace
from pathlib import Path
import json, math, sys
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'a4_integer_encoder_20261104'))
import encoder as E

norm16, NORM_SOURCE=E.adapted(E.tc.i_norm,[
    ('q, -127, 127, seq0, clamp=clamp','q, -32767, 32767, seq0, clamp=clamp')])
block16, BLOCK_SOURCE=E.adapted(E.tc.i_block,[
    ('tri = np.tril(np.ones((T, T), dtype=bool))','tri = np.ones((T, T), dtype=bool)')],{'i_norm':norm16})

def bounds(p,width=1024):
    dmax=math.isqrt(int(p.ceps)+width*32768**2)
    numerator=2*32768*128*max(p.cn_a,p.cn_m)+(dmax<<p.tn)
    assert p.ceps>=1 and p.tn>=0 and p.cn_a>0 and p.cn_m>0
    assert width*32768**2+p.ceps<2**63 and numerator<2**63
    assert 2*(dmax<<p.tn)<2**p.norm_wrho
    assert width*32768*128<2**53
    return {'normalization_numerator_bound':numerator,'normalization_sum_square_bound':width*32768**2+p.ceps,
            'normalization_divisor_bound':2*(dmax<<p.tn),'weight_dot_absolute_sum_bound':width*32768*128,
            'integer_arithmetic_safe':True,'float64_products_exact_under_bounds':True}

def lift(p):
    q=replace(p,cn_a=p.cn_a*256,cn_m=p.cn_m*256,sh_qkv=p.sh_qkv+8,
              sh_g=p.sh_g+8,sh_u=p.sh_u+8,_mats={})
    bounds(q,p.wq.shape[1])
    return q

def load_profile(meta):
    with np.load(meta['source_parameters_path'],allow_pickle=False) as z:
        return E.tc.LayerInt(**{k:z[k] for k in z.files},**meta['constants'])

def run_integer(x,p,trace=None):
    x=np.asarray(x)
    if x.shape!=(256,1024) or x.dtype.kind not in 'iu' or x.min() < -32768 or x.max()>32767:
        raise ValueError('canonical integer input')
    bounds(p)
    rec=E.StrictRecorder(1)
    value=block16(x.astype(np.int64)[None],p,E.rope(),rec,clamp=False,trace=trace,g=E.GEO)[0]
    assert value.min()>=-32768 and value.max()<=32767 and not any(rec.first)
    return value.astype(np.int16),rec
