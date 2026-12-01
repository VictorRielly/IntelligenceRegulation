"""Development integer image-to-decoder basis, scale and public-row splice.

An explicit public signed Hadamard sum and Q24 rational scale approximate the
decoder's real input unit. This is a new adapter relation, not native adoption.
"""
from fractions import Fraction
import math

import numpy as np


def words(value, lo, hi, name):
    value = np.asarray(value)
    if value.dtype.kind not in "iu" or not value.size or np.any(value < lo) or np.any(value > hi):
        raise ValueError(name+" word domain")
    return value.astype(np.int64)


def hadamard_sum(value, signs, block=1024):
    x = words(value,-32768,32767,"projector output")
    signs = words(signs,-1,1,"rotation signs")
    if (x.ndim != 2 or signs.shape != (x.shape[1],) or np.any(abs(signs) != 1)
            or type(block) is not int or block < 1 or block & (block-1) or x.shape[1] % block):
        raise ValueError("rotation geometry/signs")
    if block*32768 >= 2**31:
        raise ValueError("rotation sum bound")
    shape=x.shape
    result=(x*signs).reshape(-1,x.shape[1]//block,block)
    step=1
    while step < block:
        view=result.reshape(-1,x.shape[1]//block,block//(2*step),2,step)
        lo,hi=view[...,0,:].copy(),view[...,1,:].copy()
        view[...,0,:],view[...,1,:]=lo+hi,lo-hi
        step*=2
    return result.reshape(shape)


def scale_spec(projector_unit, decoder_unit, block=1024):
    if (not math.isfinite(projector_unit) or projector_unit <= 0 or not math.isfinite(decoder_unit)
            or decoder_unit <= 0 or type(block) is not int or block < 1 or math.isqrt(block)**2 != block):
        raise ValueError("bridge scale")
    ratio=Fraction(projector_unit)/Fraction(decoder_unit)/math.isqrt(block)
    scaled=ratio*2**24
    multiplier=(2*scaled.numerator+scaled.denominator)//(2*scaled.denominator)
    if not 1 <= multiplier < 2**31 or block*32768*multiplier+2**23 >= 2**63:
        raise ValueError("bridge multiplier/bound")
    return {"schema":"integer-image-splice/1", "projector_unit":projector_unit,"decoder_unit":decoder_unit,
            "block":block,"shift":24,"multiplier":multiplier,
            "exact_ratio_numerator":ratio.numerator,"exact_ratio_denominator":ratio.denominator,
            "coefficient_abs_error":float(abs(ratio-Fraction(multiplier,2**24))),
            "rule":"round_half_up(signed_Hadamard_sum * multiplier / 2^24); no intermediate rounding",
            "native_profile_adopted":False}


def convert(value, signs, spec):
    expected=scale_spec(spec["projector_unit"],spec["decoder_unit"],spec["block"])
    if spec != expected:
        raise ValueError("bridge scale specification changed")
    rotated=hadamard_sum(value,signs,spec["block"])
    numerator=rotated*spec["multiplier"]+2**23
    quotient,remainder=np.divmod(numerator,2**24)
    words(quotient,-32768,32767,"decoder image")
    if np.any(remainder < 0) or np.any(remainder >= 2**24):
        raise ValueError("bridge remainder")
    return quotient.astype(np.int16),{"rotation_sum":rotated,"remainder":remainder}


def image_positions(ids):
    ids=words(ids,0,131071,"token IDs")
    if ids.ndim != 1 or not 72 < len(ids) <= 256:
        raise ValueError("image prompt extent")
    positions=np.flatnonzero(ids==10)
    if len(positions)!=64:
        raise ValueError("image position count")
    start=int(positions[0])
    expected=([10]*8+[12])*7+[10]*8+[13]
    if ids[start:start+72].tolist()!=expected or np.count_nonzero(ids==12)!=7 or np.count_nonzero(ids==13)!=1:
        raise ValueError("image token layout")
    return positions


def splice(token_rows, ids, positions, image_rows):
    token_rows=words(token_rows,-32768,32767,"public embeddings")
    image_rows=words(image_rows,-32768,32767,"image embeddings")
    actual=image_positions(ids)
    if (token_rows.ndim!=2 or token_rows.shape[0]!=len(ids) or image_rows.shape!=(64,token_rows.shape[1])
            or list(positions)!=actual.tolist()):
        raise ValueError("splice geometry/positions")
    result=token_rows.copy()
    result[actual]=image_rows
    return result.astype(np.int16)
