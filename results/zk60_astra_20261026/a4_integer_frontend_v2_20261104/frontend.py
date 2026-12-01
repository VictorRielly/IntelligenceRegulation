"""Candidate integer patch embedding and N16 pre-norm; no native proof.

Implements multimodal DESIGN 2.4: raw RGB8 patches, normalization folded into
public int8 weights and an integer bias, half-up requantization, then integer
isqrt RMSNorm. All execution values are checked, never clamped. The rest of
the vision encoder/projector is not implemented by this module.
"""
from dataclasses import dataclass
import math
import numpy as np


def rounded(x):
    return np.floor(np.asarray(x, dtype=np.float64) + .5).astype(np.int64)


def exponent_for(bound, limit):
    if not math.isfinite(bound) or bound < 0 or limit <= 0:
        raise ValueError('invalid scale bound')
    return math.ceil(math.log2(bound / limit)) if bound else -20


def require_words(a, lo, hi, name):
    a = np.asarray(a)
    if a.dtype.kind not in 'iu' or (a.size and (np.any(a < lo) or np.any(a > hi))):
        raise ValueError(name + ' word domain')
    return a.astype(np.int64)


def patches(canvas):
    if not isinstance(canvas, bytes) or len(canvas) != 224 * 224 * 3:
        raise ValueError('expected canonical RGB8 canvas')
    return np.frombuffer(canvas, np.uint8).reshape(16,14,16,14,3).transpose(0,2,4,1,3).reshape(256,588)


def exact_product(a, w):
    a = require_words(a, 0, 255, 'pixels')
    w = require_words(w, -127, 127, 'weights')
    if a.ndim != 2 or w.ndim != 2 or a.shape[1] != w.shape[1]:
        raise ValueError('matrix geometry')
    # Every product and every possible partial sum is an exact FP64 integer.
    if a.shape[1] * 255 * 127 >= 2**53:
        raise OverflowError('exact BLAS bound')
    return (a.astype(np.float64) @ w.astype(np.float64).T).astype(np.int64)


def requant(acc, bias, shifts):
    acc = require_words(acc, -(1<<40), (1<<40)-1, 'accumulator')
    bias = require_words(bias, -(1<<31), (1<<31)-1, 'bias')
    shifts = require_words(shifts, 0, 16, 'requant shift')
    if acc.ndim != 2 or bias.shape != (acc.shape[1],) or shifts.shape != bias.shape:
        raise ValueError('requant geometry')
    den = np.left_shift(np.ones_like(shifts), shifts)
    centered = acc + bias + den//2
    q = centered // den
    rem = centered - q * den
    require_words(q, -32768, 32767, 'patch output')
    if np.any(rem < 0) or np.any(rem >= den) or np.any(rem >= 1<<16):
        raise ValueError('patch remainder')
    return q, rem


def norm(x, gamma, cn, tn, ceps):
    x = require_words(x, -32768, 32767, 'norm input')
    gamma = require_words(gamma, -127, 127, 'norm gamma')
    if (x.ndim != 2 or gamma.shape != (x.shape[1],) or x.shape[1] != 1024
            or type(cn) is not int or not 1 <= cn <= 1<<20
            or type(tn) is not int or not 0 <= tn <= 2
            or type(ceps) is not int or not 1 <= ceps < 1<<40):
        raise ValueError('norm constants/geometry')
    ss = (x*x).sum(-1) + ceps
    d = np.fromiter((math.isqrt(int(v)) for v in ss), np.int64, count=len(ss))
    a1, a2 = ss-d*d, (d+1)*(d+1)-1-ss
    if (np.any(d < 1) or np.any(d >= 1<<24) or np.any(a1 < 0)
            or np.any(a2 < 0) or np.any(a1 >= 1<<24) or np.any(a2 >= 1<<24)):
        raise ValueError('isqrt witness domain')
    dv = (d << tn)[:,None]
    num = 2*x*gamma*cn + dv
    den = 2*dv
    q = num//den
    rho = num-q*den
    sigma = den-1-rho
    require_words(q, -32768, 32767, 'N16 output')
    if np.any(rho < 0) or np.any(sigma < 0) or np.any(rho >= 1<<24) or np.any(sigma >= 1<<24):
        raise ValueError('N16 remainder window')
    return q, {'denominator':d,'sqrt_lower':a1,'sqrt_upper':a2,'rho':rho,'sigma':sigma}


@dataclass
class Profile:
    words: np.ndarray
    bias: np.ndarray
    weight_exponents: np.ndarray
    shifts: np.ndarray
    gamma: np.ndarray
    patch_exponent: int
    output_exponent: int
    cn: int
    tn: int
    ceps: int
    bounds: dict

    def forward(self, canvas):
        pixel = patches(canvas)
        acc = exact_product(pixel, self.words)
        conv, remainder = requant(acc, self.bias, self.shifts)
        output, trace = norm(conv, self.gamma, self.cn, self.tn, self.ceps)
        return output.astype(np.int16), {'accumulator':acc,'conv':conv,'remainder':remainder,**trace}

    def decode(self, output):
        return (require_words(output,-32768,32767,'output') * 2.0**self.output_exponent).astype(np.float32)


def calibrate(weight, gamma, processor):
    """Derive range constants from all RGB8 values, without sample selection.

    Power-of-two row scales preserve one common patch-output unit. These row
    shifts and the public bias need a future native relation/profile review.
    This first candidate is not the final LOW/c2 encoder calibration.
    """
    weight=np.asarray(weight,dtype=np.float64);gamma=np.asarray(gamma,dtype=np.float64)
    if weight.shape!=(1024,3,14,14) or gamma.shape!=(1024,) or not np.isfinite(weight).all() or not np.isfinite(gamma).all():
        raise ValueError('checkpoint tensor shape/value')
    mean=np.asarray(processor['image_mean'],np.float64)
    std=np.asarray(processor['image_std'],np.float64)
    factor=float(processor['rescale_factor'])
    if mean.shape!=(3,) or std.shape!=(3,) or not np.isfinite(mean).all() or not np.isfinite(std).all() or np.any(std<=0) or not math.isfinite(factor) or factor<=0:
        raise ValueError('processor constants')
    folded=(weight*(factor/std)[None,:,None,None]).reshape(1024,588)
    real_bias=-(weight*(mean/std)[None,:,None,None]).sum((1,2,3))
    exponents=np.array([exponent_for(float(np.max(np.abs(row))),127) for row in folded],np.int64)
    if np.any(exponents < -40) or np.any(exponents > 16):raise ValueError('weight scale outside candidate domain')
    scales=np.exp2(exponents)
    words=rounded(folded/scales[:,None]);require_words(words,-127,127,'quantized weights')
    # Quantize the *centered* affine map. Deriving the bias from the original
    # float weights leaves sum((Wq-W)*mean/factor) at a near-zero image patch;
    # the following RMSNorm amplifies that DC error. This uses only the fixed
    # processor mean, with no image statistics or verdict fitting. It still
    # executes the same raw-U8 matmul plus a public int32 bias.
    channel_sums=words.reshape(1024,3,196).sum(2)
    bias=rounded(-(channel_sums@(mean/factor)))
    require_words(bias,-(1<<31),(1<<31)-1,'quantized bias')
    low=255*np.minimum(words,0).sum(1)+bias
    high=255*np.maximum(words,0).sum(1)+bias
    maximum=np.maximum(np.abs(low),np.abs(high))
    patch_exp=max(int(exponents.max()),exponent_for(float(np.max(maximum*scales)),32766))
    shifts=patch_exp-exponents
    if np.any(shifts>16):raise ValueError('patch requant exceeds two remainder bytes')
    den=np.left_shift(np.ones_like(shifts),shifts)
    lowq=(low+den//2)//den;highq=(high+den//2)//den
    require_words(lowq,-32768,32767,'analytic low');require_words(highq,-32768,32767,'analytic high')
    ceps=max(1,int(rounded(1024*1e-5/2.0**(2*patch_exp))))
    ge=exponent_for(float(np.max(np.abs(gamma))),127)
    g=rounded(gamma/2.0**ge);require_words(g,-127,127,'gamma')
    # |x_i| / floor(sqrt(sum x²+Ceps)) < 2. Use that universal bound,
    # including integer isqrt's error, instead of fitting observed norm maxima.
    output_exp=exponent_for(4*math.sqrt(1024)*float(np.max(np.abs(gamma))),32766)
    tn=2;cn=int(rounded(math.sqrt(1024)*2.0**(ge-output_exp+tn)))
    if not 1<=cn<=1<<20:raise ValueError('norm numerator outside candidate range')
    norm_bound=2*int(np.abs(g).max())*cn/2**tn+.5
    if norm_bound>32767:raise ValueError('analytic N16 output bound')
    conv_max=np.maximum(np.abs(lowq),np.abs(highq))
    max_d=math.isqrt(int(sum(int(v)**2 for v in conv_max))+ceps)
    if 2*(max_d<<tn)>1<<24:raise ValueError('analytic N16 remainder bound')
    return Profile(words.astype(np.int8),bias,exponents,shifts,g.astype(np.int8),patch_exp,output_exp,cn,tn,ceps,
        {'method':'full RGB8 hypercube; independent per-output extrema; no empirical exclusions',
         'bias_rule':'quantized weight map centered at fixed processor mean; half-up integer bias',
         'patch_low':lowq.tolist(),'patch_high':highq.tolist(),'patch_absmax':int(conv_max.max()),
         'norm_denominator_max':max_d,'norm_output_abs_bound':norm_bound,
         'norm_remainder_exclusive_bound':2*(max_d<<tn),
         'represented_eps':ceps*2.0**(2*patch_exp)/1024,
         'gamma_scale_exponent':ge,'folded_float_max_abs':float(np.abs(folded).max()),
         'weight_max_abs_error':float(np.abs(words*scales[:,None]-folded).max()),
         'bias_max_abs_error':float(np.abs(bias*scales-real_bias).max())})
