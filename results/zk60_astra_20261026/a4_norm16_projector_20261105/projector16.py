"""Projector N16 normalization with fixed weights and compensated merge shift."""
from copy import deepcopy
from pathlib import Path
import math,sys
import numpy as np

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'a4_integer_projector_20261104'
sys.path.insert(0,str(BASE))
import projector as P

def merge16(x,rows=16,cols=16):
    x=P.require_words(x,-32768,32767,'N16 merge input')
    if x.ndim!=2 or rows<=0 or cols<=0 or rows%2 or cols%2 or x.shape[0]!=rows*cols:
        raise ValueError('merge geometry')
    return x.reshape(rows//2,2,cols//2,2,x.shape[1]).transpose(0,2,4,1,3).reshape(rows*cols//4,-1)

def lift_constants(old):
    c=deepcopy(old)
    c['cn']*=256
    c['norm_unit']/=256
    c['merge']['input_unit']/=256
    c['merge']['shift']+=8
    if not 1<=c['cn']<=2**20 or not 0<=c['merge']['shift']<=c['merge']['remainder_bits']==16:
        raise ValueError('N16 coefficient or compensated shift does not fit unchanged windows')
    maximum_d=math.isqrt(1024*32768**2+c['ceps'])
    if 2*32768*127*c['cn']+(maximum_d<<c['tn'])>=2**63 or 4096*32768*127>=2**53:
        raise OverflowError('N16 arithmetic bound')
    assert c['merge']['input_unit']*c['merge']['weight_unit']*2**c['merge']['shift']==old['merge']['output_unit']
    return c

class Projector16(P.Projector):
    def forward(self,x):
        c=self.constants
        x=P.require_words(x,-32768,32767,'projector input')
        if x.shape!=(256,1024):raise ValueError('canonical projector geometry')
        y,nt=P.norm(x,self.gamma,c['cn'],c['tn'],c['ceps'])
        merged=merge16(y)
        z,mt=P.product(merged,self.merger,c['merge']['shift'],16,8,16)
        g,lt=P.product(z,self.linear1,c['linear1']['shift'],8,8,16)
        a=self.activation[g+128].astype(np.int64)
        output,ot=P.product(a,self.linear2,c['linear2']['shift'],16,16,24)
        trace={'input':x.astype(np.int16),'norm':y.astype(np.int16),'merged':merged.astype(np.int16),
               'merge_output':z.astype(np.int8),'linear1_output':g.astype(np.int8),
               'activated':a.astype(np.int16),'output':output.astype(np.int16)}
        for prefix,values in [('norm',nt),('merge',mt),('linear1',lt),('linear2',ot)]:
            trace.update({prefix+'_'+name:value for name,value in values.items()})
        return output.astype(np.int16),trace
