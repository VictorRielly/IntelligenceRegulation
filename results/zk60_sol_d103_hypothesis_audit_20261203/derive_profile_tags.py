"""Independent, single-chunk BLAKE3 derive_key readback for public profile strings."""
import re
import struct
from pathlib import Path

IV = [0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19]
PERM = [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]
COMBOS=[(0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14)]
MASK=(1<<32)-1
def rot(v,r): return (v>>r | v<<(32-r))&MASK
def compress(cv,b,flags):
    m=struct.unpack('<16I',b.ljust(64,b'\0'))
    s=list(cv)+IV[:4]+[0,0,len(b),flags]
    for _ in range(7):
        for j,(a,c,d,e) in enumerate(COMBOS):
            s[a]=(s[a]+s[c]+m[2*j])&MASK
            s[e]=rot(s[e]^s[a],16)
            s[d]=(s[d]+s[e])&MASK
            s[c]=rot(s[c]^s[d],12)
            s[a]=(s[a]+s[c]+m[2*j+1])&MASK
            s[e]=rot(s[e]^s[a],8)
            s[d]=(s[d]+s[e])&MASK
            s[c]=rot(s[c]^s[d],7)
        m=[m[i] for i in PERM]
    return [s[i]^s[i+8] for i in range(8)]
def single_chunk(b,cv=IV,flags=0):
    assert len(b)<=1024
    blocks=[b[i:i+64] for i in range(0,len(b),64)] or [b'']
    for i,block in enumerate(blocks):
        cv=compress(cv,block,flags|(1 if i==0 else 0)|(10 if i==len(blocks)-1 else 0))
    return struct.pack('<8I',*cv)
def derive(ctx,p):
    k=single_chunk(ctx.encode(),flags=32)
    return single_chunk(p.encode(),struct.unpack('<8I',k),64)

assert single_chunk(b'').hex()=='af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262'
root=Path('ops/zkp-mvp/gpu-metal')
rust=(root/'zkp-core/src/hashtag.rs').read_text()
shape=(root/'hashline/src/private_block/shape.rs').read_text()
roles=['TRANSCRIPT','COLUMN','LEAF','NODE']
def val(src,name): return re.search(r'\bconst '+name+r': &str = "([^"]+)";',src)[1]
contexts=[val(rust,'CTX_'+r) for r in roles]
for var,tag in [('RUNG_G','g'),('M125','m')]:
    for role,ctx in zip(roles,contexts):
        expected=re.search(r'hex\('+tag+r'\.'+role.lower()+r'_key\(\)\.expect\("keyed"\)\), "([0-9a-f]{64})"',rust)[1]
        assert derive(ctx,val(rust,var)).hex()==expected,(role,var)
print('profile_family\tshape_profile\ttranscript_hex\tcolumn_hex\tleaf_hex\tnode_hex')
for label,ident in [('r13','R13_SHIELD_T128_H24'),('w16r2','W16R2_SHIELD_T128_H24')]:
    p=val(shape,ident)
    keys=[derive(ctx,p) for ctx in contexts]
    assert len(set(keys))==4 and len({x[0] for x in keys})==4
    print(label,p,*(k.hex() for k in keys),sep='\t')
