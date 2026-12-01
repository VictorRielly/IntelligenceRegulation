"""Independent PCS opening checks with a caller-authenticated row basis.

The enclosing D78 gate must derive all claims, roots, geometry and hash keys
from its authenticated statement/definitions. This component checks one
opening; it is not a run, joint-view rank or privacy acceptance by itself.
"""
from dataclasses import dataclass
import struct

from d78_capture_program159 import P, ZERO, ONE, add, mul, complement, field
from d78_public_transcript186 import require, digest_bytes


def natural(value,maximum,label):
    require(type(value) is int and 0 <= value <= maximum,label)
    return value


@dataclass(frozen=True)
class Geometry:
    log_cols:int
    inv_rate:int
    checks:int
    q_pad:int
    rows:int
    encoding:str

    @property
    def n(self):return 1 << self.log_cols

    @property
    def nn(self):return self.n*self.inv_rate

    def validate(self):
        natural(self.log_cols,16,"PCS row log")
        natural(self.inv_rate,16,"PCS inverse rate")
        require(self.inv_rate>1 and self.inv_rate&(self.inv_rate-1)==0,"PCS power-of-two rate")
        require(0<self.checks<=4096 and type(self.checks)is int,"PCS check count")
        require(type(self.q_pad)is int and self.checks<=self.q_pad<=self.nn-self.n,"PCS pad budget")
        require(type(self.rows)is int and 0<self.rows<=65536,"PCS rows")
        require(self.encoding in ("Coefficients","Evaluations"),"trusted PCS row basis")


def eq_weights(point):
    out=[ONE]
    for value in point:
        r=field(value)
        out=[term for w in out for term in (mul(w,complement(r)),mul(w,r))]
    return out


def part_weights(part,geometry):
    require(type(part)is dict and set(part)=={"offset","log_size","coefficient","point"},"PCS part grammar")
    n,rows=geometry.n,geometry.rows
    log=natural(part["log_size"],32,"PCS slice log")
    offset=natural(part["offset"],rows*n,"PCS slice offset")
    length=1 << log
    require(offset+length<=rows*n,"PCS slice outside commitment")
    coefficient=field(part["coefficient"])
    require(type(part["point"])is list and len(part["point"])in (0,log),"PCS point arity")
    point=tuple(field(v)for v in part["point"])
    rw=[ZERO]*rows
    if log>=geometry.log_cols:
        require(offset%n==0,"PCS whole-row alignment")
        first=offset//n
        rlog=log-geometry.log_cols
        weights=eq_weights(point[:rlog])if point else [ONE]*(1 << rlog)
        for i,w in enumerate(weights):rw[first+i]=mul(coefficient,w)
        key=(point[rlog:]if point else (),0,n)
    else:
        row,column=divmod(offset,n)
        require(column+length<=n,"PCS subrow slice crosses row")
        rw[row]=coefficient
        key=(point,column,length)
    return rw,key


def group_claims(claims,geometry):
    require(type(claims)is list and len(claims)<=4096,"PCS claim list")
    require(len(claims)*geometry.rows<=2_000_000,"PCS row-weight work limit")
    keys,groups,rws=[],[],[]
    for index,claim in enumerate(claims):
        require(type(claim)is dict and set(claim)=={"value","parts"},"PCS claim grammar")
        field(claim["value"])
        require(type(claim["parts"])is list and 1<=len(claim["parts"])<=4096,"PCS claim parts")
        rw,key=part_weights(claim["parts"][0],geometry)
        for part in claim["parts"][1:]:
            extra,other=part_weights(part,geometry)
            require(other==key,"PCS parts have different column keys")
            rw=[add(a,b)for a,b in zip(rw,extra)]
        if key in keys:
            at=keys.index(key)
        else:
            at=len(keys);keys.append(key);groups.append([])
        groups[at].append(index)
        rws.append(rw)
    return keys,groups,rws


def column_weights(key,n):
    tail,start,length=key
    out=[ZERO]*n
    weights=eq_weights(tail)if tail else [ONE]*length
    require(len(weights)==length and start+length<=n,"PCS column-key extent")
    out[start:start+length]=weights
    return out


def ntt(values,*,inverse=False):
    """Natural-order radix-two transform over canonical Goldilocks values."""
    out=list(values);n=len(out)
    require(n>0 and n&(n-1)==0 and n<=1 << 20,"NTT size")
    require(all(type(v)is int and 0<=v<P for v in out),"NTT canonical field")
    j=0
    for i in range(1,n):
        bit=n >> 1
        while j&bit:j^=bit;bit>>=1
        j^=bit
        if i<j:out[i],out[j]=out[j],out[i]
    root=pow(7,(P-1)//n,P)
    if inverse:root=pow(root,P-2,P)
    width=2
    while width<=n:
        step=pow(root,n//width,P)
        half=width//2
        for first in range(0,n,width):
            w=1
            for k in range(first,first+half):
                a,b=out[k],out[k+half]*w%P
                out[k]=(a+b)%P;out[k+half]=(a-b)%P
                w=w*step%P
        width*=2
    if inverse:
        inv_n=pow(n,P-2,P);out=[x*inv_n%P for x in out]
    return out


def encode_clear(vector,geometry):
    n,nn,q=geometry.n,geometry.nn,geometry.q_pad
    require(len(vector)==n+q,"PCS clear vector length")
    encoded=[]
    for component in (0,1):
        message=[field(v)[component]for v in vector[:n]]
        if geometry.encoding=="Evaluations":message=ntt(message,inverse=True)
        out=message+[0]*(nn-n)
        for i,value in enumerate(vector[n:]):
            pad=field(value)[component]
            out[i]=(out[i]-pad)%P
            out[n+i]=(out[n+i]+pad)%P
        power=1
        for i in range(n+q):out[i]=out[i]*power%P;power=power*7%P
        encoded.append(ntt(out))
    return encoded


def vector_values(value,kind,length,arrays):
    if type(value)is dict:
        result=arrays.resolve(value,kind)
        require(len(result)==length,"PCS stored vector length")
        return result
    require(type(value)is list and len(value)==length,"PCS inline vector length")
    if kind=="fp2":return [field(v)for v in value]
    require(all(type(v)is int and 0<=v<P for v in value),"PCS canonical column")
    return value


def verify_merkle(primitive,keys,column,index,salt,path,root,nn):
    require(type(index)is int and 0<=index<nn,"PCS column index")
    require(type(path)is list and len(path)==nn.bit_length()-1,"PCS Merkle depth")
    data=b"".join(struct.pack("<Q",x)for x in column)
    leaf=primitive.hash(data,key=keys["column"])
    node=primitive.hash(leaf+digest_bytes(salt),key=keys["leaf"])
    for sibling in path:
        other=digest_bytes(sibling)
        pair=other+node if index&1 else node+other
        node=primitive.hash(pair,key=keys["node"])
        index>>=1
    require(node==root,"PCS Merkle root")


def verify_opening(transcript,observed,*,geometry,claims,root,keys,arrays):
    """Atomic check against independently supplied claims/root/geometry/keys."""
    geometry.validate()
    require(type(root)is bytes and len(root)==32,"trusted PCS root")
    require(set(keys)=={"transcript","column","leaf","node"},"trusted hash key set")
    require(all(v is None for v in keys.values())or all(type(v)is bytes and len(v)==32 for v in keys.values()),"complete trusted hash mode")
    require(transcript.key==keys["transcript"],"PCS/transcript trusted hash mode")
    require(observed["params"]=={"log_cols":geometry.log_cols,"inv_rate":geometry.inv_rate,"num_col_checks":geometry.checks}
            and all(type(v)is int for v in observed["params"].values()),"PCS trusted parameters")
    require(type(observed["commitment"]["rows"])is int and observed["commitment"]["rows"]==geometry.rows
            and digest_bytes(observed["commitment"]["root"])==root,"PCS trusted commitment")
    require(type(observed["q_pad"])is int and observed["q_pad"]==geometry.q_pad,"PCS trusted pad count")
    require(observed["claims"]==claims,"PCS independently derived claims")
    expected_keys,groups,rws=group_claims(claims,geometry)
    require(len(observed["groups"])==len(groups),"PCS group count")
    require((len(groups)+1)*geometry.rows<=2_000_000 and (len(groups)+1)*geometry.nn<=4_000_000,"PCS opening work limit")
    twin=transcript.clone();twin.check(observed["before"])
    rhos,vectors=[],[]
    for key,members,record in zip(expected_keys,groups,observed["groups"]):
        require(record["members"]==members and all(type(v)is int for v in record["members"]),"PCS claim grouping/order")
        captured_key=record["key"]
        require(set(captured_key)=={"tail","offset","len"} and all(type(captured_key[k])is int for k in ("offset","len")),"PCS key grammar")
        require((tuple(field(v)for v in captured_key["tail"]),captured_key["offset"],captured_key["len"])==key,"PCS column key")
        lambdas=twin.challenges(len(members))
        require(lambdas==[field(v)for v in record["lambdas"]],"PCS grouping challenges")
        rho=[ZERO]*geometry.rows;want=ZERO
        for member,weight in zip(members,lambdas):
            rho=[add(a,mul(weight,b))if b!=ZERO else a for a,b in zip(rho,rws[member])]
            want=add(want,mul(weight,field(claims[member]["value"])))
        vector=vector_values(record["vector"],"fp2",geometry.n+geometry.q_pad,arrays)
        cw=column_weights(key,geometry.n)
        got=ZERO
        for value,weight in zip(vector[:geometry.n],cw):got=add(got,mul(field(value),weight))
        require(got==want,"PCS clear vector/combined claim")
        rhos.append(rho);vectors.append(vector)
    proximity=[twin.challenge_fp2()for _ in range(geometry.rows)]
    require(proximity==list(vector_values(observed["proximity_rhos"],"fp2",geometry.rows,arrays)),"PCS proximity challenges")
    rhos.append(proximity)
    for vector in vectors:twin.absorb_fp2(b"pcs-vec",vector)
    prox=vector_values(observed["proximity_vector"],"fp2",geometry.n+geometry.q_pad,arrays)
    twin.absorb_fp2(b"pcs-prox",prox);vectors.append(prox)
    indices=twin.challenge_indices(geometry.checks,geometry.nn)
    require(len(observed["columns"])==len(indices),"PCS sampled column count")
    encoded=[encode_clear(vector,geometry)for vector in vectors]
    supports=[[(i,r)for i,r in enumerate(rho)if r!=ZERO]for rho in rhos]
    for expected,column in zip(indices,observed["columns"]):
        require(type(column["index"])is int and column["index"]==expected,"PCS sampled column order")
        values=vector_values(column["values"],"fp",geometry.rows,arrays)
        verify_merkle(twin.primitive,keys,values,expected,column["salt"],column["path"],root,geometry.nn)
        for support,(real,imag)in zip(supports,encoded):
            combined=ZERO
            for row,weight in support:combined=add(combined,mul(weight,(values[row],0)))
            require(combined==(real[expected],imag[expected]),"PCS sampled column/clear vector")
    twin.check(observed["after"])
    transcript.replace(twin)
    return {"status":"ONE_AUTHENTICATED_PCS_OPENING_PASS","row_encoding":geometry.encoding,
            "claims":len(claims),"groups":len(groups),"sampled_columns":len(indices),
            "rows":geometry.rows,"full_run_or_privacy_acceptance":False}
