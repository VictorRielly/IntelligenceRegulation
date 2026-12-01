"""Independent M-opening equations; caller supplies authenticated CFS functionals.

M uses interpolated 512-entry functional weights and 1024-coefficient public
polynomials on a 4096-point coset. It does not use regular PCS row encoding.
An M opening alone is not full-run, joint-rank or privacy acceptance.
"""
from d78_capture_program159 import P,ZERO,ONE,add,mul,field,product
from d78_public_transcript186 import require,digest_bytes
from d78_public_pcs193 import ntt,vector_values,verify_merkle

MESSAGE=512
DOMAIN=4096
CHECKS=256


def mask_length(spec):
    n,degree=spec
    require(type(n)is int and 1<=n<64 and type(degree)is int and 1<=degree<=16,"CFS mask specification")
    length=n*degree+2
    require(length+CHECKS<=MESSAGE,"CFS mask/pad budget")
    return length


def sum_weights(spec):
    length=mask_length(spec);n,_=spec
    return [(pow(2,n,P),0),ONE]+[(pow(2,n-1,P),0)]*(length-2)


def eval_weights(rho,degree):
    point=[field(r)for r in rho]
    mask_length((len(point),degree))
    weights=[ONE,product(point)]
    for r in point:
        power=ONE
        for _ in range(degree):
            power=mul(power,r);weights.append(power)
    return weights


def combine_functionals(specs,functionals,theta):
    lengths=[mask_length(spec)for spec in specs]
    weights=[[ZERO]*MESSAGE for _ in specs]
    value=ZERO
    power=field(theta)  # D65/F12: theta^1 for the first functional.
    require(type(functionals)is list and len(functionals)<=4*len(specs),"mask functional count")
    for functional in functionals:
        require(type(functional)is dict and set(functional)=={"value","terms"},"mask functional grammar")
        require(type(functional["terms"])is list and 1<=len(functional["terms"])<=len(specs)+1,"mask functional terms")
        for term in functional["terms"]:
            require(type(term)is dict and set(term)=={"slot","weights"},"mask functional term grammar")
            slot=term["slot"]
            require(type(slot)is int and 0<=slot<len(specs),"mask functional slot")
            require(type(term["weights"])is list and len(term["weights"])==lengths[slot],"mask functional coefficient count")
            for i,w in enumerate(term["weights"]):weights[slot][i]=add(weights[slot][i],mul(power,field(w)))
        value=add(value,mul(power,field(functional["value"])))
        power=mul(power,theta)
    return weights,value


def encode_coefficients(vector):
    require(len(vector)<=DOMAIN,"mask polynomial degree")
    values=[field(v)for v in vector]
    result=[]
    for component in (0,1):
        out=[0]*DOMAIN;power=1
        for i,value in enumerate(values):out[i]=value[component]*power%P;power=power*7%P
        result.append(ntt(out))
    return result


def encode_weights(weights):
    require(len(weights)==MESSAGE,"mask weight message length")
    real=ntt([field(v)[0]for v in weights],inverse=True)
    imag=ntt([field(v)[1]for v in weights],inverse=True)
    return encode_coefficients(list(zip(real,imag)))


def verify_mask(transcript,observed,*,specs,functionals,root,keys,arrays):
    require(type(specs)is tuple and 1<=len(specs)<=64,"trusted mask specifications")
    for spec in specs:mask_length(spec)
    require(type(root)is bytes and len(root)==32,"trusted mask root")
    require(set(keys)=={"transcript","column","leaf","node"},"trusted mask hash key set")
    require(all(v is None for v in keys.values())or all(type(v)is bytes and len(v)==32 for v in keys.values()),"complete mask hash mode")
    require(transcript.key==keys["transcript"],"mask/transcript hash mode")
    require(digest_bytes(observed["root"])==root,"mask committed root")
    require(observed["specs"]==[list(spec)for spec in specs]
            and all(type(v)is int for spec in observed["specs"]for v in spec),"mask trusted specifications")
    rows=2*len(specs)+4
    require(type(observed["rows"])is int and observed["rows"]==rows,"mask row count")
    require(observed["functionals"]==functionals,"independently derived mask functionals")
    twin=transcript.clone();twin.check(observed["before"])
    theta=twin.challenge_fp2()
    require(theta==field(observed["theta"]),"mask batching challenge")
    weights,value=combine_functionals(specs,functionals,theta)
    q=vector_values(observed["q"],"fp2",2*MESSAGE,arrays)
    require(mul(add(field(q[0]),field(q[MESSAGE])),(MESSAGE,0))==value,"mask combined functional sum")
    twin.absorb_fp2(b"mask-q",q)
    rhos=twin.challenges(2*len(specs)+2)
    require(rhos==list(vector_values(observed["proximity_rhos"],"fp2",len(rhos),arrays)),"mask proximity challenges")
    prox=vector_values(observed["prox"],"fp2",2*MESSAGE,arrays)
    twin.absorb_fp2(b"mask-prox",prox)
    indices=twin.challenge_indices(CHECKS,DOMAIN)
    require(len(observed["columns"])==CHECKS,"mask column count")
    encoded_weights=[encode_weights(w)for w in weights]
    qr,qi=encode_coefficients(q);pr,pi=encode_coefficients(prox)
    for index,column in zip(indices,observed["columns"]):
        require(type(column["index"])is int and column["index"]==index,"mask sampled column order")
        values=vector_values(column["values"],"fp",rows,arrays)
        verify_merkle(twin.primitive,keys,values,index,column["salt"],column["path"],root,DOMAIN)
        combined=(values[2*len(specs)],values[2*len(specs)+1])
        for s,(wr,wi)in enumerate(encoded_weights):
            combined=add(combined,mul((values[2*s],values[2*s+1]),(wr[index],wi[index])))
        require(combined==(qr[index],qi[index]),"mask product polynomial column")
        combined=(values[-2],values[-1])
        for rho,v in zip(rhos,values):combined=add(combined,mul(rho,(v,0)))
        require(combined==(pr[index],pi[index]),"mask proximity polynomial column")
    twin.check(observed["after"])
    transcript.replace(twin)
    return {"status":"ONE_AUTHENTICATED_MASK_OPENING_PASS","slots":len(specs),"rows":rows,
            "functionals":len(functionals),"sampled_columns":CHECKS,"full_run_or_privacy_acceptance":False}
