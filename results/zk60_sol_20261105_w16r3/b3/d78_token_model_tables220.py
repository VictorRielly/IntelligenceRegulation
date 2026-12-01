"""Public token model digests and folds, independent of the native verifier.

The caller supplies authenticated public model words. This bounded component
is qualified on the deterministic public synthetic190 fixture, not trained8B.
Only digest/fold results need be persisted; model words are never written.
"""
import struct
from d78_capture_program159 import P,ZERO,field,add,mul
from d78_public_transcript186 import require,digest_bytes,word
from d78_public_pcs193 import eq_weights


def model_digests(primitive,*,v,d,embedding,head,multipliers):
    require(type(v)is int and type(d)is int and 2<=v<=1<<17 and 1<=d<=4096 and v*d<=1_000_000,"bounded public token model")
    require(len(embedding)==len(head)==v*d and len(multipliers)==v,"public token model word counts")
    require(all(type(w)is int and -32768<=w<=32767 for w in embedding),"public embedding int16 class")
    require(all(type(w)is int and -127<=w<=127 for w in head),"public head int8 class")
    require(all(type(w)is int and 1<=w<=4096 for w in multipliers),"public head multiplier class")
    emb_prefix=b"hashline/token-io/embedding-int16/v1"+word(v)+word(d)
    head_prefix=b"hashline/token-io/head-int8-per-row-multipliers/v1"+word(v)+word(d)
    emb_bytes=b"".join(struct.pack("<h",w)for w in embedding)
    head_bytes=bytes(w%256 for w in head)
    mult_bytes=b"".join(struct.pack("<q",w)for w in multipliers)
    return primitive.hash(emb_prefix+emb_bytes),primitive.hash(head_prefix+head_bytes+mult_bytes)


def check_public_model_tables(envelope,primitive,*,embedding,head,multipliers):
    tp=envelope.run["token_io"];v,d=tp["V"],tp["d"]
    emb_digest,head_digest=model_digests(primitive,v=v,d=d,embedding=embedding,head=head,multipliers=multipliers)
    require(emb_digest==digest_bytes(tp["embedding_digest"]),"independent public embedding digest")
    require(head_digest==digest_bytes(tp["head_digest"]),"independent public head digest")
    sin,sout=envelope.stages[0],envelope.stages[-1]
    require(sin["stage_kind"]=="IN"and sout["stage_kind"]=="OUT","public token model stages")
    r_emb=[field(r)for r in sin["r_emb"]]
    require(1<<len(r_emb)==tp["d_pad"],"public embedding fold dimension")
    weights=eq_weights(r_emb)
    folded=[]
    for row in range(v):
        real=imag=0
        for value,weight in zip(embedding[row*d:(row+1)*d],weights):
            if value:real=(real+value*weight[0])%P;imag=(imag+value*weight[1])%P
        folded.append((real,imag))
    beta,gamma,_=[field(x)for x in sin["logup_challenges"]];g=mul(gamma,(135,0))
    table=envelope.arrays.public(sin["arguments"][2]["tables"][2])
    require(len(table)==1<<sin["arguments"][2]["main"],"public embedding lookup cube")
    for i,observed in enumerate(table):
        at=i if i<v else 0
        expected=add(add((at,0),mul(beta,folded[at])),g)
        require(field(observed)==expected,"independent public embedding lookup fold")
    point=[field(r)for r in sout["arguments"][4]["definition_challenges"]]
    weights=eq_weights(point)
    require(len(weights)>=v,"public classifier vocabulary fold")
    folded_head=[ZERO]*tp["d_pad"]
    for row in range(v):
        real,imag=weights[row];scale=multipliers[row]
        for column,value in enumerate(head[row*d:(row+1)*d]):
            if value:
                a,b=folded_head[column]
                folded_head[column]=((a+real*scale*value)%P,(b+imag*scale*value)%P)
    table=envelope.arrays.public(sout["arguments"][4]["tables"][1])
    require(len(table)==tp["d_pad"]and [field(x)for x in table]==folded_head,"independent public classifier head fold")
    return {"status":"PUBLIC_TOKEN_MODEL_DIGESTS_AND_BOTH_FOLDS_PASS","embedding_digest":emb_digest.hex(),"head_digest":head_digest.hex(),
            "public_model_words":2*v*d+v,"model_fold_tables_checked":2,"proof_or_privacy_acceptance":False}
