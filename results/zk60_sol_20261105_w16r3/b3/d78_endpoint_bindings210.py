"""Derive token endpoint and boundary statements from typed public parameters.

This extends198; it does not discharge checkpoint/model provenance, schedule
definitions, wire decoding or a full-run/privacy gate.
"""
import struct
from d78_public_transcript186 import require,digest_bytes,word
from d78_token_bindings198 import token_description,bounded

ENDPOINT_DOMAIN=b"hashline/private-block/general-endpoint/v1"
BOUNDARY_DOMAIN=b"hashline/private-block/internal-boundary/v1"
INPUT_SLOTS=(0x746f6b2d696e,0)
OUTPUT_SLOTS=(0x746f6b2d6f7574,10)


def digest_spec(primitive,domain,context,words,scale):
    require(type(scale)is int and -31<=scale<=31,"statement scale")
    return primitive.hash(domain+context+b"".join(word(v)for v in words)+struct.pack("<i",scale))


def endpoint(primitive,context,cols,slots):
    rows=cols//256
    digest=digest_spec(primitive,ENDPOINT_DOMAIN,context,[1,cols,*slots,8,8,256,5],0)
    return {"rows":rows+5,"data_rows":rows,"sites":1,"site_rows":[rows,rows+1],"prox_row":rows+2,
        "log_n":8,"inv_rate":8,"checks":256,"plane":[1,cols],"scale":0,"statement_digest":list(digest)}


def boundary(primitive,context,j,*,tpad,dpad,scale):
    length=tpad*dpad
    require(length>=16384 and length%16384==0,"D78 boundary whole rows")
    rows=length//16384;sites=2;prox=rows+2*sites;total=prox+2
    digest=digest_spec(primitive,BOUNDARY_DOMAIN,context,[tpad,dpad,j+1,sites,14,2,280,total,prox],scale)
    # Capture uses zero-based boundary indices; the native statement digest
    # uses j+1. These are distinct coordinate conventions, not interchangeable.
    return {"index":j,"scale":scale,"sites":sites,"plane":[tpad,dpad],"data_rows":rows,"rows":total,
        "site_rows":list(range(rows,prox)),"prox_row":prox,"log_n":14,"inv_rate":2,"checks":280,"statement_digest":list(digest)}


def check_endpoint_bindings(run,primitive,*,trusted_profile,trusted_block_profile):
    token_description(run,trusted_profile=trusted_profile,trusted_block_profile=trusted_block_profile)
    context=digest_bytes(run["context"])
    require(context!=bytes(32),"nonempty deployment context")
    tp=run["token_io"];sh=run["shape"]
    require(tp["variant"]=="public-row","only public-row token variant is built")
    require((sh["endpoint_log_n"],sh["endpoint_inv_rate"],sh["opened_cols"])==(14,2,280),"registered D78 boundary regime")
    expected_in=endpoint(primitive,context,max(sh["t_pad"],256),INPUT_SLOTS)
    expected_out=endpoint(primitive,context,256,OUTPUT_SLOTS)
    require(tp["input_endpoint"]==expected_in,"derived input endpoint statement")
    require(tp["output_endpoint"]==expected_out,"derived output endpoint statement")
    l=bounded(run["blocks"],1,32,"token boundary block count")
    scales=run["boundary_scales"]
    require(type(scales)is list and len(scales)==l+1,"boundary scale census")
    for scale in scales:bounded(scale,-31,31,"boundary scale class")
    require(len(set(scales))==1 and type(tp["s_in"])is int and type(tp["s_out"])is int
            and tp["s_in"]==tp["s_out"]==scales[0],"one shared boundary scale")
    require(run["boundaries"]==l+1 and len(run["token_boundaries"])==l+1,"boundary census")
    facts=[]
    for j,observed in enumerate(run["token_boundaries"]):
        expected=boundary(primitive,context,j,tpad=sh["t_pad"],dpad=sh["d_pad"],scale=scales[j])
        want={"boundary":j,"name":"B_in"if j==0 else "B_out"if j==l else f"B_{j}",
              "committed_at_stage":j,"opened_at_stage":j+1,"facts":expected}
        require(observed==want,"derived ordered boundary statement")
        facts.append(expected)
    require(tp["b_in"]==facts[0] and tp["b_out"]==facts[-1],"token boundary aliases")
    require(tp["input_endpoint_opened_at_stage"]==0 and tp["output_endpoint_opened_at_stage"]==l+1,"token endpoint opening stage")
    return {"status":"DERIVED_TOKEN_ENDPOINT_AND_BOUNDARY_BINDINGS_PASS","external_endpoint_digests":2,
            "boundary_digests":l+1,"boundary_geometry_derived":True,"only_built_variant":True,"proof_or_privacy_acceptance":False}
