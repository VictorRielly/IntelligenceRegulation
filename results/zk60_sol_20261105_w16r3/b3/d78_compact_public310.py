"""Prepare public tables for exact compact306test fixture;native capture parity pending.

This recipe is public test data, not an external trained model. Real checkpoint
identity, full model digests and external calibration admission remain separate.
"""
import math
from d78_capture_program159 import ZERO,ONE,field,add,mul,product,complement
from d78_public_transcript186 import require
from d78_token_polynomials217 import k
from d78_token_descriptors227 import exact_equal
from d78_block_geometry230 import BASE
from d78_block_tables249 import derive_table_order,check_table_order
from d78_alignment263 import derive_alignment,scaled_table

from d78_compact_profile309 import BLOCK


def support(g,dom,i):
    s=g["shape"];tp=s["t_pad"];dh=s["head_dim"];kv=s["kv_heads"]
    true_head=lambda h:h<s["h_pad"]and h%(s["h_pad"]//kv)<s["q_heads"]//kv
    if dom=="T":return i<s["tokens"]
    if dom=="Ht":return i%tp<s["tokens"]and true_head(i//tp)
    if dom=="L":return i//tp<9 and i%tp<s["tokens"]
    if dom=="D":return i%s["d_pad"]<s["width"]and i//s["d_pad"]<s["tokens"]
    if dom=="F":return i%s["f_pad"]<s["hidden"]and i//s["f_pad"]<s["tokens"]
    if dom=="Q":return true_head((i//dh)%s["h_pad"])and i//(dh*s["h_pad"])<s["tokens"]
    if dom=="Kv":return i//(dh*kv)<s["tokens"]
    if dom=="S":return i%tp<s["tokens"]and(i//tp)%tp<s["tokens"]and true_head(i//(tp*tp))
    if dom=="Tab":return i<256
    raise ValueError("unknown source support domain")


def boolean_weight(point,index):
    return product(r if index>>(len(point)-1-j)&1 else complement(r)for j,r in enumerate(point))


def recipe_functions(g,draws,pts,logup,activation):
    """Functions are derived without reading captured public table words."""
    s=g["shape"];require(s["profile"]==BLOCK,"public synthetic block recipe profile")
    require(s["q_heads"]==s["h_pad"]and s["tokens"]==32 and s["width"]==384 and s["hidden"]==3584,"public synthetic block recipe geometry")
    beta,gamma,_=[field(v)for v in logup];gt=lambda tag:mul(k(tag),gamma)
    dh=s["head_dim"];half=dh//2;tp=s["t_pad"];dp=s["d_pad"]
    # grow_tests::tame_case uses exp_member(0, dh, fE12), RoPE base10000
    # at F_RO7, gamma64 and diagonal64 matrices padded by the true geometry.
    exp=[math.floor(4096*math.exp(-i/math.sqrt(dh))+0.5)for i in range(256)]
    cos=[];sin=[]
    for t in range(s["tokens"]):
        for j in range(half):
            angle=t*math.pow(10000.0,-2.0*j/dh)
            cos.append(math.floor(math.cos(angle)*128+0.5));sin.append(math.floor(math.sin(angle)*128+0.5))
    aligned=derive_alignment(activation)
    require(aligned["stack"]==g["precision"]["stack"]and aligned["registry"]=="Standard","public synthetic aligned profile")
    require(len(activation["ids"])==s["hidden"],"public synthetic aligned channels")
    require(aligned["gate"]["shift"]==g["gate_shift"],"public synthetic aligned gate")
    # Quantization, table scales, group IDs and gate folds come from the
    # supplied model-parameter record, not constants in this fixture recipe.
    scaled=[word for spec in aligned["table_specs"]for word in scaled_table(aligned["registry"],**spec)]
    result={"one":lambda i:ONE,"causal":lambda i:ONE if i%tp<=(i//tp)%tp else ZERO,
        "gamma_a":lambda i:k(64 if i%dp<s["width"]else 0),"gamma_m":lambda i:k(64 if i%dp<s["width"]else 0),
        "act_groups":lambda i:k(activation["ids"][i%s["f_pad"]])if support(g,"F",i)else ZERO,
        "support:act":lambda i:ONE if i<len(scaled)else ZERO,
        "table:MU8":lambda i:add(k(i%256),gt(133)),
        "table:MEXP":lambda i:add(add(k(i%256),mul(beta,k(exp[i%256]))),gt(129)),
        "table:MACT":lambda i:total_act(i,scaled,beta,gt(134))}
    for at,piece in enumerate(g["feature_pieces"]):
        # Native compact ACT columns are token-major on each true piece;
        # IDs are the original channel IDs with this fixed prefix removed.
        result["act_groups:piece"+str(at)]=lambda i,piece=piece:k(activation["ids"][piece["first_feature"]+i%piece["features"]])
    for dom in g["domains"]:result["support:"+dom]=lambda i,dom=dom:ONE if support(g,dom,i)else ZERO
    for dom in ("Q","Kv"):
        heads=s["h_pad"]if dom=="Q"else s["kv_heads"]
        def rope(i,sine=False,dom=dom,heads=heads):
            if not support(g,dom,i):return ZERO
            lane=i%dh;t=i//(dh*heads);at=t*half+lane%half
            return k((-sin[at]if lane<half else sin[at])if sine else cos[at])
        result["rope_cos:"+dom]=lambda i,rope=rope:rope(i)
        result["rope_sin:"+dom]=lambda i,rope=rope:rope(i,True)
    for family in g["range_families"]:
        for sub in range(family["sub"]):
            name=family["name"]+"_"+str(sub);bound=min(family["entries"],1<<s["log_cols"])
            result["support:"+name]=lambda i,bound=bound:ONE if i<bound else ZERO
            def range_word(i,family=family,sub=sub,bound=bound):
                value=(i if i<255 else 0)if family["name"]=="Score255"else sub*(1<<s["log_cols"])+i%bound
                return add(k(value),gt(225 if family["name"]=="Score255"else 200+family["width"]))
            result["table:"+name]=range_word
    # Every matrix is diagonal64 at true dimensions. Folding after multiplying
    # each Boolean output channel by its own coefficient reduces exactly to
    # this diagonal term; no product of interpolated coefficient values occurs.
    lt=(tp-1).bit_length()
    for slot,site in ((5,"q"),(6,"k"),(7,"v"),(10,"o"),(11,"g"),(12,"u"),(13,"d")):
        point=draws[slot][lt:]if slot in (5,10,11,13)else draws[slot]
        maximum={"q":32,"k":32,"v":64,"o":256,"g":64,"u":16,"d":64}[site]
        limit=min(s["width"],s["kv_heads"]*dh)if site in ("k","v")else s["width"]
        weights=[boolean_weight(point,i)for i in range(limit)]
        def folded(i,site=site,maximum=maximum,limit=limit,weights=weights):
            if i>=limit:return ZERO
            coefficient=1+i%maximum
            if site=="g":coefficient=aligned["gate"]["multipliers"][i]
            return mul(k(64*coefficient),weights[i])
        result["fold:"+site]=folded
    return result


def total_act(i,scaled,beta,tag):
    if i>=len(scaled):return add(k(2048),tag)
    return add(add(add(k(i%4096),mul(beta,k(scaled[i]))),mul(mul(beta,beta),k(i//4096))),tag)


def check_public_values(label,values,fn):
    require(all(field(value)==fn(i)for i,value in enumerate(values)),"source-derived public synthetic block table: "+label)


def check_public_tables(stage,profile,arrays,*,base,gate_shift,wrho_s,activation):
    require(profile==BLOCK and exact_equal(base,BASE)and type(gate_shift)is int and gate_shift==19 and type(wrho_s)is int and wrho_s==17,
        "public synthetic block fixture calibration")
    require(activation["base_sh_g"]==base["gate"]and activation["base_sh_h"]==base["product"],"public synthetic aligned base shifts")
    g,index,draws,pts,families=derive_table_order(stage,profile,base=base,gate_shift=gate_shift,wrho_s=wrho_s)
    check_table_order(stage,families);functions=recipe_functions(g,draws,pts,stage["logup_challenges"],activation)
    checked=cells=0;labels=[]
    for argument,rows in zip(stage["arguments"],families):
        recipes=[t for row in rows for t in row["tables"]]
        for table,recipe in zip(argument["tables"],recipes):
            if recipe["kind"]!="public":continue
            label=recipe["label"];require(label in functions,"source-derived block public recipe coverage")
            values=arrays.public(table);fn=functions[label]
            check_public_values(label,values,fn)
            checked+=1;cells+=len(values);labels.append(label)
    return {"public_tables_derived":checked,"public_cells_derived":cells,"labels":labels,"proof_or_privacy_acceptance":False,
        "external_trained_model_provenance_established":False}
