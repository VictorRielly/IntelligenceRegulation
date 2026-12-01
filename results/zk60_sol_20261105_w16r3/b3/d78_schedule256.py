"""Derive D78 block/token schedule text and digests from typed parameters.

Calibration values and per-layer gate denominators are caller trust inputs.
This checks their binding, not external trained-checkpoint provenance/privacy.
"""
import hashlib
import math

from d78_block_geometry230 import derive_block_geometry,precision,BASE,PROFILES
from d78_block_index239 import derive_block_index,SLOT_NAMES
from d78_token_geometry223 import derive_geometry,describe as token_layout
from d78_token_bindings198 import token_description
from d78_public_transcript186 import require,digest_bytes,word
from d78_token_descriptors227 import exact_equal
from d78_capture_program159 import P

CAL_KEYS=("tn","cn_a","cn_m","ceps","sh_ao","sh_qkv","sh_s","sh_o","sh_g","sh_h","sh_z")
OWN_FIELDS=(("sh_s","score shift"),("tn","norm tn"),("cn_a","norm cn_a"),("cn_m","norm cn_m"),
    ("ceps","norm ceps"),("sh_ao","ao shift"),("sh_qkv","qkv shift"),("sh_o","o shift"),
    ("sh_g","gate shift"),("sh_h","product shift"),("sh_z","down shift"))
HOSTS=((2,[0,1]),(14,[10,13]),(15,[5,9]),(16,[6,7]),(17,[4,8]),(18,[11,12]))


def fixture_calibration():
    return dict(zip(CAL_KEYS,(10,4000,4000,1,7,8,6,9,8,14,6)))


def calibration(cal,width):
    require(type(cal)is dict and set(cal)==set(CAL_KEYS),"source schedule calibration fields")
    require(all(type(v)is int for v in cal.values()),"source schedule calibration integer types")
    require(type(width)is int and 1<=width<=4096,"source schedule calibration width")
    require(1<=cal["tn"]<=16 and 1<=cal["cn_a"]<=1<<20 and 1<=cal["cn_m"]<=1<<20 and 1<=cal["ceps"]<=1<<40,"source schedule norm coefficient class")
    base={"norm_tn":cal["tn"],"qkv":cal["sh_qkv"],"score":cal["sh_s"],"pv":cal["sh_o"],"ao":cal["sh_ao"],
        "gate":cal["sh_g"],"up":0,"product":cal["sh_h"],"down":cal["sh_z"]}
    p=precision(base);dmax=math.isqrt(cal["ceps"]+width*32768*32768);wrho=cal["tn"]+1+dmax.bit_length()
    require(2*dmax<1<<24 and 25<=wrho<=32,"source schedule norm remainder class")
    text=(f"tn={cal['tn']} cn_a={cal['cn_a']} cn_m={cal['cn_m']} ceps={cal['ceps']} ao={cal['sh_ao']} qkv={cal['sh_qkv']} "
        f"score={cal['sh_s']} o={cal['sh_o']} gate={cal['sh_g']} product={cal['sh_h']} down={cal['sh_z']}")
    return base,p,dmax,wrho,text


def block_description(profile,cal,gate,wrho_s):
    require(profile in PROFILES,"source schedule registered block profile")
    base,p,_,_,caltext=calibration(cal,PROFILES[profile][2])
    g=derive_block_geometry(profile,base=base,gate_shift=gate,wrho_s=wrho_s)
    index=derive_block_index(profile,base=base,gate_shift=gate,wrho_s=wrho_s);s=g["shape"];n=1<<s["log_cols"]
    u=index["h_planes"][-1];urows=[u["re_first_row"],u["im_first_row"]]
    registry="shieldstral-int12-v1"if "shieldstral"in profile else "standard-int12-v1"
    # Rust's derived Debug field order is transcript-bound here.
    keys=("stack","norm_tn","q","k","v","score","pv","ao","gate","up","product","down","f_p","norm_bits","attention_bits","gate_bits","product_bits","multiplier_bits")
    precision_text="Precision { "+", ".join(key+": "+(p[key]if type(p[key])is str else str(p[key]))for key in keys)+" }"
    out=[f"{profile}: T{s['tokens']} d{s['width']} H{s['q_heads']} KV{s['kv_heads']} dh{s['head_dim']} F{s['hidden']}; n={n} inv_rate={s['inv_rate']} Q={s['opened_cols']}; P1 (weights public, no W commitment); whole block (attention, norm_m, feed-forward, residual 2)",
        f"A rows={g['a_rows']} data={g['a_data_rows']} site-pairs={sum(g['a_sites'])} prox-pair=({g['a_prox']},{g['a_prox']+1})",
        f"H rows={g['h_rows']} data={g['h_data_rows']} site-pairs={sum(g['h_sites'])} zero-sum-pair={urows} prox-pair=({g['h_prox']},{g['h_prox']+1})",
        f"M rows={g['mask_rows']} functionals={g['functionals']} A-groups={g['a_groups']} H-groups={g['h_groups']} collapse=0",
        f"calibration: R13 stack=LowH24 registry={registry} base={caltext} norm-window=24 fp=12 gate-common={gate} precision={precision_text}; exact group-scaled ACT3; symmetric int8 weights/score, full int16 words",
        f"feed-forward: F={s['hidden']} shifts gate={cal['sh_g']} up=0 product={cal['sh_h']} down={cal['sh_z']} residual2=0; gate class int8=[-128,127]; tables U8 + exp + act"]
    for at,slot in enumerate(g["logical_slots"]):
        out.append(f"slot {at:02} [{SLOT_NAMES[at]}] main={slot['main']} ext={slot['ext']} degree={slot['degree']} kind={slot['kind']} A-sites={g['a_sites'][at]} H-sites={g['h_sites'][at]}")
    for at,slot in enumerate(g["physical_slots"]):
        out.append(f"B2 physical {at} families={slot['members']} main={slot['main']} ext={slot['ext']} degree={slot['degree']} kind={slot['kind']} terms={slot['terms']}")
    out.extend(f"host {host:02} <- {hosted}"for host,hosted in HOSTS)
    if g["feature_pieces"]:
        fields=("first_feature","features","word_offset","words","log","prefix","prefix_len")
        pieces="["+", ".join("FeaturePiece { "+", ".join(f"{k}: {p[k]}"for k in fields)+" }"for p in g["feature_pieces"])+"]"
        out.append(f"B3 F packed token-major pieces {pieces}; logical f_pad={s['f_pad']}; PCS log_cols={s['log_cols']}; normalized suffix lift [1,1/2,1/4]")
    return g,out


def whole_run(g,tp,blocks):
    """Source numeric counter; it is not a new soundness/privacy proof."""
    require(type(blocks)is int and 1<=blocks<=32,"source schedule block count")
    tier=tp["tier"];s=g["shape"]
    def general(log,rate,q):
        n=1<<log;delta=1.0-float(n+q)/float(n*rate)
        return q*math.log2(1.0-delta/3.0)
    def unique(log,rate,q):
        n=float(1<<log);nn=n*float(rate);kk=n+float(q)
        return q*math.log2(1.0-(math.floor((nn-kk)/2.0)+1.0)/nn)
    def field_term(log,rate):return max(math.log2(float((1<<log)*rate)+4096.0)-2.0*math.log2(float(P)),-113.0)
    mask=256*math.log2(1.0-(1.0-1024.0/4096.0)/3.0)
    col=[]
    for _ in range(2):
        col.extend((general(tier["stage_log_n"],tier["stage_inv_rate"],tier["opened_cols"]),)*2);col.append(mask)
    for _ in range(2):col.append(general(tier["ep_log_n"],tier["ep_inv_rate"],tier["opened_cols"]))
    core=unique(s["log_cols"],s["inv_rate"],s["opened_cols"]);edge=unique(s["endpoint_log_n"],s["endpoint_inv_rate"],s["opened_cols"])
    for _ in range(blocks):col.extend((core,core,mask))
    col.extend([edge]*(blocks+1));special=3*blocks+1
    special_field=(2*blocks)*math.exp2(field_term(s["log_cols"],s["inv_rate"]))+(blocks+1)*math.exp2(field_term(s["endpoint_log_n"],s["endpoint_inv_rate"]))
    column=0.0
    for item in col:column+=math.exp2(item)
    shape={"endpoint_log_n":s["endpoint_log_n"]};inc=derive_geometry(tp,shape,"IN");out=derive_geometry(tp,shape,"OUT")
    dom=out["domains"];nout=(1<<dom["lo"])+12*(1<<dom["do"])+tp["limbs"]*(1<<dom["vo"])
    nblock=sum(g["queries"][d]*g["domains"][d]["size"]for d in ("L","D","F","Q","Kv","S"))
    nblock+=g["domains"]["S"]["size"]+g["domains"]["F"]["size"]
    table_rows=512+4096*4+sum(f["entries"]for f in g["range_families"])
    block_numerator=nblock+4*table_rows-1
    num=float(nout+3*256-1)+float(blocks*block_numerator)
    lg=(tp["d_pad"]-1).bit_length();nin=1<<inc["domains"]["ti"]
    num+=float(nin+tp["V"]*(2+lg)+tp["T"]*lg)
    logup=num*math.exp2(-2.0*math.log2(float(P)))
    omitted=(len(col)-special)*math.exp2(-113.0)+special_field+(blocks+2)*math.exp2(-117.2)
    total=math.log2(column+logup+omitted);floor=math.floor(-total)
    require(math.isfinite(total)and floor==math.floor(-total-1e-9)==math.floor(-total+1e-9),"source schedule security floor unstable")
    return {"openings":len(col),"column_log2":math.log2(column),"logup_log2":math.log2(logup),"omitted_log2":math.log2(omitted),
        "total_log2":total,"floor_bits":floor,"block_regime":"UniqueDecoding","block_regime_openings":special,
        "block_logup_numerator":block_numerator,"stage_out_logup_queries":nout,"stage_in_logup_queries":nin}


def digest_lines(primitive,domain,lines):
    return primitive.hash(domain+b"".join(word(len(s.encode()))+s.encode()for s in lines))


def derive_schedule(run,primitive,*,cal,stage_cals,gate,stage_gates,trusted_profile,trusted_block_profile):
    l=run["blocks"];require(type(l)is int and 1<=l<=32,"source schedule block count")
    require(type(stage_cals)is list and len(stage_cals)==l and type(stage_gates)is list and len(stage_gates)==l,"source schedule layer calibration count")
    sh=run["shape"];tp=run["token_io"]
    base,p,dmax,norm_wrho,_=calibration(cal,sh["width"])
    require(type(sh["f_e"])is int and 1<=sh["f_e"]<=16,"source schedule exp scale class")
    wrho_s=sh["f_e"]+(sh["t_pad"]-1).bit_length()
    require(type(sh["norm_wrho"])is int and sh["norm_wrho"]==norm_wrho and type(sh["wrho_s"])is int and sh["wrho_s"]==wrho_s,"source schedule calibrated windows")
    g,block=block_description(trusted_block_profile,cal,gate,wrho_s)
    token=token_description(run,trusted_profile=trusted_profile,trusted_block_profile=trusted_block_profile)
    inc=token_layout(derive_geometry(tp,sh,"IN"));out=token_layout(derive_geometry(tp,sh,"OUT"));security=whole_run(g,tp,l)
    s=g["shape"];tier=tp["tier"];data=s["endpoint_rows"]-5;rows=data+6;ep_in=max(tp["t_pad"],1<<tier["ep_log_n"]);ep_out=1<<tier["ep_log_n"]
    in_data=ep_in>>tier["ep_log_n"];out_data=1
    protocol=(f"T{s['tokens']}/d{s['width']}/f{s['hidden']}/H{s['q_heads']}/KV{s['kv_heads']}/dh{s['head_dim']}/log_cols{s['log_cols']}/inv_rate{s['inv_rate']}/Q{s['opened_cols']}/P1/sh-g{cal['sh_g']}-u0-h{cal['sh_h']}-z{cal['sh_z']}/two-internal-boundaries/one-proof-one-transcript/endpoint-log_n{s['endpoint_log_n']}-rate{s['endpoint_inv_rate']}-pad{s['opened_cols']}-rows{s['endpoint_rows']}")
    figure=f"whole-run-floor-{security['floor_bits']}-bits-{security['openings']}-openings-column-plus-logup-derived-plus-pcs-field-and-sumcheck-bound-with-{security['block_regime_openings']}-block-and-boundary-openings-at-the-unique-decoding-radius-d59"
    parameter=(f"{protocol}/L{l}/boundaries-B_in-B_out-and-interior-log_n{s['endpoint_log_n']}-rate{s['endpoint_inv_rate']}-pad{s['opened_cols']}-rows{rows}-sites2/token-endpoints-log_n{tier['ep_log_n']}-rate{tier['ep_inv_rate']}-pad{tier['opened_cols']}-in-words{ep_in}-in-rows{in_data+5}-out-words{ep_out}-out-rows{out_data+5}-sites1/stages-log_n{tier['stage_log_n']}-rate{tier['stage_inv_rate']}-pad{tier['opened_cols']}/{token}/{figure}/one-run-one-transcript")
    stage_lines=[f"stage 00 (IN): commits boundary 1 = B_in; IN-01 claims B_in at pair row {data}; IN-00 claims the input token endpoint at pair row {in_data}; opens M A H then the input token endpoint"]
    block_digests=[];layer_geometry=[]
    for k,(stage_cal,stage_gate)in enumerate(zip(stage_cals,stage_gates)):
        layer_g,layer=block_description(trusted_block_profile,stage_cal,stage_gate,wrho_s)
        own="".join(f"; {label} {stage_cal[key]} (the layer's own; the run's is {cal[key]})"for key,label in OWN_FIELDS if stage_cal[key]!=cal[key])
        stage_lines.append(f"stage {k+1:02} (block {k}): commits boundary {k+2}"+(" = B_out"if k+1==l else "")+f"; slot 21 claims boundary {k+1} at pair row {data+2}; slot 22 claims boundary {k+2} at pair row {data}; opens M A H then boundary {k+1}; data rows {data}{own}")
        block_digests.append(digest_lines(primitive,b"hashline/private-block-schedule/1",layer));layer_geometry.append(layer_g)
    stage_lines.append(f"stage {l+1:02} (OUT): OUT-00 claims boundary {l+1} = B_out at the fixed public row {tp['T']-1} at pair row {data+2}; OUT-10 claims the output token endpoint at pair row {out_data}; opens M A H then B_out then the output token endpoint")
    schedule=digest_lines(primitive,b"hashline/token-io-run-schedule/v1",[parameter,*block,*inc,*out,*stage_lines])
    stage_digests=[hashlib.sha256("\n".join(inc).encode()).digest(),*block_digests,hashlib.sha256("\n".join(out).encode()).digest()]
    return {"parameter_line":parameter,"block_description":block,"in_description":inc,"out_description":out,"stage_lines":stage_lines,
        "schedule_digest":schedule,"stage_layout_digests":stage_digests,"security_counter":security,"layer_geometry":layer_geometry,
        "base_geometry":g,"base_calibration":cal,"stage_calibrations":stage_cals,"stage_gate_denominators":stage_gates,"norm_dmax":dmax}


def check_schedule(envelope,primitive,**parameters):
    expected=derive_schedule(envelope.run,primitive,**parameters);run=envelope.run
    for key in ("parameter_line","stage_lines"):
        require(exact_equal(run[key],expected[key]),"source-derived run "+key)
    require(exact_equal(run["layout_description"],expected["block_description"]),"source-derived block layout description")
    require(exact_equal(run["token_io"]["stage_in_layout"],expected["in_description"])and exact_equal(run["token_io"]["stage_out_layout"],expected["out_description"]),"source-derived token layout descriptions")
    require(run["stage_lines_coordinate_system"]=="logical-family-IDs","source-derived schedule coordinate system")
    require(digest_bytes(run["schedule_digest"])==expected["schedule_digest"],"source-derived full run schedule digest")
    require(len(envelope.stages)==len(expected["stage_layout_digests"]),"source-derived stage layout digest census")
    for stage,want in zip(envelope.stages,expected["stage_layout_digests"]):
        require(digest_bytes(stage["layout_digest"])==want,"source-derived stage layout digest")
    return expected
