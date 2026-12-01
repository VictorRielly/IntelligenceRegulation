"""Source-derived D78 block table order, equality points and public roles.

Model-dependent table contents are a separate obligation. B2 encoding mode
is a caller-selected fixed implementation variant, not a captured table choice.
"""
from d78_block_descriptors243 import derive_descriptors,partition_draws
from d78_block_geometry230 import log
from d78_token_descriptors227 import exact_equal
from d78_capture_program159 import field
from d78_public_transcript186 import require


def points(g,draws):
    sh=g["shape"];lt=log(sh["t_pad"]);lh=log(sh["h_pad"])
    return {"rt":draws[0],"rt2":draws[1],"pht":draws[4][:-1],"lam":draws[4][-1],
        "pq":draws[5],"pk":draws[5][:lt]+draws[6],"pv":draws[5][:lt]+draws[7],
        "ps":draws[8],"po":draws[9][lh:lh+lt]+draws[9][:lh]+draws[9][lh+lt:],
        "pa":draws[10],"pg":draws[11],"pu":draws[11][:lt]+draws[12],"pz":draws[13]}


def derive_table_order(stage,profile,*,base,gate_shift,wrho_s,boundary_io=True,equality_scaled=True):
    require(type(equality_scaled)is bool,"source-derived B2 equality mode")
    g,index,private,_=derive_descriptors(profile,base=base,gate_shift=gate_shift,wrho_s=wrho_s,
        arguments=stage["arguments"],boundary_io=boundary_io)
    draws,_=partition_draws(stage["arguments"],g);pts=points(g,draws)
    groups={tuple(p["members"])for p in g["zero_groups"]};families_by_slot=[]
    for argument,plan,descriptors in zip(stage["arguments"],g["physical_slots"],private):
        source=iter(descriptors);family_rows=[];cursor=0;is_batch=tuple(plan["members"])in groups
        weights=[field(v)for v in argument["batch_weights"]];tau=[field(v)for v in argument["batch_point"]]
        require(len(weights)==(len(plan["members"])if is_batch else 0),"source-derived B2 weight count")
        require(len(tau)==(plan["main"]if is_batch else 0),"source-derived B2 point dimension")
        for member_at,member in enumerate(plan["members"]):
            tables=[];v=draws[member];local=g["logical_slots"][member]["main"];public_count=0
            def eq(label,point,start=0):
                tables.append({"label":label,"kind":"eq","local_main":local,"start":start,"point":[list(p)for p in point]})
            def public(label):
                nonlocal public_count
                tables.append({"label":label,"kind":"public","local_main":local,"logical_slot":member,"family_public":public_count})
                public_count+=1
            def priv(label):
                value=next(source,None);require(value is not None,"source-derived private recipe consumption")
                require(value["local_main"]==local,"source-derived private local cube")
                tables.append({"label":label,**value})
            def a_domain(dom):
                for p in index["a_planes"]:
                    if p["domain"]==dom:priv(p["name"])
            def h_domain(dom):
                for p in index["h_planes"]:
                    if p["domain"]==dom:priv(p["name"])
            def support(dom):
                if g["domains"][dom]["pads"]:public("support:"+dom)
            if member in (0,1):eq("row",v);priv("A_X"if member==0 else "A_X1");support("D")
            elif member==2:
                eq("zero",v[:g["domains"]["T"]["log"]]);eq("host_ss",pts["rt"]);eq("host_ssm",pts["rt2"])
                for suffix in ("","M"):
                    priv("A_D"+suffix);priv("A_DSQ"+suffix)
                    for j in range(9):priv("A_LIMB"+suffix+":"+str(j))
                support("T")
            elif member==3:eq("zero",v[:g["domains"]["L"]["log"]]);a_domain("L");h_domain("L");support("L")
            elif member==4:eq("row",pts["pht"]);public("causal");priv("A_E");priv("A_ZSEL");support("S")
            elif member in (5,6,7,10,11,12,13):
                priv("A_O"if member==10 else "A_H"if member==13 else "A_YM"if member in (11,12)else "A_Y")
                public("fold:"+{5:"q",6:"k",7:"v",10:"o",11:"g",12:"u",13:"d"}[member])
            elif member in (8,9):
                kv=log(g["shape"]["kv_heads"])
                if kv:eq("group",v[:kv])
                for label in (("A_QR","A_KR")if member==8 else ("A_P","A_V")):priv(label)
            elif member==14:
                eq("zero",v[-local:]);eq("host_o",pts["pa"]);eq("host_d",pts["pz"])
                public("gamma_a");public("gamma_m");a_domain("D");priv("A_D");priv("A_DM");h_domain("D");support("D")
            elif member in (15,16):
                dom="Q"if member==15 else "Kv"
                eq("zero",v[-local:]);eq("host_first",pts["pq"if member==15 else "pk"]);eq("host_second",pts["po"if member==15 else "pv"])
                public("rope_cos:"+dom);public("rope_sin:"+dom);a_domain(dom);priv("A_Q:flip"if member==15 else "A_K:flip");h_domain(dom);support(dom)
            elif member==17:
                eq("zero",v[:local]);eq("host_rs",pts["pht"]);eq("host_score",pts["ps"]);public("causal")
                a_domain("S");priv("A_MX");priv("A_SUM");h_domain("S");support("Ht");support("S")
            elif member==18:
                offset=2;main=local;lt=log(g["shape"]["t_pad"]);mu_head=1 if g["paired"]["F"]else 2
                for piece_at,piece in enumerate(g["feature_pieces"]or [None]):
                    if piece:
                        local=piece["log"];offset+=mu_head+g["helpers"]["F"];point=v[offset:offset+local];offset+=local;shift=main-local
                        pg=pts["pg"][:lt]+pts["pg"][lt+piece["prefix_len"]:]
                        pu=pts["pu"][:lt]+pts["pu"][lt+piece["prefix_len"]:]
                    else:point=v[-local:];pg=pts["pg"];pu=pts["pu"];shift=0
                    eq("zero",point,shift);eq("host_g",pg,shift);eq("host_u",pu,shift)
                    a_domain("F");h_domain("F");public("act_groups"if piece is None else "act_groups:piece"+str(piece_at))
                    if piece is None:support("F")
            elif member==19:
                eq("zero",v[:local])
                ap=[p for p in index["a_planes"]if p["domain"]=="Tab"]
                hp=[p for p in index["h_planes"]if p["domain"]=="Tab"and p["name"]!="H_U"]
                for p,q in zip(ap,hp):priv(p["name"]);priv(q["name"]);public("table:"+p["name"][2:])
                support("Tab");public("support:act")
                for family in g["range_families"]:
                    if family["entries"]<1<<g["shape"]["log_cols"]:
                        for sub in range(family["sub"]):public("support:"+family["name"]+"_"+str(sub))
            elif member==20:public("one");priv("H_U")
            elif member in (21,22):eq("zero",v);priv("A_X"if member==21 else "A_X2");priv("IO_IN"if member==21 else "IO_OUT")
            require(tables,"source-derived logical table recipe")
            if is_batch:
                require(tables[0]["kind"]=="eq"and tables[0]["start"]==0,"source-derived B2 zero equality")
                tables[0]["point"]=[list(p)for p in tau]
                if equality_scaled:
                    for t in tables:
                        if t["kind"]=="eq":t.update(kind="eq_scaled",scale=list(weights[member_at]))
            family_rows.append({"logical_slot":member,"table_first":cursor,"table_end":cursor+len(tables),"public_tables":public_count,
                "tables":tables,"residual_weight":(1,0)if not is_batch or equality_scaled else weights[member_at]})
            cursor+=len(tables)
        require(next(source,None)is None,"source-derived unused private descriptor")
        families_by_slot.append(family_rows)
    return g,index,draws,pts,families_by_slot


def check_table_order(stage,families):
    public=equalities=0
    for argument,rows in zip(stage["arguments"],families):
        observed=argument["families"]
        require(len(observed)==len(rows),"source-derived block table family count")
        expected=[t for f in rows for t in f["tables"]]
        require(len(argument["tables"])==len(expected),"source-derived block table count")
        for actual,f in zip(observed,rows):
            require(exact_equal([actual[k]for k in ("logical_slot","table_first","table_end","public_tables")],
                [f[k]for k in ("logical_slot","table_first","table_end","public_tables")]),"source-derived block table family boundaries")
        for actual,want in zip(argument["tables"],expected):
            kind=want["kind"];metadata={k:v for k,v in want.items()if k!="label"}
            if kind=="public":
                require(set(actual)==set(metadata)|{"len","sha256","values"},"source-derived block public table grammar")
                require(exact_equal({k:actual[k]for k in metadata},metadata),"source-derived block public table role")
                require(type(actual["len"])is int and actual["len"]==1<<want["local_main"],"source-derived block public table cube")
                public+=1
            else:
                require(exact_equal(actual,metadata),"source-derived block equality or private table")
                equalities+=kind in ("eq","eq_scaled")
    return {"public_tables":public,"equality_tables":equalities}
