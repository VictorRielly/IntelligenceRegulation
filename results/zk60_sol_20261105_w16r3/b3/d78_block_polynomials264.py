"""Independent D78 block field expressions; captured graphs are not read.

The caller authenticates public model tables/calibration/activation parameters and FS challenges.
Alignment coefficients are derived by263; external model truth is still a caller obligation.
The source-derived recipe249 fixes every table's role, order and equality.
"""
from d78_capture_program159 import P,ZERO,ONE,field,add,mul,complement,product,table_values
from d78_public_transcript186 import require,sub
from d78_token_polynomials217 import k,total,weighted,fold,helper_relations,bytes_value
from d78_block_tables249 import derive_table_order,check_table_order
from d78_alignment263 import derive_alignment


def limbs(values):return total(mul(k(1<<(16*i)),v)for i,v in enumerate(values))


def queries(g,dom,a,gamma):
    """AccuracyIds::lookups_w16 in native allocation order, with native tags."""
    p=g["precision"];result=[]
    def tagged(value,bits):return add(value,mul(k(133 if bits==8 else 200+bits),gamma))
    def group(name,count):return [a[name+str(j)]for j in range(count)]if count!=1 else [a[name]]
    def word(name):result.append(tagged(add(a[name],k(32768)),16))
    def rem(name,bits,direct=False):
        count=1 if bits<=16 or direct and bits==18 else 2
        vs=group(name,count)
        result.append(tagged(vs[0],bits if count==1 else 16))
        if count==2:result.append(tagged(vs[1],bits-16))
    if dom=="L":
        result=[tagged(a["LIMB"],8),tagged(a["LIMBM"],8)]
    elif dom=="D":
        word("Y");rem("NR",24);rem("NS",24);word("AO");rem("RAL",p["ao"]);word("X1");word("YM")
        rem("MR",24);rem("MS",24);word("Z");rem("RDL",p["down"]);word("X2")
    elif dom=="Q":word("Q");rem("RQL",p["q"]);word("QR");rem("RQRL",7);word("O");rem("RO",p["pv"])
    elif dom=="Kv":word("K");rem("RKL",p["k"]);word("V");rem("RVL",p["v"]);word("KR");rem("RKRL",7)
    elif dom=="S":
        result.append(add(add(a["S"],k(127)),mul(k(225),gamma)));rem("RSL",p["score"],True)
        result.append(tagged(a["P"],13));rem("SR",g["wrho_s"]);rem("SG",g["wrho_s"])
    elif dom=="F":
        rem("RGL",g["gate_shift"],True);word("U");rem("RU",p["up"])
        result.append(tagged(sub(a["H"],mul(k(65536),a["HT"])),16))
        result.append(tagged(add(a["HT"],k(128)),8));rem("RH",16)
    require(len(result)==g["queries"][dom],"source-derived block lookup query count")
    return result


def evaluate_family(g,index,points,draws,member,recipe,values,norm):
    require(len(recipe)==len(values),"source-derived block family input count")
    p=g["precision"];d=g["domains"];v=draws[member]
    a={t["label"][2:]:value for t,value in zip(recipe,values)if t["label"].startswith("A_")}
    by_label={t["label"]:value for t,value in zip(recipe,values)}
    def at(label):
        require(label in by_label,"source-derived block expression table role")
        return by_label[label]
    def gate(dom):return at("support:"+dom)if d[dom]["pads"]else ONE
    def parts(name,count):return [a[name+str(j)]for j in range(count)]if count!=1 else [a[name]]
    def rem(name,bits,direct=False):return limbs(parts(name,1 if bits<=16 or direct and bits==18 else 2))
    def dom_a(dom):return [a[q["name"][2:]]for q in index["a_planes"]if q["domain"]==dom and q["name"]!="A_E"]
    def helper(dom,coefficients,functional=None):
        qs=queries(g,dom,a,points["gamma"])
        if functional is not None:qs.append(functional)
        hs=[at(q["name"])for q in index["h_planes"]if q["domain"]==dom][:g["helpers"][dom]]
        return helper_relations(qs,hs,points["alpha"],coefficients)
    def padding(groups,zeta,coefficient):
        power=ONE;result=ZERO
        for support,terms in groups:
            inner=ZERO
            for value in terms:inner=add(inner,mul(power,value));power=mul(power,zeta)
            result=add(result,mul(complement(support),inner))
        return mul(coefficient,result)
    if member in (0,1):return product((gate("D"),at("row"),a["X"if member==0 else "X1"],a["X"if member==0 else "X1"]))
    if member==2:
        n=d["T"]["log"];mu=v[n:n+6+int(d["T"]["pads"])];nu=v[n+len(mu):n+len(mu)+2]
        clauses=[];hosts=[]
        for suffix in ("","M"):
            dv,dsq=a["D"+suffix],a["DSQ"+suffix]
            block=[a["LIMB"+suffix+":"+str(j)]for j in range(9)]
            dl,a1,a2=(bytes_value(block[start:start+3])for start in (0,3,6))
            clauses.extend((sub(dsq,mul(dv,dv)),sub(dv,dl),sub(sub(add(dv,dv),a1),a2)))
            hosts.append(sub(add(dsq,a1),k(norm["ceps"])))
        zc=weighted(mu[:6],clauses)
        if d["T"]["pads"]:zc=add(zc,padding([(gate("T"),[a[n]for n in ("D","DSQ","DM","DSQM")])],v[n+len(mu)+2],mu[-1]))
        return add(mul(at("zero"),zc),mul(gate("T"),weighted(nu,[mul(at("host_ss"),hosts[0]),mul(at("host_ssm"),hosts[1])])))
    if member==3:
        n=d["L"]["log"];result=helper("L",[ONE])
        if d["L"]["pads"]:result=add(result,padding([(gate("L"),dom_a("L"))],v[n+1],v[n]))
        return mul(at("zero"),result)
    if member==4:return product((gate("S"),at("row"),add(mul(at("causal"),a["E"]),mul(points["lam"],a["ZSEL"]))))
    if member in (5,6,7,10,11,12,13):
        name="O"if member==10 else "H"if member==13 else "YM"if member in (11,12)else "Y"
        return mul(a[name],at("fold:"+{5:"q",6:"k",7:"v",10:"o",11:"g",12:"u",13:"d"}[member]))
    if member in (8,9):return product([by_label.get("group",ONE),*[value for t,value in zip(recipe,values)if t["kind"]in ("private","private_fanout")]])
    if member==14:
        h=g["helpers"]["D"];pad=int(d["D"]["pads"]);mu=v[:6+h+pad];nu=v[len(mu):len(mu)+2]
        dv=k(1<<p["norm_tn"]);den=k(1<<(p["norm_tn"]+1));kd=mul(den,a["D"]);kdm=mul(den,a["DM"])
        nr,ns,mr,ms=(rem(name,24)for name in ("NR","NS","MR","MS"))
        clauses=[sub(sub(add(product((at("gamma_a"),a["X"],k(2*norm["cn_a"]))),mul(a["D"],dv)),mul(kd,a["Y"])),nr),
            sub(add(add(nr,ns),ONE),kd),sub(sub(a["X1"],a["X"]),a["AO"]),
            sub(sub(add(product((at("gamma_m"),a["X1"],k(2*norm["cn_m"]))),mul(a["DM"],dv)),mul(kdm,a["YM"])),mr),
            sub(add(add(mr,ms),ONE),kdm),sub(sub(a["X2"],a["X1"]),a["Z"])]
        zc=add(helper("D",mu[6:6+h]),mul(gate("D"),weighted(mu[:6],clauses)))
        if pad:zc=add(zc,padding([(gate("D"),dom_a("D"))],v[len(mu)+2],mu[-1]))
        host_o=sub(add(mul(k(1<<p["ao"]),a["AO"]),rem("RAL",p["ao"])),k(1<<(p["ao"]-1)))
        host_d=sub(add(mul(k(1<<p["down"]),a["Z"]),rem("RDL",p["down"])),k(1<<(p["down"]-1)))
        return add(mul(at("zero"),zc),mul(gate("D"),weighted(nu,[mul(at("host_o"),host_o),mul(at("host_d"),host_d)])))
    if member in (15,16):
        dom="Q"if member==15 else "Kv";h=g["helpers"][dom];pad=int(d[dom]["pads"]);mu=v[:1+h+pad];nu=v[len(mu):len(mu)+2]
        source,rotated,rr,other,rsource,rother,s1,s2=("Q","QR","RQRL","O","RQL","RO",p["q"],p["pv"])if member==15 else ("K","KR","RKRL","V","RKL","RVL",p["k"],p["v"])
        rope=add(sub(sub(add(mul(at("rope_cos:"+dom),a[source]),mul(at("rope_sin:"+dom),a[source+":flip"])),mul(k(128),a[rotated])),rem(rr,7)),k(64))
        zc=add(helper(dom,mu[1:1+h]),product((gate(dom),mu[0],rope)))
        if pad:zc=add(zc,padding([(gate(dom),dom_a(dom))],v[len(mu)+2],mu[-1]))
        host1=sub(add(mul(k(1<<s1),a[source]),rem(rsource,s1)),k(1<<(s1-1)))
        host2=sub(add(mul(k(1<<s2),a[other]),rem(rother,s2)),k(1<<(s2-1)))
        return add(mul(at("zero"),zc),mul(gate(dom),weighted(nu,[mul(at("host_first"),host1),mul(at("host_second"),host2)])))
    if member==17:
        n=d["S"]["log"];h=g["helpers"]["S"];paired=g["paired"]["S"];pad=int(d["S"]["pads"]or d["Ht"]["pads"])
        mu=v[n:n+3+h+int(not paired)+pad];nu=v[n+len(mu):n+len(mu)+2]
        mask=at("causal");delta=add(sub(a["MX"],mul(mask,add(a["S"],k(127)))),k(127))
        sr=rem("SR",g["wrho_s"])
        clauses=[mul(a["ZSEL"],delta),sub(sub(product((mask,a["E"],k(4096))),mul(a["P"],a["SUM"])),sr),sub(add(add(rem("SG",g["wrho_s"]),sr),ONE),a["SUM"])]
        query=add(add(delta,mul(points["beta"],a["E"])),points["g_exp"])
        zc=helper("S",mu[3:3+h],query if paired else None)
        if not paired:zc=add(zc,mul(mu[3+h],sub(mul(at("H_SEXP"),sub(points["alpha"],query)),ONE)))
        if pad:
            groups=[]
            if d["Ht"]["pads"]:groups.append((gate("Ht"),[a["MX"],a["SUM"]]))
            if d["S"]["pads"]:groups.append((gate("S"),dom_a("S")))
            zc=add(zc,padding(groups,v[n+len(mu)+2],mu[-1]))
        zc=add(zc,mul(gate("S"),weighted(mu[:3],clauses)))
        host_s=sub(add(mul(k(1<<p["score"]),a["S"]),rem("RSL",p["score"],True)),k(1<<(p["score"]-1)))
        return total((mul(at("zero"),zc),product((nu[0],at("host_rs"),gate("Ht"),add(a["SUM"],points["lam"]))),product((nu[1],at("host_score"),gate("S"),host_s))))
    if member==18:
        pieces=g["feature_pieces"];head=1 if g["paired"]["F"]else 2;h=g["helpers"]["F"]
        if pieces:
            # One independently evaluated local polynomial per feature piece.
            result=ZERO;start=0;draw_at=2;main=g["logical_slots"][18]["main"];lt=log_shape(g,"t_pad")
            for piece_at,piece in enumerate(pieces):
                end=start
                while end<len(recipe)and (end==start or recipe[end]["label"]!="zero"):end+=1
                mu=v[draw_at:draw_at+head+h];draw_at+=head+h+piece["log"]
                local_recipe=[dict(t)for t in recipe[start:end]]
                for t in local_recipe:
                    if t["label"].startswith("act_groups:piece"):t["label"]="act_groups"
                # Reuse the identical native noncompact bracket without a pad
                # term, with independently derived piece host coefficients.
                local_g={**g,"feature_pieces":[],"domains":{**d,"F":{**d["F"],"pads":False}}}
                def weight(point):
                    return product(point[lt+j]if (piece["prefix"]>>(piece["prefix_len"]-1-j))&1 else complement(point[lt+j])for j in range(piece["prefix_len"]))
                local_v=mu+[mul(v[0],weight(points["pg"])),mul(v[1],weight(points["pu"]))]+[ZERO]*piece["log"]
                local_draws={**draws,18:local_v}
                value=evaluate_family(local_g,index,points,local_draws,18,local_recipe,values[start:end],norm)
                result=add(result,mul(k(pow(1<<(main-piece["log"]),P-2,P)),value));start=end
            require(start==len(recipe),"source-derived compact family table coverage")
            return result
        pad=int(d["F"]["pads"]);mu=v[:head+h+pad];nu=v[len(mu):len(mu)+2]
        shift=g["aligned"]["product"]["shift"]
        f0=add(sub(sub(mul(a["A_SCALED"],a["U"]),mul(k(1<<shift),a["H"])),rem("RH",shift)),k(1<<(shift-1)))
        query=total((a["G"],k(2048),mul(points["beta"],a["A_SCALED"]),product((points["beta"],points["beta"],at("act_groups"))),points["g_act"]))
        paired=g["paired"]["F"];zc=helper("F",mu[head:head+h],query if paired else None)
        if not paired:zc=add(zc,mul(mu[1],sub(mul(at("H_FACT"),sub(points["alpha"],query)),ONE)))
        if pad:zc=add(zc,padding([(gate("F"),dom_a("F"))],v[len(mu)+2],mu[-1]))
        zc=add(zc,product((gate("F"),mu[0],f0)))
        host_g=sub(add(mul(k(1<<g["gate_shift"]),a["G"]),rem("RGL",g["gate_shift"],True)),k(1<<(g["gate_shift"]-1)))
        host_u=sub(add(mul(k(1<<p["up"]),a["U"]),rem("RU",p["up"])),k(1<<(p["up"]-1)))
        return add(mul(at("zero"),zc),mul(gate("F"),weighted(nu,[mul(at("host_g"),host_g),mul(at("host_u"),host_u)])))
    if member==19:
        n=d["Tab"]["log"];count=3+g["range_subplanes"];mu=v[n:n+count+1];zeta=v[n+count+1]
        ap=[q for q in index["a_planes"]if q["domain"]=="Tab"]
        hp=[q for q in index["h_planes"]if q["domain"]=="Tab"and q["name"]!="H_U"]
        relations=[sub(mul(at(h["name"]),sub(points["alpha"],at("table:"+a["name"][2:]))),at(a["name"]))for a,h in zip(ap,hp)]
        groups=[(gate("Tab"),[a["MU8"],a["MEXP"]]),(gate("Tab"),[at("H_GU8"),at("H_GEXP")]),
            (at("support:act"),[a["MACT"]]),(at("support:act"),[at("H_GACT")])]
        for family in g["range_families"]:
            if family["entries"]<1<<g["shape"]["log_cols"]:
                for j in range(family["sub"]):
                    name=family["name"]+"_"+str(j);support=at("support:"+name)
                    groups.extend(((support,[a[name]]),(support,[at("H_G"+name)])))
        return mul(at("zero"),add(weighted(mu[:count],relations),padding(groups,zeta,mu[-1])))
    if member==20:return mul(at("one"),at("H_U"))
    if member in (21,22):return mul(at("zero"),sub(a["X"if member==21 else "X2"],at("IO_IN"if member==21 else "IO_OUT")))
    raise ValueError("source-derived block expression slot")


def log_shape(g,key):return (g["shape"][key]-1).bit_length()


def check_argument_values(argument,rows,values,g,index,pts,draws,norm):
    """Check one terminal expression with already reconstructed table inputs."""
    result=ZERO
    for family in rows:
        value=evaluate_family(g,index,pts,draws,family["logical_slot"],family["tables"],values[family["table_first"]:family["table_end"]],norm)
        result=add(result,mul(family["residual_weight"],value))
    require(result==field(argument["terminal_polynomial"]),"independent source block terminal expression")
    require(add(result,mul(field(argument["c"]),field(argument["mask_eval"])))==field(argument["sumcheck_final"]),"source block masked terminal equation")
    return result


def check_stage_polynomials(stage,profile,arrays,*,base,gate_shift,wrho_s,norm,activation,boundary_io=True,equality_scaled=True):
    require(type(norm)is dict and set(norm)=={"cn_a","cn_m","ceps"},"source-derived block norm parameters")
    require(all(type(v)is int and 0<v<P for v in norm.values()),"source-derived block norm integer")
    g,index,draws,pts,recipes=derive_table_order(stage,profile,base=base,gate_shift=gate_shift,wrho_s=wrho_s,
        boundary_io=boundary_io,equality_scaled=equality_scaled)
    aligned=derive_alignment(activation)
    require(aligned["stack"]==g["precision"]["stack"],"source-derived aligned stack/profile")
    require(aligned["registry"]==("Shieldstral"if g["shape"]["width"]==3072 else "Standard"),"source-derived aligned registry/profile")
    require(len(activation["ids"])==g["shape"]["hidden"],"source-derived aligned channel count")
    require(aligned["gate"]["shift"]==gate_shift,"source-derived aligned gate shift")
    g["aligned"]=aligned
    census=check_table_order(stage,recipes)
    logup=[field(v)for v in stage["logup_challenges"]];require(len(logup)==3,"source-derived block LogUp count")
    beta,gamma,alpha=logup;pts.update(beta=beta,gamma=gamma,alpha=alpha,g_exp=mul(k(129),gamma),g_act=mul(k(134),gamma))
    polynomials=[];all_values=[]
    for argument,rows in zip(stage["arguments"],recipes):
        values=table_values(argument["tables"],argument["terminals"],argument["rho"],main=argument["main"],extension=argument["extension"],public_values=arrays.public)
        result=check_argument_values(argument,rows,values,g,index,pts,draws,norm)
        polynomials.append(result);all_values.append(values)
    return {"alignment":aligned,"polynomials":polynomials,**census,"families":recipes,"table_inputs":all_values,"proof_or_privacy_acceptance":False}
