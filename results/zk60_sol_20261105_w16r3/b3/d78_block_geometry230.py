"""Independent D78 LowH24 geometry, range planes and physical B2 schedule.

Only the three frozen R3 block profiles are selected here. Calibration classes
are checked, but model provenance, public tables, private maps and proof/privacy
admission remain separate obligations.
"""
from d78_public_transcript186 import require

PROFILES={
 "hashline-zk-mr1/private-block-rung-lh-t32-w16r3-d/1":("W16R3_RUNG_H24",32,384,768,16,8,64),
 "hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16r3/1":("W16R3_SHIELD_T128_H24",128,3072,9216,32,8,128),
 "hashline-zk-mr1/private-block-llama-3-8b-t128-lh-w16r3/1":("W16R3_8B_T128_H24",128,4096,14336,32,8,128)}
BASE={"norm_tn":10,"qkv":8,"score":6,"pv":9,"ao":7,"gate":8,"up":0,"product":14,"down":6}
DOMAINS=("T","Ht","L","D","Q","Kv","S","F","Tab")
BASE_DEGREE=(3,3,3,4,3,2,2,2,2,2,2,2,2,2,4,4,4,4,4,3,2,2,2)
KINDS=("Private","Private","Host","Standalone",*("Private",)*10,*("Host",)*5,*("Standalone",)*4)
HOSTS={2:(0,1),14:(10,13),15:(5,9),16:(6,7),17:(4,8),18:(11,12)}


def log(value):return (value-1).bit_length()


def power(value):return 1<<log(value)


def require_range(value,lo,hi,label):
    require(type(value)is int and lo<=value<=hi,label)
    return value


def precision(base):
    require(type(base)is dict and set(base)==set(BASE),"LowH24 base fields")
    ranges={"norm_tn":(1,16),"qkv":(1,8),"score":(1,8),"pv":(9,16),"ao":(0,8),"gate":(1,8),"up":(0,0),"product":(9,16),"down":(1,8)}
    for key,(lo,hi)in ranges.items():require_range(base[key],lo,hi,"LowH24 base "+key)
    p={"stack":"LowH24","norm_tn":base["norm_tn"]-8,"q":base["qkv"]+7,"k":base["qkv"]+7,"v":base["qkv"]+8,
       "score":base["score"]+12,"pv":base["pv"]+3,"ao":base["ao"]+14,"gate":base["gate"]+10,"up":12,
       "product":base["product"]-8,"down":base["down"]+14,"f_p":12,"norm_bits":16,"attention_bits":16,
       "gate_bits":12,"product_bits":24,"multiplier_bits":[5,5,6,8,6,4,6]}
    require(p["norm_tn"]>0,"LowH24 positive norm shift")
    for key in ("q","k","v","pv","up"):require_range(p[key],9,16,"LowH24 derived "+key)
    for key in ("score","ao"):require_range(p[key],17,24,"LowH24 derived "+key)
    require_range(p["gate"],1,24,"LowH24 gate shift");require_range(p["product"],5,8,"LowH24 product shift")
    require_range(p["down"],17,24,"LowH24 down shift")
    return p


def registered_shape(profile):
    require(type(profile)is str and profile in PROFILES,"registered D78 block profile")
    name,t,d,f,h,kv,dh=PROFILES[profile]
    return {"name":name,"profile":profile,"tokens":t,"width":d,"hidden":f,"q_heads":h,"kv_heads":kv,"head_dim":dh,
        "t_pad":power(t),"d_pad":power(d),"h_pad":power(h),"f_pad":power(f),"log_cols":14,"inv_rate":2,"opened_cols":280,
        "endpoint_log_n":14,"endpoint_inv_rate":2,"endpoint_rows":power(t)*power(d)//16384+5,"dd_cap":0}


def feature_pieces(sh):
    fp=sh["f_pad"];t=sh["tokens"]
    if t!=sh["t_pad"]or t&(t-1)or fp<8 or sh["hidden"]!=7*(fp//8)or t*(fp//8)<1<<sh["log_cols"]:return []
    return [{"first_feature":first,"features":features,"word_offset":t*first,"words":t*features,"log":log(t*features),"prefix":prefix,"prefix_len":length}
        for first,features,prefix,length in ((0,fp//2,0,1),(fp//2,fp//4,2,2),(3*fp//4,fp//8,6,3))]


def range_families(p,gate,wrho,row_log):
    widths={16}
    def rem(bits,direct=False):
        if bits<=16 or(direct and bits==18):widths.add(bits)
        else:widths.update((16,bits-16))
    for bits in (24,p["ao"],p["down"],p["q"],7,p["pv"],p["k"],p["v"],7):rem(bits)
    rem(gate,True);rem(p["up"]);rem(16);rem(p["score"],True);rem(13);rem(wrho)
    widths.discard(8)
    families=[{"name":f"R{w}","width":w,"entries":1<<w,"sub":max(1,(1<<w)>>row_log)}for w in sorted(widths)]
    families.append({"name":"Score255","width":8,"entries":255,"sub":1})
    return families


def derive_block_geometry(profile,*,base,gate_shift,wrho_s):
    sh=registered_shape(profile);p=precision(base)
    require_range(gate_shift,17,24,"D78 gate remainder class");require_range(wrho_s,9,24,"D78 softmax remainder class")
    t,d,h,f,kv,dh=(sh[k]for k in ("t_pad","d_pad","h_pad","f_pad","kv_heads","head_dim"))
    natural={"T":t,"Ht":h*t,"L":16*t,"D":t*d,"Q":t*h*dh,"Kv":t*kv*dh,"S":h*t*t,"F":t*f,"Tab":256}
    true={"T":sh["tokens"],"Ht":sh["q_heads"]*sh["tokens"],"L":9*sh["tokens"],"D":sh["tokens"]*sh["width"],
        "Q":sh["tokens"]*sh["q_heads"]*dh,"Kv":sh["tokens"]*kv*dh,"S":sh["q_heads"]*sh["tokens"]**2,
        "F":sh["tokens"]*sh["hidden"],"Tab":256}
    pieces=feature_pieces(sh);domains={}
    for dom in DOMAINS:
        nlog=log(natural[dom]);lifted=max(nlog,sh["log_cols"])if dom not in ("T","Ht")else nlog
        size=1<<lifted;storage=sh["tokens"]*sh["hidden"]if dom=="F"and pieces else size
        domains[dom]={"natural_log":nlog,"true_size":true[dom],"log":lifted,"size":size,"storage_size":storage,
                      "rows":max(1,storage>>sh["log_cols"]),"pads":size!=true[dom]}
    limb=lambda bits:1 if bits<=16 else 2
    direct=lambda bits:1 if bits==18 else limb(bits)
    ao,down,score,gate,ws=(limb(p["ao"]),limb(p["down"]),direct(p["score"]),direct(gate_shift),limb(wrho_s))
    queries={"T":0,"Ht":0,"L":2,"D":14+ao+down,"Q":6,"Kv":6,"S":2+score+2*ws,"F":gate+5,"Tab":0}
    paired={dom:dom in ("S","F")and queries[dom]%2==1 for dom in DOMAINS}
    helpers={dom:(count+1)//2 for dom,count in queries.items()}
    families=range_families(p,gate_shift,wrho_s,sh["log_cols"]);sub_count=sum(f["sub"]for f in families)
    a_domains=["T"]*4+["Ht"]*2+["L"]*2+["D"]*(15+ao+down)+["Q"]*6+["Kv"]*6+["S"]*(4+score+2*ws)+["F"]*(7+gate)+["Tab"]*(3+sub_count)
    h_domains=["L"]*helpers["L"]+["D"]*helpers["D"]+["Q"]*helpers["Q"]+["Kv"]*helpers["Kv"]
    h_domains+=["S"]*(helpers["S"]+int(not paired["S"]))+["F"]*(helpers["F"]+int(not paired["F"]))+["Tab"]*(4+sub_count)
    a_sites=[0]*23;h_sites=[0]*23
    a_sites[0]=a_sites[1]=1;a_sites[2]=22;a_sites[3]=a_domains.count("L");h_sites[3]=helpers["L"];a_sites[4]=2
    for s in (5,6,7,10,11,12,13):a_sites[s]=1
    a_sites[8]=a_sites[9]=2
    for s,dom,extra in ((14,"D",2),(15,"Q",1),(16,"Kv",1),(17,"S",2),(18,"F",0)):
        a_sites[s]=a_domains.count(dom)+extra;h_sites[s]=helpers[dom]+int(dom in ("S","F")and not paired[dom])
    a_sites[19]=h_sites[19]=3+sub_count;h_sites[20]=1;a_sites[21]=a_sites[22]=1
    if pieces:a_sites[18]*=3;h_sites[18]*=3;a_sites[13]=3
    terms=[a+b+int(s in (21,22))for s,(a,b)in enumerate(zip(a_sites,h_sites))]
    cubes={0:"D",1:"D",2:"T",3:"L",4:"S",14:"D",15:"Q",16:"Kv",17:"S",18:"F",19:"Tab",20:"Tab",21:"D",22:"D"}
    inner={5:log(d),6:log(d),7:log(d),8:log(kv)+log(dh),9:log(kv)+log(t),10:log(h*dh),11:log(d),12:log(d),13:log(f)}
    indicators={0:"D",1:"D",4:"S",14:"D",15:"Q",16:"Kv",17:"S",18:"F"}
    slots=[]
    for s in range(23):
        main=domains[cubes[s]]["log"]if s in cubes else inner[s]
        degree=BASE_DEGREE[s]+int(s in indicators and domains[indicators[s]]["pads"])+int(s in (8,9)and kv>1)
        if s==17 and paired["S"]:degree=max(5,degree)
        if s==18 and pieces:main=pieces[0]["log"];degree=4
        slots.append({"members":[s],"main":main,"ext":2 if s in (8,9)else 1,"degree":degree,"terms":terms[s],"kind":KINDS[s]})
    selected=(14,15,17,21,22);common=len({(slots[s]["main"],slots[s]["ext"])for s in selected})==1
    group_class=lambda s:0 if s==14 else 2 if s in (21,22)else 1
    groups=[]
    for s in selected:
        original=slots[s]
        existing=next((g for g in groups if(g["main"],g["ext"])==(original["main"],original["ext"])and(not common or group_class(g["members"][0])==group_class(s))),None)
        if existing:
            existing["members"].append(s);existing["degree"]=max(existing["degree"],original["degree"])
            existing["terms"]+=original["terms"]
            if original["kind"]=="Host":existing["kind"]="Host"
        else:groups.append({**original,"members":[s]})
    physical=[dict(s)for s in slots[:14]]+[dict(g)for g in groups]+[dict(slots[s])for s in (16,18,19,20)]
    natural_order=[g["members"]for g in groups]==[[14],[15,17],[21,22]]
    if natural_order:physical.sort(key=lambda g:max(g["members"]))
    a_data=sum(domains[dom]["rows"]for dom in a_domains);h_data=2*sum(domains[dom]["rows"]for dom in h_domains)
    a_count=sum(a_sites);h_count=sum(h_sites)
    a_groups=len({(i*t)%16384 for i in range(9)})+27-(5-len(groups))+int(bool(pieces))*2
    h_groups=9-(3-sum(any(s in (14,15,17)for s in g["members"])for g in groups))
    return {"shape":sh,"precision":p,"gate_shift":gate_shift,"wrho_s":wrho_s,"windows":[ao,down,score,gate,ws],
        "domains":domains,"queries":queries,"paired":paired,"helpers":helpers,"range_families":families,"range_subplanes":sub_count,
        "feature_pieces":pieces,"a_plane_domains":a_domains,"h_plane_domains":h_domains,"a_sites":a_sites,"h_sites":h_sites,
        "logical_slots":slots,"zero_groups":groups,"physical_slots":physical,"natural_group_order":natural_order,
        "a_data_rows":a_data,"h_data_rows":h_data,"a_rows":a_data+2*a_count+2,"h_rows":h_data+2*h_count+2,
        "a_prox":a_data+2*a_count,"h_prox":h_data+2*h_count,"a_groups":a_groups,"h_groups":h_groups,
        "mask_rows":2*len(physical)+4,"functionals":sum(1+(s["kind"]=="Standalone")for s in physical)+sum(s["kind"]=="Host"for s in physical)}
