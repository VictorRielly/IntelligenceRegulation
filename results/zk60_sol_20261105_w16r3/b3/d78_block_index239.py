"""Source-derived D78 W16R3 block plane allocation and terminal order.

This is public metadata. It establishes neither the private slice descriptors
nor the source of captured polynomial graphs or public model tables.
"""
from d78_block_geometry230 import derive_block_geometry
from d78_public_transcript186 import require

SLOT_NAMES=(
    "01 SS row sums norm_a (private)",
    "01m SS row sums norm_m (private)",
    "02 norm squares zero-check (hosts 01, 01m)",
    "08 limb zero-check",
    "07 masked row sums + selector (private)",
    "09Q matmul (private)","09K matmul (private)","09V matmul (private)",
    "10 score matmul (private, bilinear)","11 PV matmul (private, bilinear)",
    "12 Wo matmul (private)","13G gate matmul (private)",
    "13U up matmul (private)","13D down matmul (private)",
    "03 D zero-check (hosts 12, 13D)",
    "04 Q zero-check (hosts 09Q, 11)",
    "05 KV zero-check (hosts 09K, 09V)",
    "06 softmax zero-check (hosts 07, 10)",
    "14 F zero-check (hosts 13G, 13U)","TAB table helper zero-check",
    "ZS zero-sum row","IO-in endpoint equality","IO-out endpoint equality")


def derive_block_index(profile,*,base,gate_shift,wrho_s):
    g=derive_block_geometry(profile,base=base,gate_shift=gate_shift,wrho_s=wrho_s)
    ao,down,score,gate,ws=g["windows"]
    names=[]
    def word(dom,name):names.append((dom,"A_"+name))
    def group(dom,name,count):
        for j in range(count):word(dom,name+str(j)if count!=1 else name)
    for name in ("D","DSQ","DM","DSQM"):word("T",name)
    for name in ("MX","SUM"):word("Ht",name)
    for name in ("LIMB","LIMBM"):word("L",name)
    for name in ("X","Y"):word("D",name)
    group("D","NR",2);group("D","NS",2);word("D","AO");group("D","RAL",ao)
    for name in ("X1","YM"):word("D",name)
    group("D","MR",2);group("D","MS",2);word("D","Z");group("D","RDL",down);word("D","X2")
    for name in ("Q","RQL","QR","RQRL","O","RO"):word("Q",name)
    for name in ("K","RKL","V","RVL","KR","RKRL"):word("Kv",name)
    word("S","S");group("S","RSL",score)
    for name in ("ZSEL","E","P"):word("S",name)
    group("S","SR",ws);group("S","SG",ws)
    word("F","G");group("F","RGL",gate)
    for name in ("A_SCALED","U","RU","H","HT","RH"):word("F",name)
    for name in ("MU8","MEXP","MACT"):word("Tab",name)
    range_names=[f["name"]+"_"+str(j)for f in g["range_families"]for j in range(f["sub"])]
    for name in range_names:word("Tab",name)
    require([d for d,_ in names]==g["a_plane_domains"],"source-derived A domain allocation")
    cols=1<<g["shape"]["log_cols"];pieces=g["feature_pieces"]
    def extent(dom,offset,imaginary=None):
        if dom!="F"or not pieces:return {"log_size":g["domains"][dom]["log"]}
        return {"logical_log_size":g["domains"][dom]["log"],"coordinate_kind":"packed-three-feature-pieces",
            "pieces":[{"offset":offset+p["word_offset"],"im_offset":None if imaginary is None else imaginary+p["word_offset"],
                "rows":p["words"]//cols,"log_size":p["log"],"word_offset":p["word_offset"],"first_feature":p["first_feature"],
                "features":p["features"],"prefix":p["prefix"],"prefix_len":p["prefix_len"]}for p in pieces]}
    a=[];row=0
    for at,(dom,name)in enumerate(names):
        rows=g["domains"][dom]["rows"];offset=row*cols
        a.append({"id":at,"name":name,"domain":dom,"first_row":row,"rows":rows,"offset":offset,**extent(dom,offset)})
        row+=rows
    require(row==g["a_data_rows"],"source-derived A row tiling")
    h_names=[];helpers={};aliases={}
    for dom,label in (("L","L"),("D","D"),("Q","Q"),("Kv","KV"),("S","S"),("F","F")):
        helpers[dom]=list(range(len(h_names),len(h_names)+g["helpers"][dom]))
        h_names.extend((dom,"H_"+label+str(j))for j in range(g["helpers"][dom]))
        if dom in ("S","F"):
            alias="H_SEXP"if dom=="S"else "H_FACT"
            aliases[alias]=helpers[dom][-1]if g["paired"][dom]else len(h_names)
            if not g["paired"][dom]:h_names.append((dom,alias))
    table_helpers=list(range(len(h_names),len(h_names)+3+len(range_names)))
    h_names.extend(("Tab",name)for name in ("H_GU8","H_GEXP","H_GACT"))
    h_names.extend(("Tab","H_G"+name)for name in range_names);h_names.append(("Tab","H_U"))
    require([d for d,_ in h_names]==g["h_plane_domains"],"source-derived H domain allocation")
    h=[];row=0
    for at,(dom,name)in enumerate(h_names):
        rows=g["domains"][dom]["rows"];re=row*cols;im=(row+rows)*cols
        h.append({"id":at,"name":name,"domain":dom,"rows":rows,"re_first_row":row,"im_first_row":row+rows,
            "re_offset":re,"im_offset":im,**extent(dom,re,im)})
        row+=2*rows
    require(row==g["h_data_rows"],"source-derived H row tiling")
    a_ids={p["name"][2:]:p["id"]for p in a}
    def ar(name):return {"role":"A","id":a_ids[name],"name":"A_"+name}
    def hr(at):return {"role":"H","id":at,"name":h[at]["name"]}
    def domain_a(dom):return [ar(p["name"][2:])for p in a if p["domain"]==dom]
    def domain_h(dom):return [hr(at)for at in helpers[dom]]
    copies=len(pieces)or 1
    refs=[[]for _ in range(23)]
    refs[0]=[ar("X")];refs[1]=[ar("X1")]
    refs[2]=[ar("D"),ar("DSQ")]+[ar("LIMB")for _ in range(9)]+[ar("DM"),ar("DSQM")]+[ar("LIMBM")for _ in range(9)]
    refs[3]=domain_a("L")+domain_h("L");refs[4]=[ar("E"),ar("ZSEL")]
    for slot in (5,6,7):refs[slot]=[ar("Y")]
    refs[8]=[ar("QR"),ar("KR")];refs[9]=[ar("P"),ar("V")];refs[10]=[ar("O")]
    refs[11]=[ar("YM")];refs[12]=[ar("YM")];refs[13]=[ar("H")for _ in range(copies)]
    refs[14]=domain_a("D")+[ar("D"),ar("DM")]+domain_h("D")
    refs[15]=domain_a("Q")+[ar("Q")]+domain_h("Q")
    refs[16]=domain_a("Kv")+[ar("K")]+domain_h("Kv")
    refs[17]=domain_a("S")+[ar("MX"),ar("SUM")]+domain_h("S")
    if not g["paired"]["S"]:refs[17].append(hr(aliases["H_SEXP"]))
    for _ in range(copies):
        refs[18].extend(domain_a("F")+domain_h("F"))
        if not g["paired"]["F"]:refs[18].append(hr(aliases["H_FACT"]))
    for ap,hp in zip([p for p in a if p["domain"]=="Tab"],table_helpers):
        refs[19].extend((ar(ap["name"][2:]),hr(hp)))
    refs[20]=[hr(len(h)-1)]
    refs[21]=[ar("X"),{"role":"Input","id":None,"name":"IO_IN"}]
    refs[22]=[ar("X2"),{"role":"Output","id":None,"name":"IO_OUT"}]
    for slot,planes in enumerate(refs):
        require(sum(p["role"]=="A"for p in planes)==g["a_sites"][slot],"source-derived A terminal count")
        require(sum(p["role"]=="H"for p in planes)==g["h_sites"][slot],"source-derived H terminal count")
        require(len(planes)==g["logical_slots"][slot]["terms"],"source-derived logical terminal count")
    physical=[]
    for slot,plan in enumerate(g["physical_slots"]):
        planes=[dict(p)for member in plan["members"]for p in refs[member]]
        require(len(planes)==plan["terms"],"source-derived physical terminal count")
        physical.append({"slot":slot,"members":list(plan["members"]),"main":plan["main"],"extension":plan["ext"],"degree":plan["degree"],
            "name":"+".join(SLOT_NAMES[m]for m in plan["members"]),"planes":planes})
    return {"coordinate_system":"D78-compact-F-physical-B2/v1","row_encoding":"Coefficients",
        "a_data_rows":g["a_data_rows"],"h_data_rows":g["h_data_rows"],"a_planes":a,"h_planes":h,
        "logical_slot_planes":[{"slot":slot,"name":SLOT_NAMES[slot],"planes":planes}for slot,planes in enumerate(refs)],
        "slot_planes":physical,"mask_specs":[[s["main"]+s["ext"],s["degree"]]for s in g["physical_slots"]],
        "functionals":g["functionals"],"helper_aliases":[{"name":name,"id":aliases[name],"paired":g["paired"][dom]}
            for name,dom in (("H_SEXP","S"),("H_FACT","F"))]}


def check_block_index(observed,expected,path="plane_index"):
    """Exact JSON grammar, including integer versus boolean/float types."""
    require(type(observed)is type(expected),"source-derived block plane index: "+path+" type")
    if type(expected)is dict:
        require(observed.keys()==expected.keys(),"source-derived block plane index: "+path+" fields")
        for key,value in expected.items():check_block_index(observed[key],value,path+"."+key)
    elif type(expected)is list:
        require(len(observed)==len(expected),"source-derived block plane index: "+path+" length")
        for at,(actual,want)in enumerate(zip(observed,expected)):check_block_index(actual,want,path+"["+str(at)+"]")
    else:require(observed==expected,"source-derived block plane index: "+path+" value")
