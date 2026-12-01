"""Source-derived D78 private slices, logical mask sites and draw counts.

Only authenticated definition challenges and terminal points may be supplied.
Public tables, polynomial expressions and full schedule admission are separate.
"""
from d78_block_geometry230 import derive_block_geometry,log
from d78_block_index239 import derive_block_index
from d78_block_hosts232 import host_draw_plan
from d78_token_descriptors227 import exact_equal,rho,fixed
from d78_capture_program159 import field,mul,complement,product
from d78_public_transcript186 import require
from d78_claims207 import sum_claim


def logical_draw_counts(g):
    sh=g["shape"];d=g["domains"]
    lt,lh,ldh,ld,lf,lkv=(log(sh[k])for k in ("t_pad","h_pad","head_dim","d_pad","f_pad","kv_heads"))
    counts=[0]*23
    counts[0]=counts[1]=lt
    counts[3]=d["L"]["log"]+2*int(d["L"]["pads"])
    counts[4]=d["Ht"]["log"]+1
    counts[5]=lt+lh+ldh;counts[6]=counts[7]=lkv+ldh
    counts[8]=lh+2*lt;counts[9]=lh+lt+ldh;counts[10]=lt+ld
    counts[11]=lt+lf;counts[12]=lf;counts[13]=lt+ld
    # The table host always has padded U8/EXP/ACT histogram copies on these
    # fixed profiles, hence one pad batching value and one nonzero zeta.
    counts[19]=d["Tab"]["log"]+3+g["range_subplanes"]+2
    for s in (2,14,15,16,17,18,21,22):counts[s]=host_draw_plan(g,s)[0]
    return counts


def partition_draws(arguments,g):
    counts=logical_draw_counts(g);draws={}
    require(type(arguments)is list and len(arguments)==len(g["physical_slots"]),"source-derived block argument count")
    for at,(argument,plan)in enumerate(zip(arguments,g["physical_slots"])):
        require(exact_equal([argument[k]for k in ("slot","members","main","extension","degree")],
            [at,plan["members"],plan["main"],plan["ext"],plan["degree"]]),"source-derived block definition geometry")
        values=[field(v)for v in argument["definition_challenges"]]
        require(len(values)==sum(counts[s]for s in plan["members"]),"source-derived block definition draw count")
        families=argument["families"]
        require(type(families)is list and len(families)==len(plan["members"]),"source-derived block family count")
        start=0
        for family,member in zip(families,plan["members"]):
            current=values[start:start+counts[member]];start+=counts[member]
            require(type(family["logical_slot"])is int and family["logical_slot"]==member,"source-derived block family order")
            require(exact_equal(family["definition_challenges"],[list(v)for v in current]),"source-derived block family draw partition")
            draws[member]=current
    require(set(draws)==set(range(23)),"source-derived complete logical draw coverage")
    return draws,counts


class Builder:
    def __init__(self,g,index,slot,io_rows):
        self.g=g;self.index=index;self.slot=slot;self.io_rows=io_rows;self.current=[]
        self.a={p["name"][2:]:p for p in index["a_planes"]};self.ak=self.hk=0
        self.a_prefix=sum(g["a_sites"][:slot]);self.h_prefix=sum(g["h_sites"][:slot])
        self.piece=None;self.local_main=g["logical_slots"][slot]["main"]

    def private(self,role,n,slices,coords,mask,extension=0):
        require(len(coords)==n,"source-derived block private coordinate arity")
        return {"kind":"private","role":role,"local_main":self.local_main,"log_size":n,"mask_row":mask,
            "extension_round":extension,"slices":[{"offset":o,"coefficient":list(c)}for o,c in slices],"coordinates":coords}

    def a_slice(self,offset,n,coords,extension=0):
        require(self.ak<self.g["a_sites"][self.slot],"source-derived block A site allocation")
        mask=self.g["a_data_rows"]+2*(self.a_prefix+self.ak);self.ak+=1
        result=self.private("A",n,[(offset,(1,0))],coords,mask,extension);self.current.append(result);return result

    def a_at(self,name,coords=None,extension=0):
        p=self.a[name];dom=p["domain"];n=self.g["domains"][dom]["log"];offset=p["offset"]
        shift=0
        if dom=="F"and self.piece is not None:
            n=self.piece["log"];offset+=self.piece["word_offset"];shift=self.g["logical_slots"][18]["main"]-n
        coords=rho(shift,shift+n)if coords is None else coords
        if dom=="F"and self.piece is None and self.g["feature_pieces"]:
            require(self.slot==13,"source-derived compact factor consumer")
            lt=log(self.g["shape"]["t_pad"]);lf=log(self.g["shape"]["f_pad"])
            require(len(coords)==lt+lf,"source-derived compact factor coordinate count")
            parts=[]
            for piece in self.g["feature_pieces"]:
                self.a_slice(offset+piece["word_offset"],piece["log"],coords[:lt]+coords[lt+piece["prefix_len"]:],extension)
                parts.append(self.current.pop())
            result={"kind":"private_fanout","local_main":self.local_main,"feature_start":lt,"feature_log":lf,
                "coordinates":coords,"prefixes":[{k:p[k]for k in ("prefix","prefix_len")}for p in self.g["feature_pieces"]],"parts":parts}
            self.current.append(result);return result
        return self.a_slice(offset,n,coords,extension)

    def h_at(self,p):
        require(self.hk<self.g["h_sites"][self.slot],"source-derived block H site allocation")
        mask=self.g["h_data_rows"]+2*(self.h_prefix+self.hk);self.hk+=1
        n=self.g["domains"][p["domain"]]["log"];re=p["re_offset"];im=p["im_offset"];shift=0
        if p["domain"]=="F"and self.piece is not None:
            n=self.piece["log"];re+=self.piece["word_offset"];im+=self.piece["word_offset"]
            shift=self.g["logical_slots"][18]["main"]-n
        result=self.private("H",n,[(re,(1,0)),(im,(0,1))],rho(shift,shift+n),mask)
        self.current.append(result);return result

    def domain(self,dom):
        for p in self.index["a_planes"]:
            if p["domain"]==dom:self.a_at(p["name"][2:])

    def helpers(self,dom):
        # Plane allocation already removes a paired functional helper. Every
        # remaining H plane on this domain is pushed exactly once per piece.
        for p in self.index["h_planes"]:
            if p["domain"]==dom:self.h_at(p)

    def endpoint(self,outgoing):
        n=self.g["domains"]["D"]["log"]
        self.current.append(self.private("Output"if outgoing else "Input",n,[(0,(1,0))],rho(0,n),self.io_rows[int(outgoing)]))

    def finish(self):
        require((self.ak,self.hk)==(self.g["a_sites"][self.slot],self.g["h_sites"][self.slot]),"source-derived logical block site census")
        return self.current


def derive_descriptors(profile,*,base,gate_shift,wrho_s,arguments,boundary_io=True):
    require(type(boundary_io)is bool,"source-derived block IO mode")
    g=derive_block_geometry(profile,base=base,gate_shift=gate_shift,wrho_s=wrho_s)
    index=derive_block_index(profile,base=base,gate_shift=gate_shift,wrho_s=wrho_s)
    draws,counts=partition_draws(arguments,g);sh=g["shape"]
    lt,lh,ldh,ld,lf,lkv=(log(sh[k])for k in ("t_pad","h_pad","head_dim","d_pad","f_pad","kv_heads"))
    data=sh["endpoint_rows"]-5;io_rows=(data+2 if boundary_io else data,data)
    logical=[];rq=None;rtf=None
    for slot in range(23):
        b=Builder(g,index,slot,io_rows);v=draws[slot]
        if slot in (0,1):b.a_at("X"if slot==0 else "X1")
        elif slot==2:
            for suffix in ("", "M"):
                b.a_at("D"+suffix);b.a_at("DSQ"+suffix)
                off=b.a["LIMB"+suffix]["offset"]
                for at in range(9):b.a_slice(off+at*sh["t_pad"],lt,rho(0,lt))
        elif slot==3:b.domain("L");b.helpers("L")
        elif slot==4:b.a_at("E");b.a_at("ZSEL")
        elif slot in (5,6,7,10):
            if slot in (5,10):rq=v[:lt]
            inner=(lh+ldh)if slot==10 else ld
            b.a_at("O"if slot==10 else "Y",fixed(rq)+rho(0,inner))
        elif slot==8:
            rh,rt,rj=v[:lh],v[lh:lh+lt],v[lh+lt:]
            b.a_at("QR",fixed(rt)+rho(0,lkv)+fixed(rh[lkv:])+rho(lkv,lkv+ldh))
            b.a_at("KR",fixed(rj)+rho(0,lkv+ldh),1)
        elif slot==9:
            rh,rt,ri=v[:lh],v[lh:lh+lt],v[lh+lt:]
            b.a_at("P",rho(0,lkv)+fixed(rh[lkv:])+fixed(rt)+rho(lkv,lkv+lt))
            b.a_at("V",rho(lkv,lkv+lt)+rho(0,lkv)+fixed(ri),1)
        elif slot in (11,12,13):
            if slot==11:rtf=v[:lt]
            row=v[:lt]if slot==13 else rtf
            b.a_at("H"if slot==13 else "YM",fixed(row)+rho(0,lf if slot==13 else ld))
        elif slot==14:
            b.domain("D")
            for name in ("D","DM"):b.a_slice(b.a[name]["offset"],lt,rho(0,lt))
            b.helpers("D")
        elif slot in (15,16):
            dom="Q"if slot==15 else "Kv";n=g["domains"][dom]["log"]
            b.domain(dom);coords=rho(0,n);coords[n-ldh]={"flip":n-ldh}
            b.a_at("Q"if slot==15 else "K",coords);b.helpers(dom)
        elif slot==17:
            b.domain("S");n=g["domains"]["Ht"]["log"]
            for name in ("MX","SUM"):b.a_slice(b.a[name]["offset"],n,rho(0,n))
            b.helpers("S")
        elif slot==18:
            for piece in g["feature_pieces"]or [None]:
                b.piece=piece;b.local_main=piece["log"]if piece else g["logical_slots"][18]["main"]
                b.domain("F");b.helpers("F")
        elif slot==19:
            hp=[p for p in index["h_planes"]if p["domain"]=="Tab"and p["name"]!="H_U"]
            ap=[p for p in index["a_planes"]if p["domain"]=="Tab"]
            require(len(ap)==len(hp),"source-derived block table helper census")
            for p,q in zip(ap,hp):b.a_at(p["name"][2:]);b.h_at(q)
        elif slot==20:b.h_at(index["h_planes"][-1])
        elif slot in (21,22):b.a_at("X"if slot==21 else "X2");b.endpoint(slot==22)
        logical.append(b.finish())
    result=[];claims={role:0 for role in ("A","H","Input","Output")}
    for argument,plan in zip(arguments,g["physical_slots"]):
        tables=[];terminal=0
        for member in plan["members"]:
            for table in logical[member]:
                parts=table["parts"]if table["kind"]=="private_fanout"else [table]
                for at,p in enumerate(parts):
                    role=p["role"];p.update(claim=claims[role],terminal=terminal,part=at)
                    claims[role]+=1;terminal+=1
                if table["kind"]=="private_fanout":
                    # Weights use the public sumcheck point, never an observed
                    # weight or terminal. The continuous FS gate authenticates it.
                    point=[field(v)for v in argument["rho"][:plan["main"]]]
                    require(len(point)==plan["main"],"source-derived compact prefix point")
                    coords=table["coordinates"][table["feature_start"]:]
                    feature=[field(c["fixed"])if "fixed"in c else complement(point[c["flip"]])if "flip"in c else point[c["rho"]]for c in coords]
                    table["weights"]=[list(product(feature[j]if (p["prefix"]>>(p["prefix_len"]-1-j))&1 else complement(feature[j])
                        for j in range(p["prefix_len"])))for p in table["prefixes"]]
                tables.append(table)
        require(terminal==plan["terms"],"source-derived physical block terminal census");result.append(tables)
    return g,index,result,counts


def block_sum_claim(index):
    planes=[]
    for p in index["h_planes"]:
        sign=-1 if p["domain"]=="Tab"and p["name"]!="H_U"else 1
        if "pieces"in p:planes.extend((q["offset"],q["im_offset"],q["log_size"],sign)for q in p["pieces"])
        else:planes.append((p["re_offset"],p["im_offset"],p["log_size"],sign))
    return sum_claim(planes)


def check_block_definitions(stage,profile,*,base,gate_shift,wrho_s,boundary_io=True):
    g,index,expected,counts=derive_descriptors(profile,base=base,gate_shift=gate_shift,wrho_s=wrho_s,
        arguments=stage["arguments"],boundary_io=boundary_io)
    for at,(argument,tables)in enumerate(zip(stage["arguments"],expected)):
        require(all(t["kind"]in ("eq","eq_scaled","public","private","private_fanout")for t in argument["tables"]),"source-derived block table kinds")
        actual=[t for t in argument["tables"]if t["kind"]in ("private","private_fanout")]
        require(exact_equal(actual,tables),"source-derived block private descriptors slot "+str(at))
    return g,index,expected,{"status":"SOURCE_DERIVED_BLOCK_PRIVATE_DESCRIPTORS_PASS",
        "private_descriptors":sum(sum(len(t["parts"])if t["kind"]=="private_fanout"else 1 for t in tables)for tables in expected),
        "private_fanout_tables":sum(t["kind"]=="private_fanout"for tables in expected for t in tables),
        "physical_draw_counts":[sum(counts[s]for s in plan["members"])for plan in g["physical_slots"]],
        "h_sum_claim":block_sum_claim(index),"proof_or_privacy_acceptance":False}
