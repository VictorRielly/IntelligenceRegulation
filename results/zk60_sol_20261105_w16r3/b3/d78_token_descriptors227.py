"""Derive token descriptors, preserving full boundary-plane dimensions.

The public typed token/block parameters and FS challenges must already be
authenticated. This does not derive the block stages or admit run privacy.
"""
from d78_capture_program159 import field
from d78_public_transcript186 import require
from d78_token_geometry223 import derive_geometry,describe
from d78_claims207 import sum_claim


def exact_equal(observed,expected):
    if type(observed)is not type(expected):return False
    if type(expected)is dict:return observed.keys()==expected.keys()and all(exact_equal(observed[k],v)for k,v in expected.items())
    if type(expected)is list:return len(observed)==len(expected)and all(exact_equal(a,b)for a,b in zip(observed,expected))
    return observed==expected


def rho(first,last):return [{"rho":i}for i in range(first,last)]


def fixed(values):return [{"fixed":list(field(v))}for v in values]


class Builder:
    def __init__(self,g):
        self.g=g;self.counts={};self.result=[];self.current=[]
        self.a="A-in"if g["kind"]=="IN"else "A-out"
        self.h="H-in"if g["kind"]=="IN"else "H-out"

    def private(self,role,log,slices,coordinates,mask):
        require(len(coordinates)==log,"derived private coordinate arity")
        claim=self.counts.get(role,0);self.counts[role]=claim+1
        result={"kind":"private","role":role,"claim":claim,"log_size":log,"mask_row":mask,"extension_round":0,
            "slices":[{"offset":offset,"coefficient":list(coef)}for offset,coef in slices],"coordinates":coordinates}
        self.current.append(result);return result

    def a_slice(self,offset,log,coordinates):
        mask=self.g["a_data_rows"]+2*self.counts.get(self.a,0)
        return self.private(self.a,log,[(offset,(1,0))],coordinates,mask)

    def a_plane(self,p,coordinates=None):
        log=self.g["a_log"][p]
        return self.a_slice(self.g["a_off"][p],log,rho(0,log)if coordinates is None else coordinates)

    def h_plane(self,p):
        log=self.g["h_log"][p];real,imag=self.g["h_off"][p]
        return self.private(self.h,log,[(real,(1,0)),(imag,(0,1))],rho(0,log),self.g["h_data_rows"]+2*self.counts.get(self.h,0))

    def io(self,role,log,coordinates,mask):return self.private(role,log,[(0,(1,0))],coordinates,mask)

    def finish(self,s):
        slot=self.g["slots"][s]
        a=sum(t["role"]==self.a for t in self.current);h=sum(t["role"]==self.h for t in self.current)
        require((a,h,len(self.current)-a-h)==(slot.a_sites,slot.h_sites,slot.io_sites),"derived private site schedule")
        self.result.append(self.current);self.current=[]


def derive_descriptors(tp,shape,kind,*,r_emb):
    g=derive_geometry(tp,shape,kind);b=Builder(g);d=g["domains"]
    boundary_log=shape["endpoint_log_n"];boundary_data=(tp["t_pad"]*tp["d_pad"])>>boundary_log
    boundary_plane_log=d["t"]+d["d"]
    endpoint_data_in=max(tp["t_pad"],1<<tp["tier"]["ep_log_n"])>>tp["tier"]["ep_log_n"]
    endpoint_data_out=1
    if kind=="IN":
        require(len(r_emb)==d["d"],"derived embedding challenge count")
        # IN-00: the whole padded token endpoint, with the Ti lift fixed zero.
        b.a_plane(0,fixed([(0,0)]*(d["ti"]-d["in_ep"]))+rho(0,d["in_ep"]))
        b.io("E-token-in",d["in_ep"],rho(0,d["in_ep"]),endpoint_data_in);b.finish(0)
        b.a_plane(0);b.h_plane(0)
        b.io("B-in",boundary_plane_log,rho(d["ti"]-d["t"],d["ti"])+fixed(r_emb),boundary_data);b.finish(1)
        b.a_plane(1);b.h_plane(1);b.finish(2)
        b.h_plane(2);b.finish(3)
    else:
        require(not r_emb,"OUT has no embedding point")
        # OUT-00: the final public token row of B_out, and the Do lift fixed.
        b.a_plane(5,fixed([(0,0)]*(d["do"]-d["d"]))+rho(0,d["d"]))
        row=tp["T"]-1;bits=[((row>>(d["t"]-1-i))&1,0)for i in range(d["t"])]
        b.io("B-out",boundary_plane_log,fixed(bits)+rho(0,d["d"]),boundary_data+2);b.finish(0)
        b.a_plane(5);b.finish(1)
        b.a_plane(0);b.a_plane(1)
        for i in range(9):b.a_slice(g["a_off"][4]+2*i,1,rho(0,1))
        b.finish(2)
        b.a_plane(4);b.h_plane(0);b.finish(3)
        b.a_plane(8,fixed([(0,0)]*(d["do"]-d["d"]))+rho(0,d["d"]));b.finish(4)
        for p in range(5,17):b.a_plane(p)
        b.a_plane(0,fixed([(0,0)]))
        for p in range(1,7):b.h_plane(p)
        b.finish(5)
        l=tp["limbs"];helpers=(l+1)//2
        b.a_plane(17)
        for p in range(18,18+l):b.a_plane(p)
        b.a_plane(2,fixed([(0,0)]));b.a_plane(3,fixed([(0,0)]))
        for p in range(7,7+helpers):b.h_plane(p)
        b.finish(6)
        b.a_plane(17)
        for p in range(18,18+l):b.a_plane(p)
        b.a_plane(2,fixed([(0,0)]));b.finish(7)
        b.a_plane(18+l);b.h_plane(7+helpers);b.finish(8)
        b.h_plane(8+helpers);b.finish(9)
        b.a_plane(2,fixed([(0,0)]));b.io("E-token-out",d["out_ep"],rho(0,d["out_ep"]),endpoint_data_out);b.finish(10)
    return g,b.result


def check_stage_definitions(envelope,kind):
    run=envelope.run;tp=run["token_io"];stage=envelope.stages[0 if kind=="IN"else -1]
    g,expected=derive_descriptors(tp,run["shape"],kind,r_emb=[field(r)for r in stage["r_emb"]])
    require(stage["stage_kind"]==kind,"native token stage identity")
    require(exact_equal([stage[k]for k in ("log_cols","a_rows","h_rows")],[g["log_n"],g["a_rows"],g["h_rows"]]),"derived token stage row geometry")
    require(tp["stage_in_layout"if kind=="IN"else "stage_out_layout"]==describe(g),"source-derived token stage description")
    require(len(stage["arguments"])==len(g["slots"]),"source-derived token slot count")
    for s,(arg,slot,descriptors)in enumerate(zip(stage["arguments"],g["slots"],expected)):
        require(exact_equal([arg[k]for k in ("slot","main","extension","degree")],[s,slot.main,1,slot.degree]),"source-derived token slot geometry")
        require(arg["name"]==slot.name and arg["kind"]==slot.kind,"source-derived token slot name/kind")
        require(len(arg["definition_challenges"])==slot.draws and len(arg["terminals"])==slot.terms,"source-derived token draw/terminal census")
        require(all(t["kind"]in ("eq","public","private")for t in arg["tables"]),"source-derived token table kind")
        actual=[t for t in arg["tables"]if t["kind"]=="private"]
        require(exact_equal(actual,descriptors),"source-derived token private descriptors")
    require(exact_equal(stage["mask"]["specs"],[[s.main+1,s.degree]for s in g["slots"]])and type(stage["mask"]["rows"])is int and stage["mask"]["rows"]==g["mask_rows"],"source-derived token mask geometry")
    require(len(stage["mask"]["functionals"])==g["functionals"],"source-derived token functional census")
    n=g["n"];u=[off//n for off in g["h_off"][g["h_u"]]]
    for role in stage["roles"][:2]:
        is_a=role["role"]==("A-in"if kind=="IN"else "A-out")
        require(role["role"]in (("A-in","H-in")if kind=="IN"else ("A-out","H-out")),"native token role")
        prefix="a"if is_a else "h"
        params={"log_cols":g["log_n"],"inv_rate":g["inv_rate"],"num_col_checks":g["checks"]}
        require(exact_equal(role["params"],params),"derived token role parameters")
        require(exact_equal([role["data_rows"],role["commitment"]["rows"],role["prox_row"],role["site_rows"],role["sum_rows"]],
            [g[prefix+"_data_rows"],g[prefix+"_rows"],g[prefix+"_prox"],list(range(g[prefix+"_data_rows"],g[prefix+"_prox"])),None if is_a else u]),"derived token role rows")
    planes=[(re,im,log,sign)for (re,im),log,sign in zip(g["h_off"],g["h_log"],g["h_sign"])]
    return g,expected,{"status":"SOURCE_DERIVED_TOKEN_STAGE_GEOMETRY_AND_PRIVATE_DESCRIPTORS_PASS","stage":kind,
        "slots":len(g["slots"]),"private_descriptors":sum(len(ds)for ds in expected),"a_sites":g["a_sites"],"h_sites":g["h_sites"],
        "h_sum_claim":sum_claim(planes),"proof_or_privacy_acceptance":False}
