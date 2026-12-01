"""Source-derived token stage geometry, schedules and canonical descriptions.

The caller must authenticate the registered token/block parameters first.
This structural component also supports public geometry oracle fixtures; that
does not register arbitrary geometries or admit their proofs.
"""
from dataclasses import dataclass,asdict
from d78_public_transcript186 import require

IN_NAMES=(
 "IN-00 IO-in: token endpoint = supp_T tok (whole padded plane)",
 "IN-01 query zero-check: LogUp + BOS (own mu_bos) + pad, fresh mu each",
 "IN-02 table zero-check: h_tab (alpha - tau) = m + pad, fresh mu each",
 "IN-03 ZS zero-sum row")
OUT_NAMES=(
 "OUT-00 IO-in: x = B_out row T-1 (fixed public row bits)",
 "OUT-01 SS final-norm row sum (private, hosted by TZC)",
 "OUT-02 TZC isqrt (D, Dsq, 9 limb slices; hosts SS)",
 "OUT-03 LZC limb lookups (+pad)",
 "OUT-04 HEAD matmul sum_i y(i) W'(r_j, i) (private, hosted by VZC)",
 "OUT-05 DZC final-norm quotient + x limbs + helpers (+pad)",
 "OUT-06 VZC e(1-e) + head host term on keyed l* + helpers (+pad)",
 "OUT-07 RSEL supp e (c1 + c2 iota + c3 delta) - u0 (c1 + c2 tok) (standalone)",
 "OUT-08 TAB byte-table helper (+pad)","OUT-09 ZS zero-sum row",
 "OUT-10 IO-out: output endpoint = u0 tok (whole 256-word plane)")


def log2(value):
    require(type(value)is int and 0<value<=1<<24,"token geometry extent")
    return (value-1).bit_length()


@dataclass(frozen=True)
class Slot:
    name:str
    main:int
    degree:int
    kind:str
    a_sites:int
    h_sites:int
    io_sites:int
    draws:int
    extension:int=1

    @property
    def terms(self):return self.a_sites+self.h_sites+self.io_sites


def derive_geometry(tp,shape,kind):
    require(kind in ("IN","OUT"),"token geometry stage kind")
    tier=tp["tier"];lt=tier["stage_log_n"];ep=tier["ep_log_n"]
    require(type(lt)is int and 2<=lt<=17 and type(ep)is int and 2<=ep<=17,"token geometry row logs")
    require(type(tp["limbs"])is int and 1<=tp["limbs"]<=8,"token geometry keyed limbs")
    tlog=log2(tp["t_pad"]);dlog=log2(tp["d_pad"]);vlog=log2(tp["V_pad"])
    ti=max(tlog,lt);voc=max(vlog,lt);lo=max(log2(18),lt);do=max(dlog,lt);vo=max(vlog,lt);tab=max(8,lt)
    require(max(ti,voc,lo,do,vo,tab)<=17,"token geometry domain cap")
    low_in=log2(max(tp["t_pad"],1<<ep));low_out=ep
    require(low_in<=ti,"token endpoint fits position domain")
    l=tp["limbs"];hv=(l+1)//2
    if kind=="IN":
        slots=[Slot(IN_NAMES[0],low_in,3,"Standalone",1,0,1,low_in),Slot(IN_NAMES[1],ti,4,"Standalone",1,1,1,ti+4),
               Slot(IN_NAMES[2],voc,4,"Standalone",1,1,0,voc+3),Slot(IN_NAMES[3],lt,2,"Standalone",0,1,0,0)]
        a_log=[ti,voc];h_log=[ti,voc,lt];h_sign=[1,-1,1];h_u=2;hosts=[]
        row_logs=[lt,lt,ep,shape["endpoint_log_n"]]
    else:
        specs=[(dlog,2,"Standalone",1,0,1,dlog),(do,4,"Private",1,0,0,0),(1,3,"Host",11,0,0,7),
            (lo,4,"Standalone",1,1,0,lo+2),(dlog,2,"Private",1,0,0,vo),
            (do,5,"Standalone",13,6,0,do+11),(vo,5,"Host",l+3,hv,0,vo+hv+4),
            (vo,4,"Standalone",l+2,0,0,3),(tab,3,"Standalone",1,1,0,tab+3),
            (lt,2,"Standalone",0,1,0,0),(low_out,3,"Standalone",1,0,1,low_out)]
        slots=[Slot(name,*spec)for name,spec in zip(OUT_NAMES,specs)]
        a_log=[1]*4+[lo]+[do]*12+[vo]*(l+1)+[tab]
        h_log=[lo]+[do]*6+[vo]*hv+[tab,lt];h_u=8+hv
        h_sign=[-1 if p==7+hv else 1 for p in range(len(h_log))]
        hosts=[(2,[1]),(6,[4])];row_logs=[lt,lt,shape["endpoint_log_n"],ep]
    row=0;a_off=[]
    for log in a_log:a_off.append(row*(1<<lt));row+=max(1,(1<<log)>>lt)
    a_data=row;row=0;h_off=[]
    for log in h_log:
        rows=max(1,(1<<log)>>lt);h_off.append((row*(1<<lt),(row+rows)*(1<<lt)));row+=2*rows
    h_data=row;a_sites=sum(s.a_sites for s in slots);h_sites=sum(s.h_sites for s in slots)
    a_prox=a_data+2*a_sites;h_prox=h_data+2*h_sites
    return {"kind":kind,"log_n":lt,"n":1<<lt,"inv_rate":tier["stage_inv_rate"],"checks":tier["opened_cols"],
        "slots":slots,"a_log":a_log,"h_log":h_log,"h_sign":h_sign,"h_u":h_u,"a_off":a_off,"h_off":h_off,
        "a_data_rows":a_data,"h_data_rows":h_data,"a_sites":a_sites,"h_sites":h_sites,
        "a_prox":a_prox,"h_prox":h_prox,"a_rows":a_prox+2,"h_rows":h_prox+2,
        "mask_rows":2*len(slots)+4,"functionals":sum(1+(s.kind=="Standalone")for s in slots)+len(hosts),
        "row_logs":row_logs,"hosts":hosts,"domains":{"ti":ti,"voc":voc,"lo":lo,"do":do,"vo":vo,"tab":tab,"t":tlog,"d":dlog,"in_ep":low_in,"out_ep":low_out}}


def describe(g):
    n=g["n"];u=[offset//n for offset in g["h_off"][g["h_u"]]]
    out=[f"stage {g['kind']}: n={n} inv_rate={g['inv_rate']} Q={g['checks']}",
         f"A rows={g['a_rows']} data={g['a_data_rows']} site-pairs={g['a_sites']} prox-pair=({g['a_prox']},{g['a_prox']+1}) planes={g['a_log']}",
         f"H rows={g['h_rows']} data={g['h_data_rows']} site-pairs={g['h_sites']} zero-sum-pair={u} prox-pair=({g['h_prox']},{g['h_prox']+1}) planes={g['h_log']} signs={g['h_sign']}",
         f"M rows={g['mask_rows']} functionals={g['functionals']} row-logs={g['row_logs']}"]
    for i,s in enumerate(g["slots"]):out.append(f"slot {i:02} [{s.name}] main={s.main} ext=1 degree={s.degree} kind={s.kind} A-sites={s.a_sites} H-sites={s.h_sites} IO-sites={s.io_sites}")
    for host,prerequisites in g["hosts"]:out.append(f"host {host:02} <- {prerequisites}")
    return out


def public_record(g):
    return {**{k:v for k,v in g.items()if k!="slots"},"slots":[asdict(s)for s in g["slots"]],"description":describe(g)}
