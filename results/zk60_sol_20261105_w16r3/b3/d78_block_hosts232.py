"""Source-derived block host coefficients from authenticated definition draws.

Caller must verify the FS draw vectors. Coefficients are never selected from
the capture's hosted list. B2 public weights and S row replication are applied
exactly once; compact F keeps its two global host coefficients.
"""
from d78_capture_program159 import field,mul
from d78_public_transcript186 import require
from d78_block_geometry230 import HOSTS
from d78_token_descriptors227 import exact_equal


def host_draw_plan(g,logical):
    d=g["domains"];h=g["helpers"]
    if logical in (21,22):return d["D"]["log"],None
    if logical==2:
        pad=int(d["T"]["pads"]);return d["T"]["log"]+6+pad+2+pad,d["T"]["log"]+6+pad
    if logical==14:
        pad=int(d["D"]["pads"]);mu=6+h["D"]+pad
        return mu+2+pad+d["D"]["log"],mu
    if logical in (15,16):
        dom="Q"if logical==15 else "Kv";pad=int(d[dom]["pads"]);mu=1+h[dom]+pad
        return mu+2+pad+d[dom]["log"],mu
    if logical==17:
        pad=int(d["S"]["pads"]or d["Ht"]["pads"]);mu=3+h["S"]+int(not g["paired"]["S"])+pad
        return d["S"]["log"]+mu+2+pad,d["S"]["log"]+mu
    if logical==18:
        head=1 if g["paired"]["F"]else 2
        if g["feature_pieces"]:return 2+sum(head+h["F"]+p["log"]for p in g["feature_pieces"]),0
        pad=int(d["F"]["pads"]);mu=head+h["F"]+pad
        return mu+2+pad+d["F"]["log"],mu
    raise ValueError("no source host draw plan for logical slot")


def derive_block_hosts(arguments,g):
    physical=g["physical_slots"];require(len(arguments)==len(physical),"source block host slot census")
    groups={tuple(group["members"])for group in g["zero_groups"]};expected=[]
    for at,(argument,slot)in enumerate(zip(arguments,physical)):
        require(exact_equal(argument["members"],slot["members"]),"source block host family membership")
        require(exact_equal([argument[k]for k in ("main","extension","degree")],[slot["main"],slot["ext"],slot["degree"]]),"source block host geometry")
        if slot["kind"]!="Host":
            require(argument["hosted"]==[],"nonhost block slot has coefficients");expected.append([]);continue
        members=slot["members"];batch=tuple(members)in groups
        weights=[field(v)for v in argument["batch_weights"]]
        require(len(weights)==(len(members)if batch else 0),"source block host batch weights")
        draws=[field(v)for v in argument["definition_challenges"]]
        families=argument["families"]
        require([f["logical_slot"]for f in families]==members,"source block host family order")
        position=0;hosted=[]
        for i,member in enumerate(members):
            count,nu_at=host_draw_plan(g,member)
            current=draws[position:position+count]
            require(len(current)==count and [field(v)for v in families[i]["definition_challenges"]]==current,"source block host family draw partition")
            position+=count
            if member not in HOSTS:continue
            nu=current[nu_at:nu_at+2]
            require(len(nu)==2 and all(v!=(0,0)for v in nu),"source block nonzero host coefficients")
            if member==17:
                per_row=g["domains"]["S"]["size"]//g["domains"]["Ht"]["size"]
                nu[0]=mul(nu[0],(per_row,0))
            for host,coefficient in zip(HOSTS[member],nu):
                before=next((s for s,p in enumerate(physical)if p["members"]==[host]),None)
                require(before is not None and before<at and physical[before]["kind"]=="Private","source block host prerequisite")
                if batch:coefficient=mul(weights[i],coefficient)
                hosted.append({"slot":before,"logical_slot":host,"coefficient":list(coefficient)})
        require(position==len(draws),"source block host complete draw consumption")
        require(exact_equal(argument["hosted"],hosted),"source-derived block host coefficients")
        expected.append(hosted)
    return expected
