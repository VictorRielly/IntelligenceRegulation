"""Reopen native logs and join the two independent BAT observers by actual role and layer."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

LABELS = dict(legacy="W16R2",v1="/1",v2="/2",joint="J",j31="J31")
ROLES = ("prove","verify")
FIELDS = ("a","h","width","extent","rounds","terms","evals","short","long","bad","keys","visits","occupied","redundant","removed_products","candidate_preflight","activation")
def sha(path):
    with path.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def read(path): return json.loads(path.read_bytes())
def save(path,value): path.write_text(json.dumps(value,indent=2)+"\n")
def native_lines(path):
    # libtest prints the exact test name without a newline before its first event.
    return [ln.split(" ... ",1)[1] if ln.startswith("test ") and " ... " in ln else ln
            for ln in path.read_text().splitlines()]
def counts(lines,selector,side):
    blocks=32 if selector=="j31" else 26
    owners=[]
    eligible={}
    oracle={}
    off=Counter()
    tagged=Counter()
    for ln in lines:
        tokens=ln.split()
        if not tokens or tokens[0] not in ("D101_T5_OWNER","D101_T5_BASELINE","D101_T5_ORACLE"): continue
        raw=dict(v.split("=",1) for v in tokens[1:])
        block=int(raw["block"])
        role=raw["side"]
        if role!=side:
            assert role=="none" and block==-1 and tokens[0]=="D101_T5_BASELINE" and raw["eligible"]=="0",(side,ln)
        else:
            assert 0<=block<blocks,(side,ln)
        if tokens[0]=="D101_T5_OWNER":
            owners.append(block)
            continue
        if tokens[0]=="D101_T5_ORACLE":
            assert role==side and block not in oracle
            oracle[block]=tuple(int(raw[k]) for k in ("long","keys","visits","occupied"))
            continue
        assert int(raw["activation"])==0
        if raw["eligible"]=="0":
            off[(raw["path"],role,tuple(sorted((k,v) for k,v in raw.items() if k not in ("block","side","path","eligible","activation"))))]+=1
            if role==side: tagged[block]+=1
            continue
        assert raw["eligible"]=="1" and raw["path"]=="paired" and role==side and block not in eligible
        v={k:int(raw[k]) for k in FIELDS}
        assert [v[k] for k in FIELDS[:5]]==[36,40,1048576,128,7]
        assert v["short"]+v["long"]==v["evals"]<=v["terms"]
        assert v["redundant"]==v["visits"]-v["occupied"] and v["removed_products"]==255*v["redundant"]
        eligible[block]=v
    assert sorted(owners)==list(range(blocks)),(selector,side,"owner coverage",owners)
    expected=set(range(blocks)) if selector!="legacy" else set()
    assert set(eligible)==set(oracle)==expected,(selector,side,"eligible",sorted(eligible),"oracle",sorted(oracle))
    for k,v in eligible.items(): assert oracle[k]==(v["long"]-v["bad"],v["keys"],v["visits"],v["occupied"])
    return dict(owner_blocks=sorted(owners), eligible={str(k):eligible[k] for k in sorted(eligible)}, oracle_matches=len(oracle),
                ineligible=[dict(path=p,side=r,geometry=dict(g),calls=n) for (p,r,g),n in sorted(off.items())],
                owned_ineligible_by_block=dict(sorted(tagged.items())))
def match(result):
    assert result["prove"]["eligible"]==result["verify"]["eligible"]
def fixed(root):
    result={}
    parity=read(root/"positive-controls/ordered-frames.json")
    for selector,label in LABELS.items():
        witness=parity[label]
        target,=[p for p in (root/"positive-controls").glob(selector+"-*/native.log") if sha(p)==witness["native_log_sha256"]]
        lines=native_lines(target)
        begin=lines.index("D101-T5-HONEST-VERIFY-BEGIN")
        end=lines.index("D101-HONEST|accepted")
        assert begin<end
        # A fixed native harness can also perform a supplemental CPU check before the designated intact verifier.
        prove=[ln for ln in lines[:begin] if not ln.startswith("D101_T5_") or " side=verify " not in ln]
        result[label]=case=dict(log_sha256=sha(target),prove=counts(prove,selector,"prove"),verify=counts(lines[begin+1:end],selector,"verify"))
        match(case)
        for v in case["prove"]["eligible"].values():
            assert [v[k] for k in ("terms","evals","short","long","bad","keys","visits","candidate_preflight")]==[3267,1681,24,1657,0,27,347040,1]
            assert v["occupied"]<=110592 and v["redundant"]>=236448
        for ln in lines:
            if ln.startswith("D101_T5_BASELINE "): assert " activation=0 " in ln
        after=lines[end+1:]
        case["refusal_controls"]=dict(actual=sum(ln.startswith("D101-REFUSAL|") for ln in after),
           eligible_calls=sum(ln.startswith("D101_T5_BASELINE path=paired eligible=1 ") for ln in after),
           off_path_calls=sum(ln.startswith("D101_T5_BASELINE ") and " eligible=0 " in ln for ln in after),activation=0)
        assert case["refusal_controls"]["actual"]==3
    return result
def fresh(root):
    result={}
    for selector,label in LABELS.items():
        if selector=="j31": continue
        requests=[]
        for i in range(2):
            case=root/(selector+"-"+str(i))
            info=read(case/"accepted.json")
            assert info["selector"]==selector and info["index"]==i and info["status"]==["proved","checked"]
            result_case=dict(index=i,statement_sha256=info["verified_statement_sha256"],frame_inventory_sha256=info["frame_inventory_sha256"],logs={})
            for side in ROLES:
                log=case/(side+".log.err")
                result_case["logs"][side]=sha(log)
                result_case[side]=counts(log.read_text().splitlines(),selector,side)
            match(result_case)
            if selector in ("v1","v2"):
                assert info["owner_content_check"]=="content-checked"
                owner=case/"input-owner.log.err"
                supplement=counts(native_lines(owner),selector,"verify")
                assert supplement==result_case["verify"]
                result_case["supplemental_input_owner"]=dict(log_sha256=sha(owner),matched_blocks=len(supplement["eligible"]))
            requests.append(result_case)
        assert len({r["statement_sha256"] for r in requests})==len({r["frame_inventory_sha256"] for r in requests})==2
        result[label]=requests
    log=root/"j31/native.log"
    lines=native_lines(log)
    req=None;role=None
    by_req={}
    for ln in lines:
        if ln.startswith("D100 "):
            ev=json.loads(ln[5:]);name=ev["event"]
            if name in ("prove_begin","check_begin"):
                assert role is None
                req=ev["request"];role="prove" if name=="prove_begin" else "verify"
                pair=by_req.setdefault(req,{})
                assert role not in pair
                pair[role]=[]
            if name in ("proof_complete","check_end"):
                assert ev["request"]==req and role==("prove" if name=="proof_complete" else "verify"),(ev,req,role)
                role=None
        elif ln.startswith("D101_T5_"):
            assert role in ROLES
            by_req[req][role].append(ln)
    accepted=read(root/"j31/accepted.json")
    assert role is None and len(by_req)==len(accepted)==4
    result["J31"]=[]
    for a in accepted:
        k=a["request"]
        pair=dict(index=k,receipt_id=a["receipt_id"],native_log_sha256=sha(log))
        for side in ROLES: pair[side]=counts(by_req[k][side],"j31",side)
        match(pair)
        result["J31"].append(pair)
    return result
def summarize(data,fixed):
    out={}
    for label,v in data.items():
        reqs=[v] if fixed else v
        acc={}
        for side in ROLES:
            rows=[b for req in reqs for b in req[side]["eligible"].values()]
            hist=Counter(tuple(row[k] for k in FIELDS) for row in rows)
            off=Counter()
            for req in reqs:
                for g in req[side]["ineligible"]: off[g["path"]]+=g["calls"]
            acc[side]=dict(blocks_observed=sum(len(req[side]["owner_blocks"]) for req in reqs),eligible=len(rows),
                           independently_matched=sum(req[side]["oracle_matches"] for req in reqs),
                           ineligible=dict(off),histogram=[dict(count=n,**dict(zip(FIELDS,t))) for t,n in sorted(hist.items())])
        out[label]=acc
    return out
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("kind",choices=("fixed","fresh"));ap.add_argument("input",type=Path);ap.add_argument("out",type=Path)
    args=ap.parse_args()
    result=(fixed if args.kind=="fixed" else fresh)(args.input)
    data=dict(kind=args.kind,summary=summarize(result,args.kind=="fixed"),profiles=result)
    save(args.out,data)
    for name,profile in data["summary"].items():
        print(name,[(side,info["eligible"],[(r["keys"],r["occupied"],r["count"]) for r in info["histogram"]]) for side,info in profile.items()])
