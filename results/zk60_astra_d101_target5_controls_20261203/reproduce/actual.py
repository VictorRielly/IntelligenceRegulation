"""Compare candidate operation sites to the independently measured first-parent block inventory."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
BASE=Path.cwd()/"results/zk60_astra_d101_target5_baseline_20261203"
sys.path.insert(0,str(BASE/"reproduce"))
from census import LABELS,native_lines
def read(p):return json.loads(p.read_bytes())
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def records(lines):
    for ln in lines:
        tag,_,rest=ln.partition(" ")
        if tag in ("D101_T5_OWNER","D101_T5_STORAGE","D101_T5_ROUTE","D101_T5_ACTUAL"):
            yield tag.removeprefix("D101_T5_"),dict(kv.split("=",1) for kv in rest.split())
def side_counts(lines,side,parent):
    groups={k:{} for k in ("ROUTE","ACTUAL","STORAGE")}
    owners=[];off=Counter()
    for tag,v in records(lines):
        block=int(v.pop("block"));role=v.pop("side")
        if tag=="OWNER":
            assert role==side;owners.append(block);continue
        if tag=="ROUTE" and v["active"]=="0":
            assert (role==side and block in parent["owner_blocks"]) or (role=="none" and block==-1)
            off[(v["path"],int(v["installed"]),role)]+=1
            continue
        assert role==side and block in parent["owner_blocks"] and block not in groups[tag],(tag,block,role)
        groups[tag][block]=v
    assert sorted(owners)==parent["owner_blocks"]
    ids=set(map(int,parent["eligible"]))
    assert all(set(g)==ids for g in groups.values())
    expected_unpaired=sum(v["calls"] for v in parent["ineligible"] if v["path"]=="unpaired")
    assert sum(off.values())==expected_unpaired and all(path=="unpaired" and installed==0 for path,installed,role in off)
    rows={}
    for block in sorted(ids):
        assert groups["ROUTE"][block]==dict(path="paired",installed="1",active="1")
        ref=parent["eligible"][str(block)]
        v={k:int(x) for k,x in groups["ACTUAL"][block].items()}
        assert v["deposits"]==v["actual_deposits"]==ref["visits"]
        assert v["occupied"]==v["actual_cells"]==ref["occupied"]
        assert v["keys"]==ref["keys"] and v["redundant"]==ref["redundant"]>=236448
        assert v["flushes"]+v["zero_skips"]==v["occupied"] and v["cancelled"]+v["all_zero"]==v["zero_skips"]
        assert 0<=v["zero_deposits"]<=v["actual_deposits"] and v["all_zero"]<=v["zero_deposits"]
        assert v["empty_slots"]+v["occupied"]==v["keys"]*(ref["width"]//256)
        storage={k:int(x) for k,x in groups["STORAGE"][block].items()}
        assert storage["tiles"]==256 and 1<=storage["peak_tiles"]<=storage["tiles"]
        assert storage["scratch_per_tile"]==32*16*16==8192
        assert storage["key_capacity"]==32 and storage["key_bytes"]==32*16
        assert storage["group_capacity"]>=ref["terms"] and storage["group_bytes"]==storage["group_capacity"]
        rows[str(block)]=dict(**v,low_traversals_saved=ref["visits"]-v["flushes"],
                              low_products_saved=255*(ref["visits"]-v["flushes"]),storage=storage)
    return dict(owners=sorted(owners),active=rows,off=[dict(path=p,installed=i,role=r,calls=n) for (p,i,r),n in sorted(off.items())])
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("counted",type=Path);ap.add_argument("out",type=Path);a=ap.parse_args()
    baseline=read(BASE/"FIXED_CENSUS.json")
    corpus=read(a.counted/"positive-controls/ordered-frames.json")
    actual={}
    for s,label in LABELS.items():
        parent=baseline["profiles"][label]
        log,=[p for p in (a.counted/"positive-controls").glob(s+"-*/native.log") if sha(p)==corpus[label]["native_log_sha256"]]
        lines=native_lines(log)
        i=lines.index("D101-T5-HONEST-VERIFY-BEGIN");j=lines.index("D101-HONEST|accepted")
        proof=[ln for ln in lines[:i] if " side=verify " not in ln]
        pair={role:side_counts(part,role,parent[role]) for role,part in (("prove",proof),("verify",lines[i+1:j]))}
        for k,prow in pair["prove"]["active"].items():
            vrow=pair["verify"]["active"][k]
            assert {f:v for f,v in prow.items() if f!="storage"}=={f:v for f,v in vrow.items() if f!="storage"}
            assert {f:v for f,v in prow["storage"].items() if f!="peak_tiles"}=={f:v for f,v in vrow["storage"].items() if f!="peak_tiles"}
        damaged=[v for tag,v in records(lines[j+1:]) if tag=="ROUTE"]
        assert all(v["active"]=="0" for v in damaged if v["path"]=="unpaired" or s=="legacy")
        assert sum(v["active"]=="1" for v in damaged)==parent["refusal_controls"]["eligible_calls"]
        actual[label]=dict(**pair,native_log_sha256=sha(log),damaged_checks=dict(refusals=3,active=sum(v["active"]=="1" for v in damaged),
                          inactive=sum(v["active"]=="0" for v in damaged)))
    obj=dict(baseline_sha256=sha(BASE/"FIXED_CENSUS.json"),profiles=actual)
    a.out.write_text(json.dumps(obj,indent=2)+"\n")
    for label,p in actual.items():
        for side in ("prove","verify"):
            v=list(p[side]["active"].values())
            print(label,side,len(v),sorted({(b["flushes"],b["cancelled"],b["all_zero"],b["zero_deposits"],b["empty_slots"]) for b in v}))
if __name__=="__main__":main()
