"""Audit raw resources, guard identities and timed receipt inventories after native windows finish."""
import argparse
import hashlib
import json
from pathlib import Path

ORDER = ["parent","candidate","candidate","parent"]
def read(p):
    return json.loads(p.read_bytes())
def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()
def trained(run, receipts):
    output = []
    for arm in ("reference","instrumented"):
        data = receipts[arm]
        for i,nbytes in enumerate(data["receipt_bytes"]):
            receipt = run/arm/f"pass-{i}"/"public/receipt"
            statement = receipt/"statement/statement.json"
            assert digest(statement) == data["statement_sha256"]["check"][i]
            s = read(statement)
            assert (s["T"],s["content_length_n"],s["blocks"],s["verdict"]) == (128,52,26,"not-flagged")
            paths=sorted(receipt.glob("segment-*.bin"))
            assert [p.name for p in paths]==[f"segment-{j:03}.bin" for j in range(28)]
            assert sum(p.stat().st_size for p in paths)==nbytes
            ident = hashlib.sha256("".join(digest(p) for p in paths).encode()).hexdigest()
            output.append(dict(arm=arm,request=i,frames=28,bytes=nbytes,id=ident,floor_bits=s["whole_run_floor_bits"]))
    return output
def synthetic(run, modes):
    result=[]
    for mode in modes:
        events=read(run/(mode+".events.json"))
        made={r["request"]:r for r in events if r["event"]=="proof_complete"}
        done=[r for r in events if r["event"]=="check_end"]
        floors={r["request"]:r["floor_bits"] for r in events if r["event"]=="prove_end"}
        assert len(done)==len(made)==len(floors)==(8 if mode=="stream" else 4)
        for r in done:
            i=r["request"]
            p=made[i]
            folder=run/mode/f"q{i}"
            assert r["accepted"] and r["receipt_id"]==p["receipt_id"]==(folder/"receipt.id").read_text()
            assert r["bytes"]==p["bytes"] and r["frames"]==34
            names=["d55-head.bin",*[f"d55-fork-{j:03}.bin" for j in range(32)],"d55-tail.bin"]
            paths=[folder/"frames"/n for n in names]
            assert {p.name for p in (folder/"frames").iterdir()}==set(names)
            assert sum(p.stat().st_size for p in paths)==r["bytes"]
            result.append(dict(arm=mode,request=i,frames=34,bytes=r["bytes"],id=r["receipt_id"],floor_bits=floors[i]))
    return result
def audit(stage, timing, profile):
    rows=read(timing/(profile+"-results.json"))
    result=[]
    for i,(name,r) in enumerate(zip(ORDER,rows),1):
        assert r["setting"]==name and r["order"]==i
        if profile=="STREAM":
            run,=[p for p in timing.glob(f"t5-ordinary-stream-{i}-{name}-*") if (p/"guard.json").is_file() and read(p/"guard.json")["run_id"]==r["admission"]["guard"]["run_id"]]
            accepted=synthetic(run,["stream"])
            assert set(r["receipt_ids"])=={p["id"] for p in accepted}
        else:
            n=read(timing/f"{profile}-{i}-{name}-native.json")
            run=stage/name/"study"/n["run"]
            accepted=synthetic(run,["reference","serial"]) if profile=="J31" else trained(run,r["receipts"])
        g=read(run/"guard.json")
        assert g["run_id"]==r["admission"]["guard"]["run_id"] and g["exit"]==0
        peak=max(g["peak_vram_mib"]/1024,max(x[3] for x in read(run/"activity.json"))/2**30)
        assert 0<g["peak_rss_gib"]<=64 and 0<peak<=32
        assert all(x["floor_bits"]>=97 for x in accepted)
        result.append(dict(order=i,setting=name,run_id=g["run_id"],rss_gib=g["peak_rss_gib"],gpu_gib=peak,
                           guard_sha256=digest(run/"guard.json"),activity_sha256=digest(run/"activity.json"),accepted=accepted))
    return result
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("stage","timing","output"):p.add_argument(k,type=Path)
    p.add_argument("--serial-only",action="store_true")
    a=p.parse_args()
    names=["J","J31","W16R2"] if a.serial_only else ["J","J31","W16R2","STREAM"]
    profiles={k:audit(a.stage,a.timing,k) for k in names}
    runs=[r for values in profiles.values() for r in values]
    receipts=[v for r in runs for v in r["accepted"]]
    assert len(runs)==len({r["run_id"] for r in runs})==(12 if a.serial_only else 16)
    assert len(receipts)==len({r["id"] for r in receipts})==(80 if a.serial_only else 112)
    frames=sum(r["frames"] for r in receipts)
    assert frames==(2432 if a.serial_only else 3520)
    result=dict(unique_verified=len(receipts),verified_frames=frames,minimum_floor_bits=min(x["floor_bits"] for x in receipts),
                max_rss_gib=max(r["rss_gib"] for r in runs),max_gpu_gib=max(r["gpu_gib"] for r in runs),profiles=profiles)
    a.output.write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    main()
