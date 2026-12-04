"""Collect six native, equally instrumented W16R2 windows with the original prove/check boundaries."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from decision import ORDER,decide
from frames import archive

REPO=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
sys.path.insert(0,str(REPO/"results/zk60_astra_d100_20261202/reproduce/runners"))
sys.path.insert(0,str(REPO/"results/zk60_astra_20261026/app_small_receipt_20261129"))
from account import phases
from assemble import admission
import boundary_run
def read(p):
    return json.loads(p.read_bytes())
def save(p,v):
    p.write_text(json.dumps(v,indent=2)+"\n")
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def summarize(trial,stage,count=10):
    g=admission(trial)
    gpu=max(g["guard"]["peak_vram_mib"]/1024,max(v[3] for v in read(trial/"activity.json"))/2**30)
    assert gpu<=32 and g["guard"]["peak_rss_gib"]<=64
    d=trial/"instrumented"
    sides={};roles={}
    for role in ("prove","check"):
        events=read(d/(role+".json"))
        native=sorted((x for x in phases(d/(role+".phases.tsv")) if x.label=="request "+role),key=lambda x:x.a)
        assert len(events)==len(native)==count
        assert len((d/(role+".w2.tsv")).read_text().splitlines())==1
        for idx,(r,n) in enumerate(zip(events,native)):
            assert r["index"]==idx and r["status"]==("proved" if role=="prove" else "checked") and r["frames"]==28
            assert r["start"]<=n.a<n.b<=r["end"]+.003 and abs(r["cpu_s"]-(n.d-n.c))<.07
        sides[role]=dict(warm_native_request_wall_s=native[0].b-native[0].a,native_request_wall_s=[n.b-n.a for n in native[1:]],
                         process_core_s=[n.d-n.c for n in native[1:]],caller_wall_s=[r["wall_s"] for r in events[1:]],
                         phase_sha256=sha(d/(role+".phases.tsv")),empty_w2_sha256=sha(d/(role+".w2.tsv")))
        roles[role]=events
    checked=[]
    for p,c in zip(roles["prove"],roles["check"]):
        assert p["receipt_bytes"]==c["receipt_bytes"]
        receipt=d/f'pass-{c["index"]}'/"public/receipt"
        statement=receipt/"statement/statement.json"
        assert c["statement_sha256"]==sha(statement)
        st=read(statement)
        assert st["T"]==128 and st["content_length_n"]==52 and st["blocks"]==26 and st["whole_run_floor_bits"]>=97
        assert st["verdict"]=="not-flagged"
        frames=sorted(receipt.glob("segment-*.bin"))
        assert [f.name for f in frames]==[f"segment-{j:03}.bin" for j in range(28)]
        assert sum(f.stat().st_size for f in frames)==c["receipt_bytes"]
        checked.append(c["statement_sha256"])
    assert len(set(checked))==count
    return dict(admission=g,peak_gpu_gib=gpu,sides=sides,verified=count,verified_statements=checked,frames=28*count,
                receipt_bytes=[p["receipt_bytes"] for p in roles["prove"]],driver=read(stage/"driver.json"))
def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument("drivers",type=Path);pa.add_argument("out",type=Path)
    pa.add_argument("--release-verified-frames",action="store_true",help="release only an accepted window's payloads after writing its frame inventory")
    a=pa.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True,mode=0o700)
    helper=REPO/"results/zk60_astra_d101_target2_20261203/reproduce/quiet_command.py"
    env=dict(os.environ,D100_REPO=str(REPO))
    for role in ("prove","verify"):
        env["D100_"+role.upper()+"_EXPORT"]=str(boundary_run.local_export(role))
    fixture=Path(env["D100_CLASSIFIER_FIXTURE"]).resolve(strict=True)
    assert (fixture/"content.ids").is_file()
    rows=[]
    for i,v in enumerate(ORDER,1):
        stage=(a.drivers/v).resolve(strict=True);drv=read(stage/"driver.json")
        assert drv["variant"]==v and drv["warm"]==1 and drv["measured"]==9
        for dev in ("cpu","metal"):
            assert sha(stage/f"target-instrumented-{dev}/release/examples/zk60_classify")==drv["programs"][dev]["sha256"]
        record=out/f"window-{i}-{v}.json"
        if record.is_file():
            row=read(record)
            assert row["setting"]==v and row["order"]==i and row["driver"]==drv
            assert row["trial"] in [f"t5-w16-layout-{i}-{v}-{j}" for j in (1,2,3)]
            archive(out/row["trial"],row,a.release_verified_frames)
            rows.append(row)
            continue
        excluded=[]
        for j in range(1,4):
            name=f"t5-w16-layout-{i}-{v}-{j}";trial=out/name
            if not trial.exists():
                subprocess.run([sys.executable,"-B",helper,"--label",name,"--out",trial,"--",
                                sys.executable,"-B",stage/"threeb.py","W16R2",trial],env=env)
            g=read(trial/"guard.json")
            if g["exit"]:
                if j==3 or "outside contention" not in (trial/"run.log").read_text(errors="replace").lower():
                    raise RuntimeError((g["run_id"],g["exit"],str(trial)))
                excluded.append(dict(run_id=g["run_id"],reason="outside contention",trial=name));continue
            row=summarize(trial,stage)
            row.update(setting=v,order=i,excluded=excluded,trial=name)
            rows.append(row);save(record,row)
            archive(trial,row,a.release_verified_frames)
            print(i,v,g["run_id"],row["verified"],"native checks",flush=True)
            break
    result=decide(rows);save(out/"WINDOWS.json",rows);save(out/"DECISION.json",result)
if __name__=="__main__":main()
