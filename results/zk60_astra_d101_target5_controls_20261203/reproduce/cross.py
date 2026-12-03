"""Read production candidate receipts with independent first-parent CPU-only native executables."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess as sp
import sys
REPO=Path(os.environ["D100_REPO"]).resolve()
HERE=Path(__file__).resolve().parent
BASE=REPO/"results/zk60_astra_d101_target5_baseline_20261203"
def read(p):return json.loads(p.read_bytes())
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def save(p,x):p.write_text(json.dumps(x,indent=2)+"\n")
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ("stage","frozen_trained","guest_build","out"):ap.add_argument(k,type=Path)
    ap.add_argument("--leaf",action="store_true");a=ap.parse_args()
    w,frozen,guest,out=[p.resolve() for p in (a.stage,a.frozen_trained,a.guest_build,a.out)]
    os.umask(0o077)
    if not a.leaf:
        out.mkdir(parents=True,mode=0o700,exist_ok=False)
        env=dict(os.environ,ZK60_GUARD_HISTORY=str(out/"guard-history.jsonl"),ZK60_GUARD_VRAM_CAP_MIB="32768")
        sp.run([sys.executable,REPO/"scripts/zk60_resource_guard.py","run","--class","gpu","--label","t5-candidate-to-frozen-cpu",
                "--need-gib","32","--cap-gib","64","--wait-secs","900","--max-secs","3600","--log",out/"native.log","--result-json",out/"guard.json",
                "--",sys.executable,"-B",__file__,w,frozen,guest,out,"--leaf"],env=env,check=True)
        return
    assert os.environ["ZK60_GUARD_RUN_ID"]
    requests=out/"requests";requests.mkdir()
    spec=importlib.util.spec_from_file_location("baseline_fresh",BASE/"reproduce/fresh.py")
    f=importlib.util.module_from_spec(spec)
    argv=sys.argv
    try:
        sys.argv=[str(BASE/"reproduce/fresh.py"),str(w/"candidate"),str(requests)]
        spec.loader.exec_module(f)
    finally: sys.argv=argv
    parent=read(w/"parent/source-manifest.json");old=read(frozen/"source-manifest.json")
    assert parent["native_sha256"]==old["native_sha256"] and parent["resident_sha256"]==old["resident_sha256"]
    cpu=frozen/"target-reference-cpu/release/examples/zk60_classify"
    b=read(frozen/"study/example-binaries.json")["reference-cpu"]
    assert b["sha256"]==sha(cpu) and b["source_sha256"]==parent["resident_sha256"]
    cf=f.build_provenance()
    current=read(w/"candidate/source-manifest.json")
    assert cf["cpu"]["source_sha256"]==cf["metal"]["source_sha256"]==current["resident_sha256"]
    guest_bin=Path((guest/"binary.path").read_text().strip());guest_record=read(guest/"build.json")
    assert not guest_record["features"] and guest_record["binary_sha256"]==sha(guest_bin)
    assert guest_record["before"]==parent["reference"]["source_sha256"]
    for role in ("prove","verify"):os.environ["D100_"+role.upper()+"_EXPORT"]=str(f.boundary_run.local_export(role))
    fixture=f.fixture_identity(f.fixture_root())
    assert fixture==read(BASE/"SOURCE.json")["fixture"]
    res={}
    for s in ("v1","v2","joint","legacy"):
        record=f.trained(s,0)
        case=requests/(s+"-0")
        model=f.export("verify");flag,part,pin=f.PROFILES[s]
        env=f.clean();env.update(ZK60_MODELS=str(f.NATIVE_MODELS),RAYON_NUM_THREADS="4",HL_GPU="0",HL_GPU_REQUIRED="0",HL_PB_TIMING="0",HL_PB_ORACLE="0")
        args=[cpu,"input-owner","--export",model,"--tables",model/"token_io","--policy",f.driver.POLICY,"--label",f.driver.CONTEXT,flag,
              "--expect-statement",pin,"--min-bits","97","--artifact",case/"public/receipt","--decommitment",case/"owner/input.dec","--content-file",f.fixture_root()/"content.ids"]
        log=case/"parent-cpu.log"
        with log.open("x") as l:sp.run(args,cwd=case,env=env,stdout=l,stderr=sp.STDOUT,check=True)
        events=[json.loads(ln) for ln in log.read_text().splitlines() if ln.startswith("{")]
        ev,=[v for v in events if v["event"]=="content-checked"]
        assert ev["verdict"]=="not-flagged" and ev["content_total"]==52 and ev["range"]==[0,52]
        after=[sha(p) for p in sorted((case/"public/receipt").glob("segment-*.bin"))]
        assert after==[r["sha256"] for r in record["ordered_frames"]]
        res[s]=dict(receipt=record,frozen_cpu_event=ev,frozen_cpu_log_sha256=sha(log))
        print(s,"ordinary parent CPU checked exact candidate receipt",flush=True)
    f.synthetic()
    synth=read(requests/"j31/accepted.json");assert len(synth)==4
    env=f.clean()
    env.update(HL_GPU="0",HL_GPU_REQUIRED="0",HL_PB_TIMING="0",HL_PB_ORACLE="0",RAYON_NUM_THREADS="4",T5_PUBLIC_J31_RECEIPTS=str(requests/"j31/reference"))
    log=requests/"j31/parent-cpu.log"
    with log.open("x") as l:
        sp.run([guest_bin,"--exact","--ignored","--nocapture","--test-threads=1","private_block::run::fork::tests::t5_parent_cpu_guest_j31"],cwd=out,env=env,stdout=l,stderr=sp.STDOUT,check=True)
    rows=[]
    for line in log.read_text().splitlines():
        if "D101_T5_CPU_J31 " in line:
            rows.append(dict(kv.split("=",1) for kv in line.split("D101_T5_CPU_J31 ",1)[1].split()))
    assert len(rows)==4
    sr={r["request"]:r for r in synth}
    for row in rows:
        ref=sr[int(row["request"])]
        assert ref["receipt_id"]==row["receipt_id"] and ref["bytes"]==int(row["bytes"]) and ref["floor_bits"]==int(row["floor"]) and int(row["frames"])==34
    res["J31"]=dict(receipts=synth,parent_cpu=rows,native_log_sha256=sha(log))
    save(out/"CROSS_CPU.json",dict(guard=os.environ["ZK60_GUARD_RUN_ID"],first_parent=parent["revision"],candidate=current["revision"],fixture=fixture,
                                 trained_parent_binary=b,synthetic_parent_binary=guest_record,candidate_programs=cf,profiles=res))
    print("8 distinct candidate receipts admitted by independent CPU-only parent binaries",flush=True)
if __name__=="__main__":main()
