"""Stage or run the two-lane stream against ordinary native proof code without per-command GPU tracing."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
REPO=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
T2=REPO/"results/zk60_astra_d101_target2_20261203/reproduce"
D100=REPO/"results/zk60_astra_d100_20261202/reproduce"
NATIVE="ops/zkp-mvp/gpu-metal/"
FIXTURE=NATIVE+"hashline/src/private_block/d101_j31_stream.rs"
def read(p):return json.loads(p.read_bytes())
def save(p,x):p.write_text(json.dumps(x,indent=2)+"\n")
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def one(s,a,b):
    assert s.count(a)==1,a;return s.replace(a,b)
def stage(parent,out):
    sp=importlib.util.spec_from_file_location("d100_stage",D100/"stage.py")
    d=importlib.util.module_from_spec(sp);sp.loader.exec_module(d)
    base=parent/"reference";out.mkdir(parents=True,mode=0o700,exist_ok=False)
    before=d.snapshot(base);manifest=read(parent/"source-manifest.json")
    assert d.inventory(before)==manifest["reference"]["source_sha256"]
    target=out/"reference";shutil.copytree(base,target);p=target/FIXTURE
    s=p.read_text()
    s=one(s,'''    if run.mode == "stream" && name == "steady" {
        gpu_window(req(0), start, last);
    }
''',"")
    s=one(s,'''    if mode == "stream" {
        assert!(
            std::env::var_os("HL_A27_GPU_TRACE").is_some_and(|p| !p.is_empty()),
            "stream requires an A27 trace prefix in an existing directory"
        );
    }''','''    assert!(std::env::var_os("HL_A27_GPU_TRACE").is_none());''')
    s=one(s,"    });\n    crate::gpu::metal_trace_flush();\n}","    });\n}")
    p.write_text(s);after=d.snapshot(target)
    assert before.keys()==after.keys() and [k for k in before if before[k]!=after[k]]==[FIXTURE]
    for k in ("build.py","inputs.py"):shutil.copyfile(parent/k,out/k)
    (out/"study").mkdir()
    save(out/"adapter.json",dict(revision=manifest["revision"],native_sha256=manifest["native_sha256"],ordinary_reference_sha256=d.inventory(before),
                                source_sha256=d.inventory(after),changed_file=FIXTURE,before=hashlib.sha256(before[FIXTURE]).hexdigest(),after=sha(p)))
def leaf(root,out):
    assert os.environ["ZK60_GUARD_RUN_ID"]
    exe=Path((root/"reference-test-bin").read_text().strip())
    env={k:v for k,v in os.environ.items() if not k.startswith(("HL_","A26_FIXED_","DYLD_","D100_","D101_"))}
    env.update(HL_GPU="1",HL_GPU_REQUIRED="1",HL_PB_ORACLE="0",HL_PB_TIMING="0",HL_D100_MODE="stream",
               HL_D100_PER_SLOT="3",HL_D100_OUT=str(out/"stream"),HL_D101_RELEASE_BEFORE_JOIN="1",HL_D101_FORK_SLOTS="8",
               HL_METAL_FUSED_RS="1",HL_METAL_SPARSE_FOLD="1",HL_B6B_WIDE_NTT="metal",HL_B6B_WIDE_COMMIT="metal",
               HL_B6B_FIRST_FOLD="metal",HL_B6B_FIRST_FOLD_SLOTS="1",RAYON_NUM_THREADS="8")
    log=out/"native.log"
    with log.open("x") as l:
        subprocess.run([exe,"--exact","--ignored","--nocapture","--test-threads=1","private_block::run::fork::tests::d101_j31_stream::d101_j31_stream_study"],
                       cwd=out,env=env,stdout=l,stderr=subprocess.STDOUT,check=True)
    ev=[json.loads(ln.split("D100 ",1)[1]) for ln in log.read_text().splitlines() if "D100 {" in ln]
    assert not any(v["event"]=="gpu_window" for v in ev)
    save(out/"stream.events.json",ev)
    save(out/"stream.source.json",dict(adapter=read(root/"adapter.json"),binary_sha256=sha(exe)))
def summarize(out):
    sys.path.insert(0,str(T2))
    from schedule_trace import schedule_trace
    sys.path.insert(0,str(D100/"runners"))
    from assemble import admission
    e=read(out/"stream.events.json");schedule=schedule_trace(e,1,8)
    accepted=[v for v in e if v["event"]=="check_end"];p={v["request"]:v for v in e if v["event"]=="proof_complete"}
    assert len(accepted)==len(p)==len({v["receipt_id"] for v in accepted})==8
    assert {v["request"] for v in accepted}==set(p)
    for a in accepted:
        b=p[a["request"]]
        assert a["accepted"] and a["frames"]==34 and a["bytes"]==b["bytes"] and a["receipt_id"]==b["receipt_id"] and a["slot"]==b["slot"] and a["wave"]==b["wave"]
    audit=admission(out);g=audit["guard"]
    steady,=[v for v in e if v["event"]=="wave_end" and v["wave"]=="steady"]
    begin=steady["start_host_s"];last=steady["last_proof_host_s"];end=steady["host_s"]
    q1=last-begin;q2=end-begin
    assert 0<q1<=q2 and abs(q1-steady["queue_to_last_proof_s"])<.00001 and abs(q2-steady["through_check_s"])<.00001
    assert len([v for v in accepted if v["wave"]=="steady"])==6 and steady["positions"]==768
    assert all(v["host_s"]>=last for v in e if v["event"]=="check_begin" and v["wave"]=="steady")
    peak=max(g["peak_vram_mib"]/1024,max(v[3] for v in read(out/"activity.json"))/2**30)
    assert g["peak_rss_gib"]<=64 and peak<=32
    return dict(admission=audit,driver=read(out/"stream.source.json"),verified=8,frames_per_request=34,
                receipt_ids=[v["receipt_id"] for v in sorted(accepted,key=lambda v:v["request"])],peak_rss_gib=g["peak_rss_gib"],
                peak_gpu_gib=peak,schedule=schedule,windows={k:dict(seconds=s,positions=768,positions_per_second=768/s)
                    for k,s in (("queue_to_last_proof",q1),("queue_through_last_check",q2))})
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("action",choices=("stage","leaf","read"));ap.add_argument("src",type=Path);ap.add_argument("dest",type=Path)
    a=ap.parse_args();src=a.src.resolve();dest=a.dest.resolve()
    if a.action=="stage":stage(src,dest)
    elif a.action=="leaf":leaf(src,dest)
    else:save(dest,summarize(src))
if __name__=="__main__": main()
