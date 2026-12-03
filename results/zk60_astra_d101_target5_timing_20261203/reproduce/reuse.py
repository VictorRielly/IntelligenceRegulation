"""Reuse authenticated release programs only after independently reconstructing their exact source inventories."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
REPO=Path.cwd()
def load(name,p):
    s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def read(p):return json.loads(p.read_bytes())
def save(p,v):p.write_text(json.dumps(v,indent=2)+"\n")
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("old",type=Path);ap.add_argument("new",type=Path);ap.add_argument("scopes",nargs="+",choices=("reference","instrumented"));ap.add_argument("--cross",type=Path)
    a=ap.parse_args();old=a.old.resolve();new=a.new.resolve()
    d=load("d100_stage",REPO/"results/zk60_astra_d100_20261202/reproduce/stage.py");build=load("d100_build",new/"build.py")
    assert sha(old/"build.py")==sha(new/"build.py")
    orig,next_=read(old/"source-manifest.json"),read(new/"source-manifest.json")
    assert orig["native_sha256"]==next_["native_sha256"] and orig["resident_sha256"]==next_["resident_sha256"]
    saved=read(old/"study/example-binaries.json");bins={};note={}
    ref=read(a.cross)["candidate_programs"] if a.cross else read(old/"validated-binaries.json")["binaries"]
    for arm in a.scopes:
        expected=next_[arm]["source_sha256"] if arm=="reference" else read(new/"timers.json")["instrumented_source_sha256"]
        assert d.inventory(d.snapshot(old/arm))==d.inventory(d.snapshot(new/arm))==expected
        with tempfile.TemporaryDirectory(dir=new) as td:
            projected=build.example_sources(new,arm,Path(td))
        for kind in ("metal","cpu"):
            k=arm+"-"+kind;row=saved[k];rel=Path("target-"+k)/"release/examples/zk60_classify";binary=old/rel
            assert (binary.stat().st_size,sha(binary))==(row["bytes"],row["sha256"])
            assert (row["source_sha256"],row["source_files"])==(projected["source_sha256"],projected["source_files"])
            assert row["sha256"]==ref[kind if a.cross else k]["sha256"]
            dest=new/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.symlink_to(binary.resolve(strict=True));bins[k]=row
        exe=Path((old/(arm+"-test-bin")).read_text().strip()).resolve(strict=True)
        expected_bin=ref["synthetic_metal" if a.cross else arm+"-J31"]
        assert sha(exe)==expected_bin["sha256"] and exe.stat().st_size==expected_bin["bytes"]
        (new/(arm+"-test-bin")).write_text(str(exe))
        guards={}
        for what in ("examples","tests"):
            src,=[i for i in old.glob("build-"+arm+"-"+what+"-*/guard.json") if read(i)["exit"]==0]
            g=read(src);assert not any(g[x] for x in ("guard_killed","refused","guard_error","gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))
            gout=new/("build-"+arm+"-"+what+"-reused");gout.mkdir();shutil.copyfile(src,gout/"guard.json")
            guards[what]=dict(run_id=g["run_id"],original_guard_sha256=sha(src))
        note[arm]=dict(source=expected,examples=projected,test_binary=expected_bin["sha256"],guards=guards)
    save(new/"study/example-binaries.json",bins)
    save(new/"release-reuse.json",dict(original=orig["revision"],measured=next_["revision"],scopes=note))
if __name__=="__main__":main()
