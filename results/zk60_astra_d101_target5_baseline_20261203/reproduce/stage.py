"""Stage independently verified baseline BAT counters on the retained production sources."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
REPO=Path.cwd()
NATIVE=Path("ops/zkp-mvp/gpu-metal")
PB=NATIVE/"hashline/src/private_block"
BAT=NATIVE/"wide/row_fold/native/bat.rs"
SOL=REPO/"results/zk60_sol_d101_target5_plan_20261203"
def read(p):return json.loads(p.read_bytes())
def save(p,x):p.write_text(json.dumps(x,indent=2)+"\n")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(*args):return subprocess.check_output(["git",*args],text=True).strip()
def load(name,p):
    sp=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);return m
D100=load("d100_t5",REPO/"results/zk60_astra_d100_20261202/reproduce/stage.py")
def one(s,a,b):
    if s.count(a)!=1:raise ValueError(f"anchor count {s.count(a)} for {a!r}")
    return s.replace(a,b)
def observe(tree,fixed_size=None):
    orig=tree/BAT;out=orig.with_suffix(".temp")
    pristine=sha(orig)
    subprocess.run([sys.executable,"-B",SOL/"stage_baseline_census.py",orig,out],check=True)
    baseline=sha(out)
    s=out.read_text();out.unlink()
    idx=s.index("use super::{")
    s=s[:idx]+(HERE/"owner.rs.txt").read_text()+"\n"+s[idx:]
    s,count=re.subn(r'eprintln!\((\s*)"D101_T5_BASELINE',r't5_line!(\1"D101_T5_BASELINE',s)
    assert count==3,count
    line="    let redundant = visits - occupied;"
    s=one(s,line,line+'''
    let (oracle_long, oracle_keys, oracle_visits, oracle_occupied) = t5_interval_union(terms, WIDTH);
    assert_eq!((oracle_long, oracle_keys, oracle_visits, oracle_occupied), (long - bad, covered.len(), visits, occupied));
    t5_line!("D101_T5_ORACLE long={} keys={} visits={} occupied={}", oracle_long, oracle_keys, oracle_visits, oracle_occupied);''')
    orig.write_text(s+"\n"+(HERE/"oracle.rs.txt").read_text())
    native=tree/NATIVE/"wide/row_fold/native.rs"
    native.write_text(one(native.read_text(),"pub use bat::SwitchBatch;","pub use bat::{SwitchBatch, t5_owner};"))
    marker="zk60_b6b_opening_dev::row_fold::native::t5_owner"
    spots={}
    for rel,expected in [("token_io/classify_run.rs",3),("token_io/classify_joint_run.rs",2),("run_fork.rs",4)]:
        p=tree/PB/rel
        lines=p.read_text().splitlines(keepends=True)
        out_lines=[];n=0
        for ln in lines:
            match=re.search(r'(?:let core = |let \(\[ic, oc\], _\) = |^\s*)protocol::(prove_core_(?:after|sealed)|verify_core)',ln)
            if match:
                side="prove" if match[1].startswith("prove") else "verify"
                indent=ln[:len(ln)-len(ln.lstrip())]
                out_lines.append(f'{indent}let _t5 = {marker}("{side}", k);\n')
                n+=1
            out_lines.append(ln)
        assert n==expected,(rel,n)
        p.write_text(''.join(out_lines));spots[rel]=n
    if fixed_size:
        fixture=tree/PB/("token_io/classify_cli.rs" if fixed_size==3 else "run_fork_tests.rs")
        s=fixture.read_text()
        anchor=("    if refusal_controls {\n        super::classify_run::verify_classify_run_with" if fixed_size==3
                else '    verify_run_with_forks(&fr, &public, &rc, 1).expect("D90 verifier");')
        repl=(anchor.replace("        super::",'        eprintln!("D101-T5-HONEST-VERIFY-BEGIN");\n        super::')
              if fixed_size==3 else '    eprintln!("D101-T5-HONEST-VERIFY-BEGIN");\n'+anchor)
        fixture.write_text(one(s,anchor,repl))
    return dict(pristine_bat=pristine,sol_bat=baseline,combined_bat=sha(orig),owner_sites=spots)
def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("original",type=Path);parser.add_argument("pin")
    parser.add_argument("out",type=Path);a=parser.parse_args();dst=a.out.resolve();dst.mkdir(mode=0o700,parents=True,exist_ok=False)
    src=a.original.resolve();manifest=read(src/"ordinary-parent/source-manifest.json");pin=git("rev-parse",a.pin+"^{commit}")
    old=manifest["revision"];trees={k:git("rev-parse",f"{pin}:{NATIVE}/{k}") for k in D100.CRATES}
    assert all(v==git("rev-parse",f"{old}:{NATIVE}/{k}") for k,v in trees.items())
    result=dict(pin=pin,parent=old,trees=trees,native_sha256=manifest["native_sha256"],sol_sources={
        name:sha(SOL/name) for name in ["stage_baseline_census.py","baseline_census.rs.txt","BASELINE_SCHEMA.md"]}, staged={})
    fixed=dst/"fixed";fixed.mkdir()
    for name in ("source-manifest.json","fixed-coin-source-manifest.json","inputs.py","parity_reader.py"):
        shutil.copyfile(src/"ordinary-parent"/name,fixed/name)
    records=read(src/"ordinary-parent/refusal-source-manifest.json")
    for size in (3,8):
        key=f"parity{size}-reference";tree=fixed/key;shutil.copytree(src/"ordinary-parent"/key,tree)
        before=D100.inventory(D100.snapshot(tree));assert before==records[key]["source_sha256"]
        note=observe(tree,size);after=D100.inventory(D100.snapshot(tree));result["staged"][key]=dict(before=before,after=after,**note)
        records[key].update(before_census=before,source_sha256=after,**note)
    save(fixed/"refusal-source-manifest.json",records)
    fresh=dst/"fresh";tree=fresh/"reference";shutil.copytree(src/"parent/reference",tree);(fresh/"study").mkdir()
    before=D100.inventory(D100.snapshot(tree));assert before==manifest["reference"]["source_sha256"]
    note=observe(tree);result["staged"]["fresh"]=dict(before=before,after=D100.inventory(D100.snapshot(tree)),**note)
    for name in ("build.py","inputs.py","fixture-pin.json"):shutil.copyfile(src/"parent"/name,fresh/name)
    save(dst/"sources.json",result)
if __name__=="__main__":main()
