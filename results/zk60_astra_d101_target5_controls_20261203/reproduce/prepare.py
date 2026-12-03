"""Authenticate the two-file candidate and stage ordinary and counted native controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
HERE=Path(__file__).resolve().parent
REPO=Path.cwd()
NATIVE="ops/zkp-mvp/gpu-metal"
BASE="7895240ac7f3e6ed4b825beebe3cb0f841072db7"
PIN="a6fb204c43c55bca5c1927351c5851cd55c23042"
TREE="ccfd0e84799658916f5d53091f703df0f917d2e4"
PATCH="5e1b80f7562d6fc72d19b01d7560c4ba7904a46bd5c8b67ec96a19fe00c4c80f"
CRATES=("hashline","zkp-core","wide","multiproof","private-block-kernel","private-block-kernel-shaped")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_pins(env,patch):
    def git(*args):return sp.check_output(["git",*args],env=env)
    assert sha(patch)==PATCH
    assert git("show","-s","--format=%H %P %T",PIN).decode().split()==[PIN,BASE,TREE]
    files=[NATIVE+"/wide/row_fold/native/"+k for k in ("bat.rs","bat_kernel.rs")]
    assert git("diff","--name-only",BASE,PIN).decode().splitlines()==files
    pins={}
    for rev in (BASE,PIN):
        pins[rev]=dict(trees={k:git("rev-parse",f"{rev}:{NATIVE}/{k}").decode().strip() for k in CRATES},
                       files={k:hashlib.sha256(git("show",rev+":"+k)).hexdigest() for k in files})
    assert [k for k in CRATES if pins[BASE]["trees"][k]!=pins[PIN]["trees"][k]]==["wide"]
    return pins
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ("prior_fixed","baseline_fixed","sol_overlay","patch","out"):ap.add_argument(k,type=Path)
    ap.add_argument("--alternate-objects",type=Path)
    a=ap.parse_args();env=dict(os.environ)
    if a.alternate_objects:env["GIT_ALTERNATE_OBJECT_DIRECTORIES"]=str(a.alternate_objects.resolve(strict=True))
    w=a.out.resolve();w.mkdir(parents=True,mode=0o700,exist_ok=False)
    metadata=check_pins(env,a.patch)
    recipes=REPO/"results/zk60_astra_d101_target3b_20261203/reproduce"
    for tag,rev in (("parent",BASE),("candidate",PIN)):
        sp.run([sys.executable,"-B",recipes/"stage_native.py",rev,w/tag],env=env,check=True)
        sp.run([sys.executable,"-B",recipes/"stage_fixed.py",w/tag,w/("ordinary-"+tag)],check=True)
    sp.run([sys.executable,"-B",recipes/"reuse_parent.py",a.prior_fixed,w/"ordinary-parent"],check=True)
    sp.run([sys.executable,"-B",HERE/"stage_counted.py",w/"ordinary-candidate",w/"ordinary-parent",a.baseline_fixed,a.sol_overlay,w/"counted"],check=True)
    (w/"pins.json").write_text(json.dumps(metadata,indent=2)+"\n")
if __name__=="__main__":main()
