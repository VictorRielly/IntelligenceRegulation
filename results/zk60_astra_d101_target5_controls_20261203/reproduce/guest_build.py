"""Build a frozen first-parent CPU-only J31 verifier with a receipt-readback test entry point."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
NATIVE=Path("ops/zkp-mvp/gpu-metal")
HERE=Path(__file__).resolve().parent
REPO=Path(os.environ["D100_REPO"])
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("parent",type=Path);ap.add_argument("out",type=Path);ap.add_argument("--leaf",action="store_true");a=ap.parse_args()
    out=a.out.resolve();parent=a.parent.resolve();os.umask(0o077)
    if not a.leaf:
        out.mkdir(parents=True,mode=0o700,exist_ok=False)
        sp.run([sys.executable,REPO/"scripts/zk60_resource_guard.py","run","--class","build","--label","t5-first-parent-only-cpu-verifier",
                "--need-gib","12","--cap-gib","32","--wait-secs","900","--max-secs","3600","--log",out/"build.log","--result-json",out/"guard.json","--",
                sys.executable,"-B",__file__,parent,out,"--leaf"],check=True)
        return
    assert os.environ["ZK60_GUARD_RUN_ID"]
    tree=out/"source"
    shutil.copytree(parent/"reference",tree)
    spec=importlib.util.spec_from_file_location("stage",REPO/"results/zk60_astra_d100_20261202/reproduce/stage.py")
    d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
    old=d.inventory(d.snapshot(tree))
    assert old==json.loads((parent/"source-manifest.json").read_bytes())["reference"]["source_sha256"]
    p=tree/NATIVE/"hashline/src/private_block/run_fork_tests.rs"
    p.write_bytes(p.read_bytes()+(HERE/"guest_j31.rs.txt").read_bytes())
    env={k:v for k,v in os.environ.items() if not k.startswith(("HL_","DYLD_","RUSTFLAGS","RUSTC_WRAPPER","CARGO_ENCODED_RUSTFLAGS"))}
    env.update(CARGO_INCREMENTAL="0",CARGO_NET_OFFLINE="true")
    crate=tree/NATIVE/"hashline"
    output=sp.check_output(["cargo","test","--release","--offline","--locked","--no-default-features","--manifest-path",crate/"Cargo.toml",
                            "--lib","--no-run","--message-format=json-render-diagnostics","--target-dir",out/"target","-j","3"],cwd=crate,env=env,text=True)
    events=[json.loads(s) for s in output.splitlines() if s.startswith("{")]
    exe,=[Path(e["executable"]) for e in events if e.get("reason")=="compiler-artifact" and e.get("executable") and e["target"]["name"]=="hashline" and e["profile"]["test"]]
    (out/"binary.path").write_text(str(exe))
    (out/"build.json").write_text(json.dumps(dict(binary_sha256=digest(exe),before=old,source_sha256=d.inventory(d.snapshot(tree)),
           guest_code_sha256=digest(HERE/"guest_j31.rs.txt"),features=[],guard=os.environ["ZK60_GUARD_RUN_ID"]),indent=2)+"\n")
if __name__=="__main__":main()
