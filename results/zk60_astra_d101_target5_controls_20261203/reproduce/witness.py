"""Run a separate counted-kernel dense witness, seven decline cases and actual zero-source checks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
NATIVE=Path("ops/zkp-mvp/gpu-metal")
KERNEL=NATIVE/"wide/row_fold/native/bat_kernel.rs"
GUARD=Path(os.environ["D100_REPO"])/"scripts/zk60_resource_guard.py"
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("counted",type=Path);ap.add_argument("work",type=Path);ap.add_argument("--leaf",action="store_true");a=ap.parse_args()
    out=a.work.resolve()
    if not a.leaf:
        out.mkdir(parents=True,mode=0o700,exist_ok=False)
        subprocess.run([sys.executable,GUARD,"run","--class","build","--label","t5-independent-cell-and-decline-witness",
                        "--need-gib","6","--cap-gib","16","--wait-secs","900","--max-secs","1800","--log",out/"run.log",
                        "--result-json",out/"guard.json","--",sys.executable,"-B",__file__,a.counted.resolve(),out,"--leaf"],check=True)
        return
    assert os.environ["ZK60_GUARD_RUN_ID"]
    tree=out/"source"
    original=a.counted/"parity3-reference"
    for crate in ("wide","zkp-core"):shutil.copytree(original/NATIVE/crate,tree/NATIVE/crate)
    p=tree/KERNEL;before=digest(p);p.write_bytes(p.read_bytes()+(ROOT/"witness.rs.txt").read_bytes())
    rows=[]
    manifest=tree/NATIVE/"wide/native/Cargo.toml"
    for threads in (1,3,8):
        env={k:v for k,v in os.environ.items() if not k.startswith(("HL_","DYLD_","RUSTFLAGS","RUSTC_WRAPPER","CARGO_ENCODED_RUSTFLAGS"))}
        env.update(RAYON_NUM_THREADS=str(threads),CARGO_INCREMENTAL="0",CARGO_NET_OFFLINE="true")
        path=out/f"threads-{threads}.log"
        with path.open("x") as log:
            subprocess.run(["cargo","test","--release","--offline","--locked","--manifest-path",manifest,"--target-dir",out/"target","-j","3",
                            "--lib","--","--nocapture","--test-threads=1"],cwd=manifest.parent,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
        lines=path.read_text().splitlines()
        beg=next(i for i,ln in enumerate(lines) if ln.endswith("T5_WITNESS active_begin"))
        end=lines.index("T5_WITNESS active_end");subset=lines[beg+1:end]
        line,=[ln for ln in subset if ln.startswith("D101_T5_ACTUAL ")]
        values=dict(x.split("=",1) for x in line.split()[1:])
        assert [int(values[k]) for k in ("keys","deposits","occupied","flushes","zero_skips","redundant","actual_deposits","actual_cells","zero_deposits","cancelled","all_zero","empty_slots")]==[1,4,3,1,2,1,4,3,1,1,1,13],values
        declines=[]
        for ln in lines:
            if not ln.startswith("T5_WITNESS decline_begin "):continue
            k=ln.split()[-1];i=lines.index(ln);j=lines.index("T5_WITNESS decline_end "+k)
            assert not any("D101_T5_ACTUAL" in msg or "D101_T5_STORAGE" in msg for msg in lines[i+1:j])
            declines.append(k)
        assert len(set(declines))==7
        summary,=[ln for ln in lines if ln.startswith("test result:")]
        assert "42 passed; 0 failed; 1 ignored" in summary,summary
        rows.append(dict(threads=threads,suite=summary,witness=values,zero_activation_declines=declines,log_sha256=digest(path)))
    (out/"witness.json").write_text(json.dumps(dict(counted_kernel=before,witness_kernel=digest(p),runs=rows),indent=2)+"\n")
if __name__=="__main__":main()
