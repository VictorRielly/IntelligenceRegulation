"""Build both fixture-only stream test executables and preserve their guarded provenance."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

def read(p):
    return json.loads(p.read_bytes())

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def main():
    work=Path(sys.argv[1]).resolve()
    repo=Path(os.environ["D100_REPO"]).resolve()
    sys.path.insert(0,str(repo/"results/zk60_astra_d100_20261202/reproduce/runners"))
    from assemble import gdata
    adapters=[]
    for arm in ("parent","candidate"):
        src=work/("plain-stream-"+arm)
        record=read(src/"adapter.json")
        assert record["revision"]==read(work/"stage"/arm/"validated-binaries.json")["timers"]["revision"]
        pointer=src/"reference-test-bin"
        previous=[g for g in src.glob("build-reference-tests-*/guard.json") if read(g)["exit"]==0]
        if not (previous and pointer.is_file() and Path(pointer.read_text().strip()).is_file()):
            env=dict(os.environ,ZK60_GUARD_HISTORY=str(src/"build-history.jsonl"))
            subprocess.run([sys.executable,"-B",src/"build.py","reference","tests"],env=env,check=True)
        evidence,=[gdata(g) for g in src.glob("build-reference-tests-*/guard.json") if read(g)["exit"]==0]
        exe=Path(pointer.read_text().strip())
        adapters.append(dict(arm=arm,source=record,binary_sha256=sha(exe),bytes=exe.stat().st_size,guard=evidence))
        print(arm,evidence["run_id"],adapters[-1]["binary_sha256"],flush=True)
    assert len({r["source"]["after"] for r in adapters})==len({r["source"]["before"] for r in adapters})==1
    (work/"stream-binaries.json").write_text(json.dumps(adapters,indent=2)+"\n")
if __name__=="__main__":
    main()
