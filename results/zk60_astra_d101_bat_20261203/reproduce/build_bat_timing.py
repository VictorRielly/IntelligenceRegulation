"""Build the separately staged Target 1b profiling and trained J executables through the shared guard."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def main():
    profile=Path(sys.argv[1]).resolve()
    standard=Path(sys.argv[2]).resolve()
    repo=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    env=dict(os.environ,D100_REPO=str(repo))
    for root,arm,mode in ((profile/"profile","instrumented","tests"),
                          (standard,"reference","examples"),(standard,"instrumented","examples")):
        label=f"astra-t1b-{arm}-{mode}"
        dest=root/(label+"-build")
        dest.mkdir(mode=0o700,exist_ok=True)
        result=dest/"guard.json"
        if not result.exists() or json.loads(result.read_bytes())["exit"]!=0:
            subprocess.run([sys.executable,"-B",repo/"scripts/zk60_resource_guard.py","run","--class","build",
                "--label",label,"--need-gib","12","--cap-gib","32","--wait-secs","2700","--max-secs","3600",
                "--result-json",result,"--log",dest/"build.log","--",sys.executable,"-B",root/"build.py",
                arm,mode,"leaf"],env=dict(env,ZK60_GUARD_HISTORY=str(dest/"history.jsonl")),check=True)
        guard=json.loads(result.read_bytes())
        assert guard["exit"]==0 and not any(guard.get(k) for k in ("refused","guard_killed","guard_error","stragglers_killed"))
        if mode=="tests":
            binary=Path((root/"instrumented-test-bin").read_text().strip()).resolve(strict=True)
            with binary.open("rb") as f:
                digest=hashlib.file_digest(f,"sha256").hexdigest()
            (profile/"binary.sha256").write_text(digest+"\n")
        print(label,guard["run_id"],flush=True)


if __name__=="__main__":
    main()
