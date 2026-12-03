"""Build fixed-coin control executables and the fresh-coin timing executable from one integration pin."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("trace","controls","driver"):
        parser.add_argument(name,type=Path)
    opts=parser.parse_args()
    trace=opts.trace.resolve()
    controls=opts.controls.resolve()
    driver=opts.driver.resolve()
    repo=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    controls_out=controls/"positive-controls"
    controls_out.mkdir(mode=0o700,exist_ok=True)
    jobs=[
        ("astra-t2-control-build",controls_out/"build.guard.json",controls_out/"build.log","32","64",
         [controls/"positive_controls.py","build",controls,"--guarded-leaf"]),
        ("astra-t2-stream-build",trace/"build-guard.json",trace/"build.log","12","32",
         [trace/"build.py","instrumented","tests","leaf"])]
    for label,result,log,need,cap,leaf in jobs:
        if result.exists() and json.loads(result.read_bytes())["exit"]==0:
            continue
        env=dict(os.environ,D100_REPO=str(repo),ZK60_GUARD_HISTORY=str(result.with_suffix(".history.jsonl")))
        subprocess.run([sys.executable,"-B",repo/"scripts/zk60_resource_guard.py","run","--class","build",
            "--label",label,"--need-gib",need,"--cap-gib",cap,"--wait-secs","2700","--max-secs","3600",
            "--result-json",result,"--log",log,"--",sys.executable,"-B",*leaf],env=env,check=True)
        assert json.loads(result.read_bytes())["exit"]==0
    binary=Path((trace/"instrumented-test-bin").read_text().strip()).resolve(strict=True)
    if not driver.exists():
        subprocess.run([sys.executable,"-B",Path(__file__).resolve().parent/"stage_stream_driver.py",binary,driver],check=True)
    with binary.open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==json.loads((driver/"driver.json").read_bytes())["binary_sha256"]
    print("All paired control/stream executables ready",flush=True)


if __name__=="__main__":
    main()
