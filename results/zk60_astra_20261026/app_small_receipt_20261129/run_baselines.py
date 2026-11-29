"""Run the guarded, like-for-like W16R2/W16B1 proof and verification on the public fixture."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require
from phase_overlay import prepare
from phase_results import result


def guard(work, label, kind, need, cap, command):
    record = work / (label + ".guard.json")
    args = [sys.executable, str(REPO/"scripts/zk60_resource_guard.py"), "run",
            "--class",kind, "--label","astra-timing-"+label,"--need-gib",str(need),
            "--cap-gib",str(cap),"--wait-secs","2400","--max-secs","480","--log",str(work/(label+".log")),
            "--result-json",str(record),"--",*map(str,command)]
    subprocess.run(args, check=True, cwd=REPO)
    require(json.loads(record.read_bytes())["exit"]==0, "guarded benchmark " + label)


def run(args):
    os.umask(0o077)
    work=args.destination.resolve()
    verifiers={"r2":args.r2_verifier.resolve(strict=True),"b1":args.b1_verifier.resolve(strict=True)}
    if not args.await_builds:
        work.mkdir(mode=0o700)
    require(work.is_dir() and not work.stat().st_mode & 0o077, "private benchmark directory")
    for profile in ("r2","b1"):
        stage=work/profile
        if args.await_builds:
            guard_file=work/(profile+"-build.guard.json")
            deadline=time.monotonic()+2400
            while not guard_file.is_file() and time.monotonic()<deadline:
                time.sleep(3)
            require(guard_file.is_file() and json.loads(guard_file.read_bytes())["exit"]==0, profile+" build")
        else:
            prepare(stage,profile)
            guard(work, profile+"-build","build",8,16,
                  ["cargo","build","--release","--offline","--locked","-j","3","--manifest-path",
                   stage/"hashline/Cargo.toml","--features","gpu-metal","--example","zk60_classify"])
    for profile, verifier in verifiers.items():
        req=work/(profile+"-request")
        req.mkdir(mode=0o700, exist_ok=True)
        require(not any(req.iterdir()), "empty request directory")
        binary=work/profile/"hashline/target/release/examples/zk60_classify"
        for phase, executable, kind, need, cap in (
            ("prove",binary,"gpu",40,70),("verify",verifier,"cpu",12,18)):
            guard(work, profile+"-"+phase,kind,need,cap,
                  [sys.executable,"-IB",HERE/"phase_benchmark.py",phase,profile,req,executable,args.fixture.resolve()])
    data=[result(work,profile) for profile in verifiers]
    require(data[0]["settings"]==data[1]["settings"],"equal runtime settings")
    with (work/"BASELINE_PHASES.json").open("x") as out:
        json.dump(data,out,indent=2)
        out.write("\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("destination",type=Path)
    cli.add_argument("fixture",type=Path,help="original garden fixture directory with activations and content.ids")
    cli.add_argument("--r2-verifier",type=Path,default=REPO/"ops/zkp-mvp/candidate/w16b6b-20261129/zk60_classify")
    cli.add_argument("--b1-verifier",type=Path,required=True,help="separately provisioned W16B1 guest binary")
    cli.add_argument("--await-builds",action="store_true",help="use the separately queued builds and guard records in destination")
    run(cli.parse_args())
