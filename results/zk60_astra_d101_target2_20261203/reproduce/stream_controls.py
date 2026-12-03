"""Compare each Target 2 setting with the accepted parent fixed-frame inventory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

SETTINGS={"off":(0,0),"a":(1,0),"ab":(1,8)}


def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("root",type=Path)
    arg.add_argument("baseline",type=Path)
    arg.add_argument("out",type=Path)
    opt=arg.parse_args()
    root=opt.root.resolve()
    out=opt.out.resolve()
    out.mkdir(mode=0o700,parents=True,exist_ok=True)
    repo=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    check=repo/"results/zk60_astra_d101_20261202/reproduce/check_controls.py"
    for setting,(release,slots) in SETTINGS.items():
        arm=out/setting
        positive=arm/"positive-controls"
        positive.mkdir(mode=0o700,parents=True,exist_ok=True)
        for name in ("source-manifest.json","fixed-coin-source-manifest.json","refusal-source-manifest.json",
                     "inputs.py","parity_reader.py"):
            if not (arm/name).exists():
                (arm/name).symlink_to(root/name)
        for name in ("bin-3.json","bin-8.json","build.guard.json"):
            dest=positive/name
            if not dest.exists():
                dest.symlink_to((root/"positive-controls"/name).resolve(strict=True))
        output=out/(setting+"-parity.json")
        env=dict(os.environ,ASTRA_RELEASE_BEFORE_JOIN=str(release),ASTRA_FORK_SLOTS=str(slots))
        if not output.is_file():
            subprocess.run([sys.executable,"-B",root/"positive_controls.py","compute",arm],env=env,check=True)
            subprocess.run([sys.executable,"-B",check,opt.baseline,arm,output],env=env,check=True)
        archive=json.loads(output.read_bytes())
        logs=[p for p in positive.glob("j31-*/native.log")
              if hashlib.sha256(p.read_bytes()).hexdigest()==archive["controls"]["J31"]["log_sha256_after"]]
        log,=logs
        required=f"D101-FIXED-SCHEDULE early={str(bool(release)).lower()} slots={slots} acquisitions={32 if slots else 0}"
        test_prefix="test private_block::run::fork::tests::d89_exact_j31_8b ... "
        matching=[line for line in log.read_text().splitlines() if line in (required,test_prefix+required)]
        assert len(matching)==1,setting
        print(setting, "verified schedule:",required,flush=True)


if __name__=="__main__":
    main()
