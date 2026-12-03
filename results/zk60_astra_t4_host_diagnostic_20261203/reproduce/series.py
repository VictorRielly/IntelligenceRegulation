"""Run and verify the preregistered trained-J host diagnosis, one guarded process per arm."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from read_probe import read_arm

REPO = Path.cwd()
QUIET = REPO / "results/zk60_astra_d101_target2_20261203/reproduce/quiet_command.py"
sys.path.insert(0, str(REPO/"results/zk60_astra_20261026/app_small_receipt_20261129"))
import boundary_run

def run(series, drivers, out):
    if series == "cache":
        order = [("candidate", setting) for setting in ("off","on","on","off")]
    else:
        order = [(arm,"off") for arm in ("parent","candidate","candidate","parent")]
    env = dict(os.environ, D100_REPO=str(REPO))
    for role in ("prove","verify"):
        key = f"D100_{role.upper()}_EXPORT"
        if key not in env:env[key] = str(boundary_run.local_export(role))
    out.mkdir(exist_ok=True, parents=True, mode=0o700)
    # The coordinator disclosed two temporary unittest runs in this reservation.
    # Match only the external suites, and let completion precede quiet admission.
    while True:
        commands = subprocess.check_output(["ps","-axo","args="],text=True).splitlines()
        if not any(" -m unittest " in v and "tests.test_zk60_guard_" in v for v in commands):
            break
        time.sleep(3)
    records = []
    for index,(arm,mode) in enumerate(order,1):
        env["ASTRA_T4_CACHE"] = mode
        name = f"t4-host-{series}-{index}-{arm}-{mode}"
        excluded = []
        for attempt in range(1,4):
            target = out / f"{name}-{attempt}"
            if not target.exists():
                cmd = [sys.executable,"-B",str(drivers/arm/"threeb.py"),"J",str(target)]
                result = subprocess.run([sys.executable,"-B",str(QUIET),"--label",name,
                                         "--out",str(target),"--",*cmd],env=env)
            guard = json.loads((target/"guard.json").read_bytes())
            if guard["exit"] == 0:
                record = read_arm(target,mode,arm)
                record.update(arm=arm,mode=mode,order=index,excluded=excluded,
                              driver=json.loads((drivers/arm/"driver.json").read_bytes()))
                records.append(record)
                print(name,guard["run_id"],record["verified"],"verified",flush=True)
                (out/(name+".json")).write_text(json.dumps(record,indent=2)+"\n")
                break
            if "outside contention" not in (target/"run.log").read_text(errors="replace").lower():
                raise RuntimeError(f"{name} failed in guard {guard['run_id']}")
            excluded.append(guard["run_id"])
        else:
            raise RuntimeError(f"{name} exhausted its three contention attempts")
    assert len({r["guard"] for r in records}) == 4
    (out/(series+".json")).write_text(json.dumps(records,indent=2)+"\n")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("series",choices=("cache","build"))
    p.add_argument("drivers",type=Path)
    p.add_argument("out",type=Path)
    a=p.parse_args()
    run(a.series,a.drivers.resolve(),a.out.resolve())
