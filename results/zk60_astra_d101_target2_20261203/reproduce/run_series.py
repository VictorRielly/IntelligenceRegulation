"""Run gate-cleared two-lane J31 settings inside one announced quiet reservation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from stream_result import stream_result
from schedule_trace import schedule_trace
from compare_streams import compare

SETTINGS = {"off": (0,0), "a": (1,0), "ab": (1,8)}


def save(path,value):
    path.write_text(json.dumps(value,indent=2)+"\n")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--order",nargs="+",choices=SETTINGS,required=True)
    args=p.parse_args()
    driver=args.driver.resolve()
    out=args.out.resolve()
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    here=Path(__file__).resolve().parent
    repo=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    metadata=json.loads((driver/"driver.json").read_bytes())
    exe=Path((driver/"instrumented-test-bin").read_text().strip()).resolve(strict=True)
    with exe.open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==metadata["binary_sha256"]
    assert hashlib.sha256((driver/"j31.py").read_bytes()).hexdigest()==metadata["adapted_driver_sha256"]
    rows=[]
    for i,setting in enumerate(args.order,1):
        release,slots=SETTINGS[setting]
        tag=f"d101-t2-{i}-{setting}"
        run=out/tag
        env=dict(os.environ,ASTRA_RELEASE_BEFORE_JOIN=str(release),ASTRA_FORK_SLOTS=str(slots),D100_REPO=str(repo))
        subprocess.run([sys.executable,"-B",here/"quiet_command.py","--out",run,"--label",tag,
                        "--",sys.executable,"-B",driver/"j31.py","stream",run],env=env,check=True)
        row=stream_result(run,repo)
        events=json.loads((run/"stream.events.json").read_bytes())
        row["schedule"]=schedule_trace(events,release,slots)
        row.update(setting=setting,order=i,binary_sha256=metadata["binary_sha256"])
        save(out/(tag+".json"),row)
        rows.append(row)
        primary=row["windows"]["queue_to_last_proof"]
        print(tag,primary["positions_per_second"],"pos/s,",row["verified"],"verified,",
              primary["missing_device_times"],"missing device times",flush=True)
    ids=[i for r in rows for i in r["receipt_ids"]]
    assert len(ids)==len(set(ids))
    summary={}
    for base,candidate in (("off","a"),("off","ab"),("a","ab")):
        group=[r for r in rows if r["setting"] in (base,candidate)]
        if [r["setting"] for r in group]==[base,candidate,candidate,base]:
            result=compare(group)
            result["order"]=[r["setting"] for r in group]
            summary[f"{base}_vs_{candidate}"]=result
    save(out/"comparison.json",summary)

if __name__=="__main__":
    main()
