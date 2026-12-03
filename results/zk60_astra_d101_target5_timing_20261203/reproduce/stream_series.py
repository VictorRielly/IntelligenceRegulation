"""Run the ordinary two-lane candidate and parent crossovers within a coordinated quiet window."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import ordinary_stream as stream
def read(p):return json.loads(p.read_bytes())
def save(p,x):p.write_text(json.dumps(x,indent=2)+"\n")
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("stream_parent",type=Path);ap.add_argument("stream_candidate",type=Path);ap.add_argument("out",type=Path)
    a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    rows=[]
    for order,label in enumerate(("parent","candidate","candidate","parent"),1):
        root=(a.stream_parent if label=="parent" else a.stream_candidate).resolve()
        name=f"t5-ordinary-stream-{order}-{label}";excluded=[]
        for i in range(1,4):
            trial=a.out/(name+f"-{i}")
            if not trial.exists():
                subprocess.run([sys.executable,"-B",stream.T2/"quiet_command.py","--label",name,"--out",trial,
                    "--",sys.executable,"-B",Path(stream.__file__).resolve(),"leaf",root,trial.resolve()])
            g=read(trial/"guard.json")
            if g["exit"]:
                if i==3 or "outside contention" not in (trial/"run.log").read_text(errors="replace").lower():
                    raise RuntimeError((name,g["run_id"],g["exit"]))
                excluded.append(dict(run_id=g["run_id"],reason="outside contention"));continue
            row=stream.summarize(trial)
            row.update(order=order,setting=label,excluded=excluded,revision=read(root/"adapter.json")["revision"])
            rows.append(row)
            save(a.out/(name+".json"),row)
            print(name,g["run_id"],row["windows"]["queue_to_last_proof"]["seconds"],flush=True)
            break
    assert len(rows)==len({row["admission"]["guard"]["run_id"] for row in rows})==4
    assert len(set(x for row in rows for x in row["receipt_ids"]))==32
    save(a.out/"STREAM-results.json",rows)
if __name__=="__main__":main()
