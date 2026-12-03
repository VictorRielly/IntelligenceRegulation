"""Bind the ordinary and diagnostic executables to the integrated source pins and fixture."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

def read(p):
    return json.loads(p.read_bytes())
def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--serial-only",action="store_true")
    a=p.parse_args();w=a.work.resolve();repo=Path.cwd()
    config=repo/"docs/zkmatrix-poc/ZK60_D101_TARGET5_PLAN.md"
    stream=[] if a.serial_only else read(w/"stream-binaries.json")
    shared={}
    for arm in ("parent","candidate"):
        root=w/"stage"/arm
        source=read(root/"source-manifest.json")
        timers=read(root/"timers.json")
        bins=read(root/"validated-binaries.json")
        assert source["revision"]==timers["revision"]
        for setting in ("reference","instrumented"):
            for kind in ("cpu","metal","J31"):
                exe=Path((root/(setting+"-test-bin")).read_text().strip()) if kind=="J31" else root/f"target-{setting}-{kind}/release/examples/zk60_classify"
                assert sha(exe)==bins["binaries"][f"{setting}-{kind}"]["sha256"]
        shared[arm]=dict(revision=source["revision"],native_sha256=source["native_sha256"],fixture=read(root/"fixture-pin.json"),
                         ordinary_source=source["reference"],resident_source_sha256=source["resident_sha256"],diagnostic=timers,
                         executables=bins["binaries"],build_guards=bins["guards"])
        if not a.serial_only:
            adapter,=[r for r in stream if r["arm"]==arm]
            assert source["revision"]==adapter["source"]["revision"]
            assert source["native_sha256"]==adapter["source"]["native_sha256"]
            assert source["reference"]["source_sha256"]==adapter["source"]["ordinary_reference_sha256"]
            assert sha(Path((w/("plain-stream-"+arm)/"reference-test-bin").read_text().strip()))==adapter["binary_sha256"]
            shared[arm]["stream"]=adapter
        if (root/"release-reuse.json").is_file():
            shared[arm]["ordinary_reuse"]=read(root/"release-reuse.json")
    assert shared["parent"]["fixture"]==shared["candidate"]["fixture"]
    P,C=[shared[k]["revision"] for k in ("parent","candidate")]
    assert subprocess.check_output(["git","rev-parse",C+"^1"],text=True).strip()==P
    paths=subprocess.check_output(["git","diff","--name-only",P,C,"--","ops/zkp-mvp/gpu-metal"],text=True).splitlines()
    assert sorted(paths)==["ops/zkp-mvp/gpu-metal/wide/row_fold/native/bat.rs","ops/zkp-mvp/gpu-metal/wide/row_fold/native/bat_kernel.rs"]
    result=dict(registered_plan_sha256=sha(config),native_changed_files=paths,arms=shared)
    a.output.write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    main()
