"""Stage the original W16R2 diagnostic request harness for one warmup and nine measured requests."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

def read(p):
    return json.loads(p.read_bytes())
def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("variant",choices=("P","C","L"))
    for key in ("original_stage","out","metal","cpu"):
        p.add_argument(key,type=Path)
    p.add_argument("--source-pin",required=True)
    a=p.parse_args()
    src=a.original_stage.resolve();out=a.out.resolve()
    source=src/"threeb.py"
    old=source.read_text(); needle="for build,n in [('reference',2),('instrumented',4)]:"
    assert old.count(needle)==1
    new=old.replace(needle,"for build,n in [('instrumented',10)]:")
    if out.exists():raise FileExistsError(out)
    out.mkdir(mode=0o700,parents=True)
    (out/"threeb.py").write_text(new)
    shutil.copy2(src/"inputs.py",out/"inputs.py")
    expected=read(src/"validated-binaries.json")["binaries"]
    programs={}
    for dev in ("metal","cpu"):
        exe=getattr(a,dev).resolve(strict=True)
        ident=digest(exe)
        if a.variant in ("P","C"):
            assert a.source_pin==read(src/"source-manifest.json")["revision"]
            assert ident==expected["instrumented-"+dev]["sha256"]
        dest=out/f"target-instrumented-{dev}/release/examples/zk60_classify"
        dest.parent.mkdir(parents=True);dest.symlink_to(exe)
        programs[dev]=dict(sha256=ident,bytes=exe.stat().st_size)
    record=dict(variant=a.variant,pin=a.source_pin,programs=programs,original_driver_sha256=digest(source),
                driver_sha256=digest(out/"threeb.py"),inputs_sha256=digest(out/"inputs.py"),fixture=read(src/"fixture-pin.json"),
                warm=1,measured=9,threads={"prove":8,"check":4},profile="W16R2")
    (out/"driver.json").write_text(json.dumps(record,indent=2)+"\n")
    print(a.variant,programs,flush=True)
if __name__=="__main__":
    main()
