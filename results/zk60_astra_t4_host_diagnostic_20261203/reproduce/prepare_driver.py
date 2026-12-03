"""Adapt the pinned trained driver to use the observed classifier and original independent checker."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

def sha(path):
    with path.open("rb") as src:return hashlib.file_digest(src,"sha256").hexdigest()

def prepare(source,build,dest,checker=None):
    dest.mkdir(mode=0o700,parents=True,exist_ok=False)
    old=source/"threeb.py"
    code=old.read_text()
    def amend(anchor,new):
        nonlocal code
        assert code.count(anchor)==1,anchor
        code=code.replace(anchor,new)
    amend("    # Native driver clocks", """    if build=='instrumented' and prove:
        env['ASTRA_COMMIT_TRACE']=str(path/'commit.host.tsv')
    else:
        env.pop('ASTRA_COMMIT_TRACE',None)
    # Native driver clocks""")
    amend("            records.append(dict(index=i", """            assert st['verdict']=='not-flagged' and st['verdict_bit']==0
            assert st['policy']==d.POLICY and st['whole_run_floor_bits']>=97
            records.append(dict(index=i""")
    for name in ("inputs.py",):
        shutil.copyfile(source/name,dest/name)
    (dest/"threeb.py").write_text(code)
    original=json.loads((source/"study/example-binaries.json").read_bytes())
    observed=json.loads((build/"build.json").read_bytes())
    indexed={}
    for label in ("reference-metal","reference-cpu","instrumented-metal","instrumented-cpu"):
        binary=(build/"target" if label=="instrumented-metal" else source/("target-"+label))/"release/examples/zk60_classify"
        expected=observed["binary_sha256"] if label=="instrumented-metal" else original[label]["sha256"]
        if label=="instrumented-cpu" and checker is not None:
            binary=checker/("target-"+label)/"release/examples/zk60_classify"
            expected=json.loads((checker/"study/example-binaries.json").read_bytes())[label]["sha256"]
        assert sha(binary)==expected
        where=dest/("target-"+label)/"release/examples/zk60_classify"
        where.parent.mkdir(parents=True)
        where.symlink_to(binary.resolve())
        indexed[label]=expected
    record=dict(original_driver=sha(old),driver=sha(dest/"threeb.py"),binaries=indexed,arm=observed["arm"])
    (dest/"driver.json").write_text(json.dumps(record,indent=2)+"\n")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("original","build","out"):ap.add_argument(arg,type=Path)
    ap.add_argument("--checker",type=Path,help="Retained source arm supplying the common independent diagnostic checker")
    opts=ap.parse_args()
    prepare(*(p.resolve() for p in (opts.original,opts.build,opts.out)),checker=opts.checker.resolve() if opts.checker else None)
