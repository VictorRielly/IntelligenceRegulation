"""Reuse the registered four-window stream and attach exact T6 source identities."""
from pathlib import Path
import argparse
import difflib
import hashlib
import json
import shutil


def one(src, a, b):
    assert src.count(a)==1,a
    return src.replace(a,b)


def main(work,repo):
    tools=repo/'results/zk60_astra_d101_target5_timing_20261203/reproduce'
    folder=work/'timing-run'
    for name in ('ordinary_stream.py','build_stream.py'):
        shutil.copyfile(tools/name,folder/name)
    sources={
        'stream_series.py':('name=f"t5-ordinary-stream-','name=f"t6-ordinary-stream-'),
        'audit_windows.py':('timing.glob(f"t5-ordinary-stream-','timing.glob(f"t6-ordinary-stream-'),
        'stream_inventory.py':('glob(f\'t5-ordinary-stream-','glob(f\'t6-ordinary-stream-'),
    }
    for name,(a,b) in sources.items():
        loc=tools/name if name!='stream_inventory.py' else repo/'results/zk60_astra_d101_target5_stream_20261204/reproduce'/name
        (folder/name).write_text(one(loc.read_text(),a,b))
    baseline=(tools/'source.py').read_text()
    baseline=one(baseline,'ZK60_D101_TARGET5_PLAN.md','ZK60_D101_TARGET6_PLAN.md')
    old='["ops/zkp-mvp/gpu-metal/wide/row_fold/native/bat.rs","ops/zkp-mvp/gpu-metal/wide/row_fold/native/bat_kernel.rs"]'
    prefix='ops/zkp-mvp/gpu-metal/'
    files=sorted(prefix+f for f in ('wide/row_fold/native.rs','wide/row_fold/native/tests.rs','zkp-core/src/rng.rs','zkp-core/src/rng_t6_oracle_test.rs'))
    baseline=one(baseline,old,repr(files))
    baseline=one(baseline,'    result=dict(registered_plan_sha256=', '    assert (P,C)==("562f38edf5feae435aee15444c4d8f5e2327e394","740bca7b50afe58554934ba5e15d376c2fa7befe")\n    result=dict(matched_source_edits=read(w/"stage/matched-delta.json"),registered_plan_sha256=')
    (folder/'source.py').write_text(baseline)
    stage=work/'timing-stages';rows={}
    for kind in ('reference','instrumented'):
        p,c=[stage/side/kind for side in ('parent','candidate')]
        paths={f.relative_to(base) for base in (p,c) for f in base.rglob('*') if f.is_file()}
        changes={}
        for k in sorted(paths):
            a=(p/k).read_bytes() if (p/k).is_file() else b''
            b=(c/k).read_bytes() if (c/k).is_file() else b''
            if a==b:continue
            lines=[l for l in difflib.diff_bytes(difflib.unified_diff,a.splitlines(True),b.splitlines(True),n=0) if l[:1] in (b'+',b'-')][2:]
            changes[str(k)]=hashlib.sha256(b''.join(lines)).hexdigest()
        rows[kind]=changes
    assert rows['reference']==rows['instrumented'] and sorted(rows['reference'])==files
    (stage/'matched-delta.json').write_text(json.dumps(rows,indent=2)+'\n')
    print(len(files),'matched treatment edit lists across ordinary and diagnostic sources')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('--repo',type=Path,default=Path.cwd());a=p.parse_args();main(a.work.resolve(),a.repo.resolve())
