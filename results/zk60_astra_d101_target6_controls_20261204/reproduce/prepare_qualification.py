"""Recreate the six native crates, both fixed control suites, and the separate fresh observer."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
P='562f38edf5feae435aee15444c4d8f5e2327e394'
C='740bca7b50afe58554934ba5e15d376c2fa7befe'
MERGED_T5='562f38edf'
NATIVE='ops/zkp-mvp/gpu-metal/'
CRATES=('hashline','zkp-core','wide','multiproof','private-block-kernel','private-block-kernel-shaped')


def dump(path, data):path.write_text(json.dumps(data,indent=2)+'\n')


def main(repo, objects, work, sol, existing):
    env=dict(os.environ)
    if objects:
        env['GIT_ALTERNATE_OBJECT_DIRECTORIES']=str(objects.resolve(strict=True))
    def git(*args):return subprocess.check_output(['git','-C',repo,*args],env=env,text=True).strip()
    def run(script,*args):subprocess.run([sys.executable,'-B',script,*args],cwd=repo,env=env,check=True)
    assert git('rev-parse',C+'^')==P and git('rev-parse',C+'^{tree}')=='97837e709a9c91dc39bc242049d796cb5d417153'
    merged=git('rev-parse',MERGED_T5+'^{commit}')
    native_trees={rev:{crate:git('rev-parse',rev+':'+NATIVE+crate) for crate in CRATES} for rev in (P,C,merged)}
    assert native_trees[P]==native_trees[merged]
    assert {crate for crate in CRATES if native_trees[P][crate]!=native_trees[C][crate]}=={'zkp-core','wide'}
    assert hashlib.sha256(sol.read_bytes()).hexdigest()=='a45d73e07e27082fc4d97b9baed80024866ccd53f68569f3f1e52b27661d55f3'
    recipes=repo/'results/zk60_astra_d101_target3b_20261203/reproduce'
    work.mkdir(parents=True,exist_ok=existing)
    for name,rev in [('parent',P),('candidate',C)]:
        if not existing:
            run(recipes/'stage_native.py',rev,work/name)
            run(recipes/'stage_fixed.py',work/name,work/('ordinary-'+name))
            run(HERE/'stage_roots.py',work/('ordinary-'+name),repo)
        assert json.loads((work/name/'source-manifest.json').read_bytes())['revision']==rev
        assert json.loads((work/('ordinary-'+name)/'source-manifest.json').read_bytes())['revision']==rev
    if not existing:
        run(HERE/'stage_observed.py',work/'candidate',work/'observed',sol,repo)
    dump(work/'PINS.json',dict(first_parent=P,candidate=C,merged_target5=merged,trees=native_trees,
         native_files_changed=git('diff','--name-only',P,C).splitlines(),
         other_gpu_metal_differences_between_accepted_parents=git('diff','--name-only',P,merged,'--',NATIVE).splitlines()))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path);p.add_argument('sol_observer',type=Path)
    p.add_argument('--alternate-objects',type=Path);p.add_argument('--repo',type=Path,default=Path.cwd())
    p.add_argument('--audit-existing',action='store_true')
    a=p.parse_args();main(a.repo.resolve(),a.alternate_objects,a.work.resolve(),a.sol_observer.resolve(),a.audit_existing)
