"""Prepare a pinned D101 benchmark revision with the frozen D100 observation patches."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile


def locate_observer_in_new_body(files, patch):
    """Move one context signature so the identical clock still starts inside the real fork implementation."""
    path='ops/zkp-mvp/gpu-metal/hashline/src/private_block/run_fork.rs'
    lines=files[path].splitlines(keepends=True)
    old,=[v for v in lines if v.startswith(b'fn prove_forks_inner(')]
    new,=[v for v in lines if v.startswith(b'fn prove_forks_inner_with_hooks(')]
    assert lines[lines.index(new)+1].strip()==b'let t_all = Instant::now();'
    assert patch.count(b' '+old)==1
    return patch.replace(b' '+old,b' '+new)

def prepare(repo, revision, out):
    package = repo / 'results/zk60_astra_d100_20261202/reproduce'
    spec = importlib.util.spec_from_file_location('d100_stage', package / 'stage.py')
    stage = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stage)
    pin = subprocess.check_output(['git','-C',repo,'rev-parse','--verify',revision+'^{commit}'],text=True).strip()
    out.mkdir(parents=True, mode=0o700)
    tar = out / 'native.tar'
    subprocess.run(['git','-C',repo,'archive','-o',tar,pin,'--',
                    *(stage.NATIVE + c for c in stage.CRATES)], check=True)
    with tarfile.open(tar) as archive:
        stage.need(archive.pax_headers.get('comment') == pin, 'unexpected archive revision')
        files = {}
        for entry in archive:
            if entry.isdir():
                continue
            p = Path(entry.name)
            stage.need(entry.isfile() and p.is_relative_to(stage.NATIVE) and '..' not in p.parts and
                       p.relative_to(stage.NATIVE).parts[0] in stage.CRATES and entry.name not in files, entry.name)
            files[entry.name] = archive.extractfile(entry).read()
    record = dict(revision=pin, native_sha256=stage.inventory(files), native_file_count=len(files))
    files = stage.resident(repo, files)
    record['resident_sha256'] = stage.inventory(files)
    record['resident_patch_sha256'] = stage.RESIDENT_SHA
    manifest = json.loads((package/'patches/manifest.json').read_bytes())
    for arm in ('reference','instrumented'):
        patch = (package/'patches'/(arm+'.patch')).read_bytes()
        expected = manifest['arms'][arm]['patch_sha256']
        stage.need(stage.sha(patch)==expected, 'D100 observation patch hash '+arm)
        if arm=='instrumented':
            patch=locate_observer_in_new_body(files,patch)
            record['adapted_instrumented_patch_sha256']=stage.sha(patch)
        files = stage.overlay(files,patch)
        record[arm] = dict(files=len(files), source_sha256=stage.inventory(files), patch_sha256=expected)
        for name,data in files.items():
            path = out/arm/name
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(data)
        stage.need(stage.inventory(stage.snapshot(out/arm))==record[arm]['source_sha256'], arm)
    for runner in (package/'runners').glob('*.py'):
        shutil.copyfile(runner, out/runner.name)
    (out/'study').mkdir()
    (out/'source-manifest.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record,indent=2))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('revision')
    parser.add_argument('out',type=Path)
    parser.add_argument('--repo',type=Path,default=Path.cwd())
    args=parser.parse_args()
    os.umask(0o077)
    prepare(args.repo.resolve(),args.revision,args.out.resolve())
