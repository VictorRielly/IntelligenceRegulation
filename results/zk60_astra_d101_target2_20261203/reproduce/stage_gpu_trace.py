"""Add D100's four GPU command-buffer observers to an exact Target 2 native pin."""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("out",type=Path)
    parser.add_argument("--git-repo",type=Path,default=Path.cwd())
    args=parser.parse_args()
    repo=Path.cwd()
    package=repo/"results/zk60_astra_d100_20261202/reproduce"
    spec=importlib.util.spec_from_file_location("stage",package/"stage.py")
    stage=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stage)
    git=["git","-C",str(args.git_repo)]
    pin=subprocess.check_output([*git,"rev-parse","--verify",args.revision+"^{commit}"],text=True).strip()
    work=args.out.resolve()
    work.mkdir(parents=True,mode=0o700,exist_ok=False)
    tar=work/"native.tar"
    subprocess.run([*git,"archive","-o",str(tar),pin,"--",*(stage.NATIVE+c for c in stage.CRATES)],check=True)
    stage.PIN=pin
    native=stage.archive(tar)
    original=(package/"patches/instrumented.patch").read_bytes()
    manifest=json.loads((package/"patches/manifest.json").read_bytes())
    assert stage.sha(original)==manifest["arms"]["instrumented"]["patch_sha256"]
    chunks=re.split(rb"(?m)(?=^--- a/)",original)
    gpu_prefix=b"--- a/ops/zkp-mvp/gpu-metal/hashline/src/gpu/"
    patch=b"".join(c for c in chunks if c.startswith(gpu_prefix))
    observed=stage.overlay(native,patch)
    changed={k:v for k,v in observed.items() if native.get(k)!=v}
    assert sorted(Path(k).name for k in changed)==["metal.rs","metal_first_fold.rs","metal_wide.rs","metal_wide_commit.rs"]
    fixture=stage.NATIVE+"hashline/src/private_block/d101_j31_stream.rs"
    assert b"fn d101_j31_stream_study()" in native[fixture]
    arm=work/"instrumented"
    for name,data in observed.items():
        dest=arm/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(data)
    assert stage.inventory(stage.snapshot(arm))==stage.inventory(observed)
    shutil.copyfile(package/"runners/build.py",work/"build.py")
    (work/"gpu-observers.patch").write_bytes(patch)
    tree=subprocess.check_output([*git,"rev-parse",pin+":"+stage.NATIVE.rstrip("/")],text=True).strip()
    evidence=dict(revision=pin,native_git_tree=tree,native_source_sha256=stage.inventory(native),
                  measured_source_sha256=stage.inventory(observed),fixture_sha256=stage.sha(native[fixture]),
                  historical_observer_patch_sha256=stage.sha(original),applied_gpu_patch_sha256=stage.sha(patch),
                  changed_files={k:stage.sha(v) for k,v in changed.items()})
    (work/"source-manifest.json").write_text(json.dumps(evidence,indent=2)+"\n")
    print(json.dumps(evidence))


if __name__=="__main__":
    main()
