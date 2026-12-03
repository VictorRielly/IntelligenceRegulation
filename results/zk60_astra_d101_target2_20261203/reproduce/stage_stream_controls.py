"""Stage the archived fixed-frame controls and exercise each scheduler on the full J31 fixture."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys


def save(path,record):
    path.write_text(json.dumps(record,indent=2)+"\n")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path,help="Prepared Target 2 trace stage with pinned native.tar")
    parser.add_argument("out",type=Path)
    opts=parser.parse_args()
    repo=Path.cwd()
    src=opts.source.resolve()
    out=opts.out.resolve()
    out.mkdir(parents=True,mode=0o700,exist_ok=False)
    package=repo/"results/zk60_astra_d100_20261202/reproduce"
    helpers=repo/"results/zk60_astra_d101_20261202/reproduce"
    spec=importlib.util.spec_from_file_location("stage",package/"stage.py")
    stage=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stage)
    pinned=json.loads((src/"source-manifest.json").read_bytes())
    stage.PIN=pinned["revision"]
    native=stage.archive(src/"native.tar")
    assert stage.inventory(native)==pinned["native_source_sha256"]
    resident=stage.resident(repo,native)
    reference_patch=(package/"patches/reference.patch").read_bytes()
    assert stage.sha(reference_patch)==json.loads((package/"patches/manifest.json").read_bytes())["arms"]["reference"]["patch_sha256"]
    reference=stage.overlay(resident,reference_patch)
    for n,v in reference.items():
        p=out/"reference"/n
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(v)
    save(out/"source-manifest.json",dict(revision=stage.PIN,native_sha256=stage.inventory(native),
            resident_sha256=stage.inventory(resident),reference=dict(source_sha256=stage.inventory(reference))))
    controls={}
    original_manifest=json.loads((package/"patches/manifest.json").read_bytes())
    tests=stage.NATIVE+"hashline/src/private_block/run_fork_tests.rs"
    for size in (3,8):
        label=f"parity{size}-reference"
        patch=(package/"patches"/(label+".patch")).read_bytes()
        original_sha=stage.sha(patch)
        assert original_sha==original_manifest["arms"][label]["patch_sha256"]
        if size==8:
            old=b"@@ -8361,3 +8357,123 @@\n         }\n     }\n }\n+\n+const D89_ARM"
            lines=reference[tests].splitlines()
            assert lines[-2:]==[b'#[path = "d101_j31_stream.rs"]',b"mod d101_j31_stream;"]
            assert lines[-3].startswith(b"#[cfg(")
            n=len(lines)-2
            relocate=(f"@@ -{n},3 +{n-4},123 @@\n".encode()+
                      b"".join(b" "+line+b"\n" for line in lines[-3:])+b"+\n+const D89_ARM")
            assert patch.count(old)==1
            patch=patch.replace(old,relocate)
        files=stage.overlay(reference,patch)
        for name,data in files.items():
            dest=out/label/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(data)
        controls[label]=dict(patch_sha256=stage.sha(patch),original_patch_sha256=original_sha,
                             source_sha256=stage.inventory(files),file_count=len(files))
        assert stage.inventory(stage.snapshot(out/label))==controls[label]["source_sha256"]
    save(out/"fixed-coin-source-manifest.json",dict(revision=stage.PIN,controls=controls))
    subprocess.run([sys.executable,"-B",helpers/"extend_controls.py",out],check=True)
    root=out/"parity8-reference"
    name=stage.NATIVE+"hashline/src/private_block/run_fork_tests.rs"
    path=root/name
    code=path.read_text()
    anchor="    let (rc, stats) = prove_run_with_forks(&fr, &public, &mut chain, owners, 1).unwrap();\n    parity8b::check_census();"
    new="""    let gate = ForkTurnGate::for_stream(2);
    let permit = std::cell::RefCell::new(None);
    let enter = || *permit.borrow_mut() = Some(gate.acquire());
    let release = || drop(permit.borrow_mut().take().expect("early release must own a permit"));
    let early = d101_release_before_join();
    let slots = d101_fork_slots();
    reset_d101_fork_slot_stats_for_test();
    let (rc, stats) = prove_forks_inner_with_hooks(
        &fr, &public, &mut chain, owners, 6, Cheat::default(), None, Some(&enter),
        early.then_some(&release as &dyn Fn()),
    ).unwrap();
    let held = permit.into_inner();
    assert_eq!(held.is_some(), !early);
    drop(held);
    let usage = d101_fork_slot_stats();
    assert_eq!(usage.acquisitions, if slots > 0 { 32 } else { 0 });
    assert!(usage.peak_active <= slots);
    assert_eq!(gate.width(), if slots > 0 { 2 } else { 1 });
    eprintln!("D101-FIXED-SCHEDULE early={early} slots={slots} acquisitions={}", usage.acquisitions);
    parity8b::check_census();"""
    assert code.count(anchor)==1
    path.write_text(code.replace(anchor,new))
    checks=json.loads((out/"refusal-source-manifest.json").read_bytes())
    checks["parity8-reference"].update(source_sha256=stage.inventory(stage.snapshot(root)),
        scheduled_fixed_j31_source_sha256=stage.sha(path.read_bytes()),prior_refusal_file_sha256=checks["parity8-reference"]["file_after_sha256"],
        file_after_sha256=stage.sha(path.read_bytes()))
    save(out/"refusal-source-manifest.json",checks)
    for name in ("inputs.py","parity_reader.py"):
        shutil.copyfile(package/"runners"/name,out/name)
    original=(helpers/"positive_controls.py").read_text()
    anchor="        if size==3:\n            (case/'public').mkdir()"
    assert original.count(anchor)==1
    driver=original.replace(anchor,'''        env.update(HL_D101_RELEASE_BEFORE_JOIN=os.environ["ASTRA_RELEASE_BEFORE_JOIN"],
                   HL_D101_FORK_SLOTS=os.environ["ASTRA_FORK_SLOTS"])
'''+anchor)
    (out/"positive_controls.py").write_text(driver)
    print(stage.PIN,checks["parity8-reference"]["source_sha256"])


if __name__=="__main__":
    main()
