"""Check the exact three-change D84-2 commit against the tagged /2 release."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from candidate_spec import read_candidate, REVISION2_WORDS
from check_integration import NATIVE, SOL, TESTS, extract_sources, git
from check_revision2_integration import BUILD, PARAMETER_TEST, PERMISSION_TEST, native_suites, read
from check_speed_integration import stage_suite_fixtures
from profile_revision2 import COMMIT as TAGGED, qualified_fixture
from qualify_trained import run_guard
from replay_revision2 import SPEC
from run_trained import full_source_hash
from trained_receipt import inspect_receipt

PACKAGE = REPO / SOL / "classifier/d84/speed_batch2_release"
MANIFEST = "SPEED_D84_2_MANIFEST.json"
MANIFEST_SHA = "80cae22b52d76812dfdd7f31bc19bf25d1df817ed2ccdce5427b5b38f6cbe7e0"
TAG_RECORD = HERE / "REVISION2_TRAINED_RESULT.json"


def write(path, value):
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as f:
        json.dump(value, f, indent=2)
        f.write("\n")
    os.replace(f.name, path)


def prepare(root, commit):
    require(git("rev-parse", "--verify", commit+"^{commit}").decode().strip()==commit, "exact Git commit")
    manifest = read(PACKAGE/MANIFEST)
    base = manifest["base_commit"]
    require(sha(PACKAGE/MANIFEST)==MANIFEST_SHA and sha(PACKAGE/"SPEED_D84_2_NATIVE.patch")==manifest["patch_sha256"]
            and manifest["batch_components"]==["oracle","w3","a12"], "agreed package and scope")
    for name in (MANIFEST,"SPEED_D84_2_NATIVE.patch"):
        require(git("show",f"{commit}:{PACKAGE.relative_to(REPO)/name}")==(PACKAGE/name).read_bytes(),
                "both package artifacts pinned in the candidate commit")
    git("merge-base", "--is-ancestor", base, commit)
    require(git("rev-parse",f"{base}:{NATIVE}")==git("rev-parse",f"{TAGGED}:{NATIVE}"), "unchanged tagged native base")
    paths = git("diff","--no-renames","--name-only",base,commit,"--",NATIVE).decode().splitlines()
    actual = {p:hashlib.sha256(git("show",f"{commit}:{p}")).hexdigest() for p in paths}
    require(len(paths)==7 and actual==manifest["changed_sources"], "seven exact reviewed sources")
    tests = git("ls-tree","-r","--name-only",commit,"--",NATIVE/"hashline/tests").decode().splitlines()
    require(len(tests)==manifest["original_integration_tests_retained"]==27 and
            git("rev-parse",f"{commit}:{NATIVE}/hashline/tests")==git("rev-parse",f"{TAGGED}:{NATIVE}/hashline/tests"),
            "original integration suite unchanged")
    metal,cpu = extract_sources(commit,root)
    pin = manifest["post_patch_native_sha256"]
    require(full_source_hash(metal.parent,True)==full_source_hash(cpu.parent,False)==pin,
            "independently extracted inventories and correct six Cargo inputs")
    native=metal.parent.parent
    stage_suite_fixtures(native,root)
    (root/"suite-tmp").mkdir(mode=0o700)
    write(root/"source.json",dict(commit=commit,base=base,native_sha256=pin,
          manifest_sha256=MANIFEST_SHA,changes=actual,original_tests=tests))


def run(root,name,args,kind="cpu",need=12,cap=22,timeout=1200):
    # Successful expensive phases are reusable in this commit-specific directory.
    stamp=root/(name+".completed.json")
    argv=[str(arg) for arg in args]
    log=root/(name+".log")
    source=sha(root/"source.json")
    if stamp.exists():
        prior=read(stamp)
        require(prior["args"]==argv and prior["source"]==source and prior["log_sha256"]==sha(log)
                and prior["guard_sha256"]==sha(root/(name+".guard.json")), "same completed phase and evidence")
    else:
        run_guard(root,name,argv,kind=kind,need=need,cap=cap,timeout=timeout)
        write(stamp,dict(source=source,args=argv,log_sha256=sha(log),guard_sha256=sha(root/(name+".guard.json"))))
    return log.read_bytes()


def manifests(root):
    return {role:root/(side+"-source")/NATIVE/"hashline/Cargo.toml"
            for role,side in (("metal","prover"),("cpu","guest"))}


def suites(root,source):
    native=manifests(root)["metal"].parent.parent
    env=["env","-u","HL_GPU","-u","HL_GPU_REQUIRED","-u","HL_PB_ORACLE","-u","HL_FOLD","-u","HL_NO_FOLD",
         "HL_R13_LOADER_FIXTURES="+str(root/"loader-fixtures"),"TMPDIR="+str(root/"suite-tmp"),"RAYON_NUM_THREADS=8"]
    normal=[*env,"/bin/sh","-c",'umask 022 && exec "$@"',"suite"]
    def invoke(*args):
        return run(root,*args)
    counts,cargo=native_suites(invoke,native,source["original_tests"],normal)
    selected=(*TESTS,PARAMETER_TEST)
    logs=run(root,"registry-layout-golden-words",[*cargo,"--lib","--","--exact","--test-threads=1",
             "--show-output",*selected],"build").decode().splitlines()
    tag=read(HERE/"REVISION2_INTEGRATION_GATE.json")
    require(all(f"test {name} ... ok" in logs for name in selected) and
            "W16B6B_V2_WHOLE_RUN="+REVISION2_WORDS in logs and
            any(s.startswith("W16R2-GOLDEN W16R2_RUNG_H24 cpu ") and s.endswith(tag["legacy_seeded_digest"]) for s in logs),
            "layout, registry, legacy golden digest and approved /2 words")
    perm=json.loads(run(root,"file-permissions",[*env,sys.executable,"-IB",HERE/"check_revision2_integration.py",
         "--permission-probe","cargo","test",*BUILD,"--target-dir",native/"hashline/target","--manifest-path",
         native/"hashline/Cargo.toml","--features","gpu-metal","--lib",PERMISSION_TEST,"--","--exact","--test-threads=1"],"build"))
    require(all(perm[k]["cargo_exit"]==v["cargo_exit"] for k,v in tag["permission_control"].items()),"same permission controls")
    write(root/"suites.json",dict(counts=counts,named=selected,permissions=perm))


def builds(root,source):
    result={}
    for role,manifest in manifests(root).items():
        metal=role=="metal"
        require(full_source_hash(manifest.parent,metal)==source["native_sha256"],"clean source before classifier build")
        target=manifest.parent/"target"
        run(root,"build-"+role,["cargo","build",*BUILD,"--target-dir",target,"--manifest-path",manifest,
            "--example","zk60_classify",*(["--features","gpu-metal"] if metal else [])],"build")
        exe=target/"release/examples/zk60_classify"
        require(("Metal.framework" in subprocess.check_output(["otool","-L",exe],text=True))==metal,"expected linked frameworks")
        result[role]=sha(exe)
    require(result["metal"]!=result["cpu"],"independent release executables")
    write(root/"builds.json",result)


def samples(root,mode,fixture):
    bins={role:manifest.parent/"target/release/examples/zk60_classify" for role,manifest in manifests(root).items()}
    require({role:sha(path) for role,path in bins.items()}==read(root/"builds.json"),"measured release executables")
    py=[sys.executable,"-IB"]
    if mode=="archives":
        rows={}
        for role,exe in bins.items():
            v2=json.loads(run(root,"frozen-v2-"+role,[*py,HERE/"replay_revision2.py",exe,root,"--record",TAG_RECORD]))
            v1=json.loads(run(root,"frozen-v1-"+role,[*py,HERE/"replay_frozen.py",exe,root]))
            old=json.loads(run(root,"frozen-legacy-"+role,[*py,REPO/SOL/"classifier/verify_legacy.py",root/("legacy-"+role),exe]))
            require(v2["accepted"] and v1["accepted"] and old["verified"] and v2["frames"]==v1["frames"]==old["legacy_frames_rehashed"]==28
                    and v2["guest_binary_sha256"]==v1["guest_binary_sha256"]==old["verifier_sha256"]==sha(exe)
                    and old["proof_bytes"]==669561472 and v2["archive_sha256"]==read(TAG_RECORD)["archive_sha256"]
                    and v1["archive_sha256"]==read(HERE/"TRAINED_RESULT.json")["archive_sha256"],"three archived receipts on "+role)
            rows[role]={"v2":v2,"v1":v1,"W16R2":old}
        write(root/"archive-replays.json",rows)
    else:
        pins=qualified_fixture(fixture)
        request=root/"trained"
        request.mkdir(mode=0o700,exist_ok=True)
        result={}
        for phase,role,kind,need,cap in (("prove","metal","gpu",64,100),("verify","cpu","cpu",12,22)):
            result[phase]=json.loads(run(root,"trained-"+phase,[*py,HERE/"phase_benchmark.py",phase,"b6b-v2",
                    request,bins[role],fixture],kind,need,cap,900))
            g=read(root/("trained-"+phase+".guard.json"))
            result[phase]["guard"]={k:g[k] for k in ("run_id","child_wall_seconds","peak_rss_gib","peak_vram_mib","ts_end")}
        census,_=inspect_receipt(request/"public/receipt",read_candidate(SPEC))
        require(census["proof_bytes"]==result["prove"]["receipt_bytes"] and len(census["segment_bytes"])==28 and
                result["verify"]["trained_statement_identity"]==census["trained_identity"]==read(TAG_RECORD)["trained_identity"],
                "actual trained proof and imported CPU guest identity")
        write(root/"trained-result.json",dict(fixture=pins,receipt=census,**result))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("prepare","build","suites","trained","archives"))
    p.add_argument("work",type=Path)
    p.add_argument("--commit")
    p.add_argument("--fixture",type=Path)
    args=p.parse_args()
    os.umask(0o077)
    root=args.work.resolve(strict=True)
    require(not root.stat().st_mode & 0o077,"owner-only workspace")
    if args.mode=="prepare":
        prepare(root,args.commit)
    elif args.mode=="suites":
        suites(root,read(root/"source.json"))
    elif args.mode=="build":
        builds(root,read(root/"source.json"))
    else:
        samples(root,args.mode,args.fixture)
