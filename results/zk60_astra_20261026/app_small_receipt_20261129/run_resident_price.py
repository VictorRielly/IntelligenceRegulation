"""Measure the trained public revalidation cost and compare resident refusal controls."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from boundary_run import local_export, require, sha
from check_integration import extract_sources, git, NATIVE
from check_speed_batch2 import run, write
from check_speed_batch3 import COMPOSED
from measure_d65_pair import apply_resident_overlay
from profile_revision2 import qualified_fixture
from run_trained import full_source_hash

PATCH = HERE/"D65_RESIDENT_SEAL_PUBLIC_CHECK_V2.patch"
PROBE = HERE/"resident_load_probe_v2.rs"
PATCH_PIN = "1ed4db72c14ce35c139add7fb0955211339bc97d790b0aab657e7383a7b28317"
PROBE_PIN = "2805ab6dd19cf149c437ce9e3648a607975666d2a87d8b7a6c88e3a782f19951"
SHARED = ("a24_a_refused_request_creates_nothing_and_the_stream_carries_on",
          "host_fast_w2_seal_chain_keeping_and_fast_planted_lookup_miss_refusal")
NEW = ("resident_seal_preserves_witness_and_public_refusals",
       "resident_seal_refuses_changed_export_model_or_block_digest_before_witness")
MEASURE = "resident_3b_load_cpu_price"
LIMIT_S = 3.5


def prepare(root,commit):
    require(re.fullmatch("[0-9a-f]{40}",commit) and sha(PATCH)==PATCH_PIN and sha(PROBE)==PROBE_PIN,
            "exact source commit, corrected per-export checks and CPU price probe")
    git("merge-base","--is-ancestor","944936f35d0db17d9fc10c8076f6634642a54b82",commit)
    manifests=extract_sources(commit,root)
    rows={}
    for role,manifest in zip(("reference","candidate"),manifests,strict=True):
        tree=manifest.parent.parent
        stage=tree.parents[2]
        require(full_source_hash(manifest.parent,True)==COMPOSED,"branch native inventory before any test edit")
        resident=apply_resident_overlay(stage,"prover",COMPOSED)
        if role=="candidate":
            for args in (["--check"],[],["--check","--reverse"]):
                subprocess.run(["git","apply",*args,PATCH],cwd=stage,check=True)
            io=manifest.parent/"src/private_block/token_io"
            shutil.copyfile(PROBE,io/"resident_load_probe.rs")
            with (io/"classify_serve_tests.rs").open("a") as f:
                f.write('\ninclude!("resident_load_probe.rs");\n')
        rows[role]=dict(inventory=full_source_hash(manifest.parent,True),resident_adapter_inventory=resident,
                        tree=stage.name)
    require(rows["candidate"]["resident_adapter_inventory"]==rows["reference"]["inventory"],"same starting resident service")
    write(root/"source.json",dict(commit=commit,baseline=COMPOSED,roles=rows,patch_sha256=PATCH_PIN,
                                  probe_sha256=PROBE_PIN,driver_sha256=sha(Path(__file__)),threshold_cpu_seconds=LIMIT_S))


def prices(log):
    rows=re.findall(r'D65-LOAD-CPU repeat=(\d+) full=(true|false) blocks=26 ns=(\d+)',log)
    reads=re.findall(r'D65-L00-CPU repeat=(\d+) pairs=1 bytes=1572864 ns=(\d+)',log)
    require([(int(k),a) for k,a,n in rows]==[(k,a) for k in range(7) for a in
            (("true","false") if k%2==0 else ("false","true"))] and [int(k) for k,n in reads]==list(range(7)),
            "seven complete alternating pairs, measured alone with eight workers")
    runs=[]
    for k in range(7):
        measured={mode:int(n)*1e-9 for _,mode,n in rows[2*k:2*k+2]}
        full=measured["true"]
        held=measured["false"]
        runs.append(dict(full_cpu_s=full,retained_check_cpu_s=held,saving_cpu_s=full-held,
                         first_pair_read_cpu_s=int(reads[k][1])*1e-9))
    require(all(r['full_cpu_s']>0 and r['retained_check_cpu_s']>0 and r['first_pair_read_cpu_s']>0
                for r in runs), "positive process-time measurements")
    saved=statistics.median(r['saving_cpu_s'] for r in runs)
    return dict(samples=runs,median_paired_saving_cpu_s=saved,threshold_cpu_s=LIMIT_S,
                clears_price_threshold=saved>=LIMIT_S,
                median_first_activation_pair_cpu_s=statistics.median(r['first_pair_read_cpu_s'] for r in runs))


def suite(root,role,record,names):
    stage=root/record["tree"]
    crate=stage/NATIVE/"hashline"
    require(full_source_hash(crate,True)==record["inventory"],"same benchmark source before build")
    log=run(root,role+"-build",["cargo","test","--lib","--no-run","--message-format=json","--release","--features","gpu-metal",
        "--offline","--locked","-j","3","--manifest-path",crate/"Cargo.toml","--target-dir",root/(role+"-target")],"build",12,22,1800)
    events=[json.loads(row) for row in log.splitlines() if row.startswith(b'{"reason":')]
    exe,=[Path(e["executable"]) for e in events if e["reason"]=="compiler-artifact" and e["target"]["name"]=="hashline"
          and e["profile"]["test"] and e.get("executable")]
    outputs=subprocess.check_output([exe,"--list"],text=True)
    discovered=[line.removesuffix(": test") for line in outputs.splitlines() if line.endswith(": test")]
    cases={}
    for name in names:
        match,=[q for q in discovered if q.rsplit("::",1)[-1]==name]
        cases[name]=match
    return exe,cases


def execute(root,fixture):
    from proven_media.w16r2_runtime import NATIVE_SETTINGS
    src=json.loads((root/"source.json").read_bytes())
    require(src["driver_sha256"]==sha(Path(__file__)) and src["patch_sha256"]==sha(PATCH)==PATCH_PIN
            and src["probe_sha256"]==sha(PROBE)==PROBE_PIN and src["threshold_cpu_seconds"]==LIMIT_S,
            "unchanged compiled inputs and precommitted admission threshold")
    pins=qualified_fixture(fixture)
    rows={}
    measurement=None
    for role,rec in src["roles"].items():
        names=SHARED if role=="reference" else (*SHARED,*NEW,MEASURE)
        exe,cases=suite(root,role,rec,names)
        binary_hash=sha(exe)
        controls={}
        for name,qualified in cases.items():
            # The test framework owns the switches in the refusal tests. The CPU cost
            # probe alone uses the resident service settings and a fixed eight-worker pool.
            env=["env",*(v for k in sorted(os.environ) if k.startswith(("HL_","A26_FIXED_")) for v in ("-u",k)),
                 "RAYON_NUM_THREADS=8","HL_GPU=0","HL_GPU_REQUIRED=0"]
            args=[exe,"--exact",qualified,"--test-threads=1","--nocapture"]
            if name==MEASURE:
                env.extend(k+"="+v for k,v in NATIVE_SETTINGS.items() if k not in ("HL_GPU","HL_GPU_REQUIRED"))
                env.extend(["ZK60_LOAD_PROBE_EXPORT="+str(local_export("prove")),
                            "ZK60_LOAD_PROBE_SEQUENCE="+str(fixture/"activations/chunk")])
                args.append("--ignored")
            label=role+"-"+name
            log=run(root,label,[*env,*args],"cpu",12,24,600).decode()
            require(qualified in log and re.search(r"test result: ok\. 1 passed; 0 failed; 0 ignored;",log),
                    "single selected test actually passed: "+name)
            controls[name]=dict(test=qualified,guard=json.loads((root/(label+".guard.json")).read_bytes())["run_id"],
                                log_sha256=sha(root/(label+".log")))
            if name==MEASURE:
                measurement=prices(log)
        rows[role]=dict(binary_sha256=binary_hash,checks=controls)
    require(measurement and len(rows)==2,"reference, candidate and isolated price")
    write(root/"RESIDENT_PUBLIC_PRICE.json",dict(source=src,fixture=pins,test_runs=rows,price=measurement,
          scope="Isolated public revalidation price and named refusal cases. Full trained real-caller parity and a six-lane result are separate."))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("prepare","run"))
    p.add_argument("work",type=Path)
    p.add_argument("--commit")
    p.add_argument("--fixture",type=Path)
    a=p.parse_args()
    os.umask(0o077)
    root=a.work.resolve(strict=True)
    require(root.is_dir() and not root.stat().st_mode & 0o077 and not root.is_relative_to(HERE.parents[2]), "private scratch outside the repository")
    with (root/"resident-price.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        if a.mode=="prepare":
            require(a.commit,"qualified batch 3 source commit")
            prepare(root,a.commit)
        else:
            require(a.fixture,"qualified 52-token fixture")
            execute(root,a.fixture.resolve(strict=True))
