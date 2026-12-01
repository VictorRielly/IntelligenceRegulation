"""Prepare matched resident binaries and measure the installed and compact profiles."""
import argparse
import io
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tarfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from boundary_run import PILOT, REPO, require, sha
from check_integration import git, NATIVE
from check_revision2_integration import read
from profile_revision2 import CRATES, COMMIT as TAGGED
from qualify_trained import run_guard
from run_trained import full_source_hash

PATCH=HERE/"stream_resident_v2.patch"
CANDIDATE="806a0d64124d854cf018e0e58009fd701baf4ec3"
QUALIFIED_MERGE="d46a0e5f72e0b516dbaf55fa1d9e8e70d51ed0f8"
ALLOWED={"hashline/src/private_block/token_io/classify_serve.rs","hashline/src/private_block/token_io/classify_w16r2.rs"}
EXPECTED={CANDIDATE:"9d58a9dd385384a485d4598ebd0b73865e91c88fdb71e2872344150feb93d12b",
          TAGGED:"a06a78b80890cb0f90a0fe665216bbd58df6f1bf8ee15d20ff860b89d49830a4"}


def write(path,value):
    with path.open("x") as f:
        json.dump(value,f,indent=2)
        f.write("\n")


def prepare(root,commit):
    require(commit in EXPECTED,"approved exact source")
    prepare_inventory(root,commit,EXPECTED[commit])


def prepare_inventory(root,commit,expected):
    require(git("rev-parse",commit+"^{commit}").decode().strip()==commit,"exact benchmark commit")
    require(sha(PATCH)=="6baa852cc7269f0938d722c7d9420ee8af51e414740d28b228541fb57413f3b7","reviewed two-file selector patch")
    archive=git("archive",commit,"--",*(NATIVE/c for c in CRATES))
    trees={}
    for role in ("prover","guest"):
        dest=root/(role+"-source")
        dest.mkdir(mode=0o700)
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            tar.extractall(dest,filter="data")
        trees[role]=apply_resident_overlay(dest,role,expected)
    require(len(set(trees.values()))==1,"identical benchmark source in both builds")
    write(root/"source.json",dict(commit=commit,original_inventory=expected,patched_inventory=trees["prover"],
                                 overlay_sha256=sha(PATCH),changed=sorted(ALLOWED)))


def apply_resident_overlay(dest,role,expected):
    dest=dest.resolve(strict=True)
    src=dest/NATIVE
    require(full_source_hash(src/"hashline",role=="prover")==expected,"clean six-crate selected source")
    before={p.relative_to(src).as_posix():sha(p) for name in CRATES for p in (src/name).rglob("*") if p.is_file()}
    subprocess.run(["git","apply","--check",PATCH],cwd=dest,check=True)
    subprocess.run(["git","apply",PATCH],cwd=dest,check=True)
    subprocess.run(["git","apply","--reverse","--check",PATCH],cwd=dest,check=True)
    after={p.relative_to(src).as_posix():sha(p) for name in CRATES for p in (src/name).rglob("*") if p.is_file()}
    require(before.keys()==after.keys() and {p for p,h in before.items() if after[p]!=h}==ALLOWED,
            "only resident dispatch and export retention differ")
    return full_source_hash(src/"hashline",role=="prover")


def build(root):
    source=read(root/"source.json")
    bins={}
    for role in ("prover","guest"):
        crate=root/(role+"-source")/NATIVE/"hashline"
        require(full_source_hash(crate,role=="prover")==source["patched_inventory"],"unchanged private benchmark sources")
        target=root/(role+"-target")
        run_guard(root,"stream-build-"+role,["cargo","build","--release","--offline","--locked","-j","3",
                  "--manifest-path",crate/"Cargo.toml","--target-dir",target,"--example","zk60_classify",
                  *(["--features","gpu-metal"] if role=="prover" else [])],kind="build",need=8,cap=16,timeout=600)
        binary=target/"release/examples/zk60_classify"
        require(("Metal.framework" in subprocess.check_output(["otool","-L",binary],text=True))==(role=="prover"),
                "expected executable linkage")
        bins[role]=dict(path=str(binary),sha256=sha(binary))
    require(bins["prover"]["sha256"]!=bins["guest"]["sha256"],"independent CPU guest")
    v2=read(HERE/"REVISION2_TRAINED_RESULT.json")
    legacy=read(HERE/"REVISION2_INTEGRATION_GATE.json")["accepted_receipts"]["cpu"]["W16R2"]
    baseline_identity=read(PILOT/"native/c0.sexual.native.json")["verified"]["trained_statement_identity"]
    common=dict(commit=source["commit"],overlay_sha256=source["overlay_sha256"],**bins)
    config={
        "installed":dict(**common,profile=legacy["profile"],identity=baseline_identity,max_frame_bytes=legacy["proof_bytes"],
                         flag="--dev-w16r2-public-content-only"),
        "small":dict(**common,profile=v2["profile"],identity=v2["trained_identity"],max_frame_bytes=v2["canonical_wire_limit"],
                     flag="--dev-w16b6b-v2-public-content-only"),
    }
    write(root/"config.json",config)


def arm(root,name):
    run_guard(root,"stream-"+name,[sys.executable,"-IB",HERE/"d65_stream.py",root,name,root/"config.json"],
              kind="gpu",need=128,cap=190,timeout=6000)


def distribution(values):
    ordered=sorted(values)
    # Nearest-rank p95, median p50.
    return dict(min_s=ordered[0],p50_s=statistics.median(ordered),
                p95_s=ordered[(95*len(ordered)+99)//100-1],max_s=ordered[-1])


def collect(root, *, verify_existing=False):
    source=read(root/"source.json")
    if source["commit"]==CANDIDATE:
        git("merge-base","--is-ancestor",CANDIDATE,QUALIFIED_MERGE)
        tree=git("rev-parse",f"{CANDIDATE}:{NATIVE}").decode().strip()
        require(tree==git("rev-parse",f"{QUALIFIED_MERGE}:{NATIVE}").decode().strip()
                and tree=="81983e1a0551810e6316e054e6885e7d6dbc1fba","same complete native tree as the qualified merge")
        source.update(qualified_merge=QUALIFIED_MERGE,native_git_tree=tree)
    out={"source":source,"arms":{}}
    for failed in sorted(root.glob("failed-installed-owner-layout-*")):
        g=read(failed/"stream-installed.guard.json")
        events=[json.loads(line) for line in (failed/"installed/serve.log").read_text().splitlines() if line.startswith("{")]
        requests=[event for event in events if event["event"]=="served"]
        refusals=[json.loads(line)["detail"] for line in (failed/"installed/diagnostics/refusals.log").read_text().splitlines()]
        require(g["exit"]!=0 and len(requests)==len(refusals)==6 and all(event["status"]=="refused" for event in requests)
                and all("inside the run's parent directory" in line for line in refusals)
                and not any((failed/"installed").rglob("segment-*.bin")),"retained failed warmup contained no completed proof")
        out.setdefault("excluded_attempts",[]).append(dict(arm="installed",guard_id=g["run_id"],refused_warmups=6,
            completed_proofs=0,reason="The caller put the private owner directory under the publication parent.",
            correction="Dedicated public receipt subdirectory and separate private owner directory for every request in both arms.",
            native_events_sha256=sha(failed/"installed/serve.log")))
    controls=[]
    for arm in ("installed","small"):
        x=read(root/arm/"measurement.json")
        g=read(root/("stream-"+arm+".guard.json"))
        require(g["exit"]==0 and g["guard_killed"] is None and x["verified_receipts"]==54,"all receipts checked")
        rows=x["requests"]
        require([r["index"] for r in rows]==list(range(54)),"one completed check per planned request")
        controls.append([(r["post_index"],r["content_tokens"],r["verdict"]) for r in rows])
        timed=rows[6:]
        x["steady_latency"]={name:distribution([r[b]-r[a] for r in timed]) for name,a,b in (
            ("arrival_to_proved","arrival_s","proved_s"),("arrival_to_verified","arrival_s","checked_s"),
            ("witness_ready_to_proved","witness_ready_s","proved_s"))}
        x["steady_latency"]["native_prover_service"]=distribution([r["prover_service_s"] for r in timed])
        x["steady_latency"]["native_verifier_service"]=distribution([r["guest_service_s"] for r in timed])
        x["guard"]={k:g[k] for k in ("run_id","ts_end","child_wall_seconds","peak_rss_gib","peak_vram_mib")}
        for n,total,content in (("steady",6144,822),("amortized",6912,927)):
            require((x["windows"][n]["proved_positions"],x["windows"][n]["content_positions"])==(total,content),"matched counts")
        out["arms"][arm]=x
    require(controls[0]==controls[1],"identical checked request stream and classifier verdicts")
    config=read(root/"config.json")
    for role in ("prover","guest"):
        expected=config["small"][role]["sha256"]
        require(all(x[role+"_sha256"]==expected for x in out["arms"].values()),"same "+role+" for both profiles")
    raw=json.dumps(out)
    require(not re.search(r"/(?:Users|private|tmp)/",raw),"public measurements contain no local paths")
    path=root/"D65_MATCHED_STREAM.json"
    if verify_existing and path.exists():
        require(read(path)==out,"saved stream agrees with fresh readback of all source, arm, and guard records")
    else:
        write(path,out)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("prepare","build","installed","small","collect"))
    p.add_argument("work",type=Path)
    p.add_argument("--commit",choices=tuple(EXPECTED))
    args=p.parse_args()
    os.umask(0o077)
    root=args.work.resolve(strict=True)
    require(not root.stat().st_mode & 0o077,"fresh owner-only stream scratch")
    if args.mode=="prepare":
        prepare(root,args.commit)
    elif args.mode=="build":
        build(root)
    elif args.mode=="collect":
        collect(root)
    else:
        arm(root,args.mode)
