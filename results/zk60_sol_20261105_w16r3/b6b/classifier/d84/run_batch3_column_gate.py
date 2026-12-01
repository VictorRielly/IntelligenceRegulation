"""Independent seeded CPU stripe gate. Build and case are guarded leaf commands."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

# Production guard leaves use isolated Python and do not implicitly import
# from the script directory. Admit the checkout's reviewed sibling helpers.
sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_a12_residency import EXAMPLE, seed_profile
from prepare_batch3_checked_owner import NATIVE_REL, inventory, once, record_hash, require
from prepare_batch4_column_workspace import PCS
from prepare_speed_batch3_release import ASTRA, COMPONENTS, GATE, ROOT, change, extract, patch_raw, product_base
from run_batch3_cpu_profile import digest, read, require_guard, write
from run_seeded_gate import FINISHED, FIXTURE, FRAME, TRANSCRIPT, run

INPUTS = "D84_3_COLUMN_GATE_INPUTS.json"
MODES = {"reference": (1,), "column": (1, 3, 8)}
CANONICAL_ACTIVATIONS = "8558a181a336bee9eafae00ca5b62096f478abaa52951ba03f0f5ec523d9b83c"


def seed(source):
    seed_profile(source,"2")
    sample=source/f"hashline/examples/{EXAMPLE}.rs"
    sample.write_text(once(sample.read_text(),'"--dev-w16b6b-public-content-only".into()',
                          '"--dev-w16b6b-v2-public-content-only".into()'))


def prepare(work, merge, integration):
    commit, parents = product_base(merge,integration)
    require(parents is not None, "both implementations start from the actual qualified Batch 2 merge")
    work.mkdir(mode=0o700)
    pristine=extract(commit,work/"pristine")
    baseline, column = (work/role/NATIVE_REL for role in MODES)
    for tree in (baseline,column):
        shutil.copytree(pristine,tree)
    change(work/"column",patch_raw(COMPONENTS["cpu_column_workspace"]))
    clean = {role:record_hash(inventory(tree)) for role,tree in zip(MODES,(baseline,column),strict=True)}
    for tree in (baseline,column):
        seed(tree)
    old, new = inventory(baseline),inventory(column)
    require(old.keys()==new.keys() and {p for p in old if old[p]!=new[p]}=={PCS},
            "same suite, coins, frame, selector and stop; one runtime file differs")
    reference=read(integration)["all_26_trained_blocks"][0]
    require(reference["index"]==1,"the independent existing tag/candidate comparison starts at trained block one")
    result=dict(scope="Fixed-seed first trained /2 block only, no receipt sink or proof publication.",actual_batch2_merge=commit,
                batch2_gate_sha256=GATE, column_patch_sha256=COMPONENTS["cpu_column_workspace"][1],
                pristine_source_sha256=clean,seeded_source_sha256={"reference":record_hash(old),"column":record_hash(new)},
                expected_first_block={k:v for k,v in reference.items() if k!="index"},
                workers=MODES, required_scope="Astra matched stream and practical inference complete before using shared slot.")
    write(work/INPUTS,result)
    return result


def source(work,role):
    pin=read(work/INPUTS)
    tree=work/role/NATIVE_REL
    require(pin["batch2_gate_sha256"]==GATE and pin["column_patch_sha256"]==COMPONENTS["cpu_column_workspace"][1] and
            record_hash(inventory(tree))==pin["seeded_source_sha256"][role], "exact detached seeded tree")
    return pin,tree


def binary(work,role):
    return work/f"{role}-target/release/examples"/EXAMPLE


def commands(work, fixture):
    """Print a source- and fixture-checked schedule without launching a job."""
    from profile_revision2 import qualified_fixture
    fixture_pin = qualified_fixture(fixture)
    require(fixture_pin["input_token_sequence_sha256"]==FIXTURE and
            fixture_pin["activation_file_inventory_sha256"]==CANONICAL_ACTIVATIONS, "exact original fixture")
    for role in MODES:
        source(work,role)
    guards=work/"guards"
    guards.mkdir(mode=0o700,exist_ok=True)
    py=sys.executable
    script=str(Path(__file__).resolve())
    guard=str(ROOT/"scripts/zk60_resource_guard.py")

    def job(name, mode, cls, extra):
        need,cap,limit=(8,16,1800) if cls=="build" else (10,16,600)
        return [py,"-IB",guard,"run","--class",cls,"--label","d84-3-column-"+name,
                "--need-gib",str(need),"--cap-gib",str(cap),"--max-secs",str(limit),"--wait-secs","120",
                "--log",str(guards/(name+".log")),"--result-json",str(guards/(name+".json")),"--",
                py,"-IB",script,mode,str(work),*extra]

    leaves=[]
    for role in MODES:
        leaves.append(job(role+"-build","build","build",["--role",role]))
    for role, counts in MODES.items():
        for workers in counts:
            leaves.append(job(f"{role}-{workers}","case","cpu",["--role",role,"--workers",str(workers),"--fixture",str(fixture)]))
    return dict(inputs_sha256=digest(work/INPUTS), fixture=fixture_pin, sequential_commands=leaves,
                report_command=[py,"-IB",script,"report",str(work)], launched=False)


def build(work,role):
    gid=require_guard("build")
    pin,tree=source(work,role)
    cmd=["cargo","build","--release","--offline","--locked","-j","3","--no-default-features",
         "--manifest-path",tree/"hashline/Cargo.toml","--target-dir",work/f"{role}-target","--example",EXAMPLE]
    subprocess.run(cmd,check=True)
    exe=binary(work,role)
    require(b"Metal.framework" not in subprocess.check_output(["otool","-L",exe]),"separate no-Metal native test build")
    row=dict(role=role,guard_id=gid,native_source_sha256=pin["seeded_source_sha256"][role],binary_sha256=digest(exe),metal_linked=False)
    write(work/f"{role}-build.json",row)
    return row


def decode(raw):
    (size,frame),=FRAME.findall(raw)
    (state,draws),=TRANSCRIPT.findall(raw)
    return dict(frame_bytes=int(size),frame_sha256=frame.decode(),transcript_state=state.decode(),transcript_draws=int(draws))


def case(work,role,workers,fixture):
    gid=require_guard("cpu")
    require(workers in MODES[role],"one reference and three checked candidate worker settings")
    from profile_revision2 import qualified_fixture
    fixture_pin=qualified_fixture(fixture)
    require(fixture_pin["input_token_sequence_sha256"]==FIXTURE and
            fixture_pin["activation_file_inventory_sha256"]==CANONICAL_ACTIVATIONS, "exact public IDs and 52 original activation planes")
    pins,_=source(work,role)
    built=read(work/f"{role}-build.json")
    exe=binary(work,role)
    require(built["role"]==role and built["native_source_sha256"]==pins["seeded_source_sha256"][role] and
            built["binary_sha256"]==digest(exe) and built["metal_linked"] is False, "matching guarded no-Metal executable")
    name=f"{role}-{workers}"
    got,process=run(work,name,exe,fixture,workers)
    log=work/name/"fixture.log"
    require(got==pins["expected_first_block"]==decode(log.read_bytes()),"candidate reproduces the exact independently qualified first block")
    row=dict(guard_id=gid,role=role,workers=workers,fixture=fixture_pin,comparison=got,
             build_sha256=digest(work/f"{role}-build.json"),log_sha256=digest(log),**{"binary_sha256":process["binary_sha256"]})
    write(work/name/"case.json",row)
    return row


def report(work):
    pin=read(work/INPUTS)
    out={}
    guards=set()
    for role, counts in MODES.items():
        built=read(work/f"{role}-build.json")
        guard_out=read(work/"guards"/f"{role}-build.json")
        require(guard_out["run_id"]==built["guard_id"] not in guards and guard_out["class"]=="build" and
                guard_out["exit"]==guard_out["child_rc"]==0 and not guard_out["guard_killed"],"separately completed build guard")
        guards.add(built["guard_id"])
        for workers in counts:
            name=f"{role}-{workers}"
            folder=work/name
            log=folder/"fixture.log"
            rec=read(folder/"case.json")
            g=read(work/"guards"/f"{name}.json")
            require(g["class"]=="cpu" and g["exit"]==g["child_rc"]==0 and not g["guard_killed"] and
                    g["run_id"]==rec["guard_id"] not in guards, "independently completed CPU fixture")
            guards.add(g["run_id"])
            require(rec["role"]==role and rec["workers"]==workers and rec["binary_sha256"]==built["binary_sha256"] and
                    rec["build_sha256"]==digest(work/f"{role}-build.json") and rec["log_sha256"]==digest(log) and
                    rec["comparison"]==decode(log.read_bytes())==pin["expected_first_block"], "independent canonical bytes and transcript")
            refusal=folder/"diagnostics/refusals.log"
            require(FINISHED in log.read_bytes() or refusal.is_file() and FINISHED in refusal.read_bytes(),"deliberate no-publication stop")
            require(not any(x.is_file() for q in ("public","owner") for x in (folder/q).rglob("*")),"no receipt or owner files")
            out[name]=rec
    require(len({v["binary_sha256"] for v in out.values()})==2 and
            all(v["fixture"]==out["reference-1"]["fixture"] for v in out.values()),"independent binaries, identical activation input")
    return dict(scope="Only the independent CPU stripe fixed-seed first-block gate, not the combined release or throughput.",
                inputs_sha256=digest(work/INPUTS), workers=out)


if __name__=="__main__":
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("prepare","commands","build","case","report"))
    p.add_argument("work",type=Path)
    p.add_argument("--merge")
    p.add_argument("--integration",type=Path,default=ASTRA/"D84_BATCH2_INTEGRATION_GATE.json")
    p.add_argument("--role",choices=tuple(MODES))
    p.add_argument("--fixture",type=Path)
    p.add_argument("--workers",type=int)
    args=p.parse_args()
    work=args.work.resolve(strict=args.mode!="prepare")
    if args.mode=="prepare" and args.merge:
        row=prepare(work,args.merge,args.integration.resolve(strict=True))
    else:
        require(not work.stat().st_mode & 0o077,"owner-only gate work")
        if args.mode=="commands" and args.fixture:
            row=commands(work,args.fixture.resolve(strict=True))
        elif args.mode=="build" and args.role:
            row=build(work,args.role)
        elif args.mode=="case" and args.role and args.workers and args.fixture:
            row=case(work,args.role,args.workers,args.fixture.resolve(strict=True))
        elif args.mode=="report":
            row=report(work)
        else:
            p.error("prepare needs --merge, commands needs --fixture, build needs --role, case needs --role/--workers/--fixture")
    print(json.dumps(row,indent=2))
