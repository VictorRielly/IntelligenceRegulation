"""Stage deterministic trained-block comparisons and a real-publisher A12 failure control."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, POLICY, local_export, require, sha
from profile_revision2 import CRATES, qualified_fixture
from replay_revision2 import SPEC
from candidate_spec import read_candidate
from proven_media.classifier_cli import CONTEXT
from proven_media.shieldstral_fast_runtime import NATIVE_MODELS

SOL = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/d84"
sys.path.insert(0, str(SOL))
from check_a12_residency import DISCARD_BLOCK, EXAMPLE, FEATURE, PROTOCOL, seed_profile
from prepare_batch_round import edit
from prepare_a12_residency import METAL

FAULT = "ASTRA_BATCH2_TEST_A12_FAULT"
MESSAGE = "batch2 fixture declined the second compact source upload"
STOP = "batch2 fixture counted the final trained block"
BLOCKS = 26
PB = Path("hashline/src/private_block")
ROW = re.compile(rb"^BATCH2-FRAME\|(\d+)\|(\d+)\|([0-9a-f]{64})$", re.M)
STATE = re.compile(rb"^BATCH2-STATE\|(\d+)\|([0-9a-f]{64})\|(\d+)$", re.M)
TABLES = re.compile(rb"^BATCH2-TABLES\|(\[[0-9, ]+\])$", re.M)


def inventory(tree):
    rows = {p.relative_to(tree).as_posix(): sha(p) for c in CRATES for p in (tree/c).rglob("*")
            if p.is_file() and "target" not in p.relative_to(tree).parts}
    return hashlib.sha256(json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def inject(tree):
    # The first buffer is acquired. Failing the second upload exercises cleanup
    # before either row may be registered in the thread-local resident cache.
    point = "let uploaded = [upload(c, a)?, upload(c, h)?];"
    body = f'''let first_source = upload(c, a)?;
        if std::env::var_os("{FAULT}").is_some() {{
            eprintln!("BATCH2-FAULT|after-first-upload");
            return Err("{MESSAGE}".into());
        }}
        let uploaded = [first_source, upload(c, h)?];'''
    edit(tree / METAL, [(point, body)])


def deterministic(tree):
    seed_profile(tree, "2")
    path = tree/"hashline/examples"/(EXAMPLE + ".rs")
    edit(path, [('assert_eq!(std::env::var("HL_GPU").as_deref(), Ok("0"));',
                 'assert!(matches!(std::env::var("HL_GPU").as_deref(), Ok("0" | "1")));'),
                ('"--dev-w16b6b-public-content-only".into()', '"--dev-w16b6b-v2-public-content-only".into()')])
    edit(tree / PB / "token_io/classify_cli.rs", [(DISCARD_BLOCK,
         '''        // Count trained frames in memory and discard them before any sink write.
        if k > 26 { return Err("unexpected output stage in trained-block fixture".into()); }
        drop(bytes);
        event''')])
    edit(tree / PB / "token_io/classify_run.rs", [('''if k == 0 {
            let state = tr.state().iter().map(|b| format!("{b:02x}")).collect::<String>();
            eprintln!("D84-FIXTURE-TRANSCRIPT|{state}|{}", tr.counter());
        }''','''{
            let state = tr.state().iter().map(|b| format!("{b:02x}")).collect::<String>();
            eprintln!("BATCH2-STATE|{}|{state}|{}", k + 1, tr.counter());
        }''')])
    edit(tree / PB / "wire.rs", [('''if wide && g.k == 1 {
        use sha2::{Digest as _, Sha256};
        eprintln!("D84-FIXTURE-FRAME|{}|{:x}", out.len(), Sha256::digest(&out));
        return Err("D84 fixture completed the first block without writing a receipt".into());
    }''',f'''if wide && (1..=26).contains(&g.k) {{
        use sha2::{{Digest as _, Sha256}};
        eprintln!("BATCH2-FRAME|{{}}|{{}}|{{:x}}", g.k, out.len(), Sha256::digest(&out));
        if g.k == 26 {{ return Err("{STOP}".into()); }}
    }}''')])
    start = "    let acc = {\n        // [A12] the device slots' table kernels"
    end = "    let slots = match side {\n        Side::Prove { out, .. } => out,"
    edit(tree / PROTOCOL, [(start, f"    {FEATURE}\n    let initial_tables = crate::gpu::MetalTables::build_stats();\n" + start),
        (end, f'''    {FEATURE}
    {{
        let observed = crate::gpu::MetalTables::build_stats();
        let delta: [u64; 8] = std::array::from_fn(|i| observed[i] - initial_tables[i]);
        eprintln!("BATCH2-TABLES|{{delta:?}}");
    }}
''' + end)])


def stage(root, exact, expected, baseline=False):
    require(inventory(exact) == expected, "exact release input before test-only edits")
    for role in (("seeded",) if baseline else ("seeded","publisher")):
        tree = root/role
        tree.mkdir(mode=0o700)
        for name in CRATES:
            shutil.copytree(exact/name, tree/name, ignore=shutil.ignore_patterns("target"))
        require(inventory(tree) == expected, "independent test source copy")
        if role == "seeded":
            deterministic(tree)
        if not baseline:
            inject(tree)
        yield role, inventory(tree)


def build(root, role):
    tree = root/role
    exe = EXAMPLE if role == "seeded" else "zk60_classify"
    target = root/(role+"-target")
    subprocess.run(["cargo","build","--release","--offline","--locked","-j","3","--features","gpu-metal",
                    "--manifest-path",tree/"hashline/Cargo.toml","--target-dir",target,"--example",exe],check=True)
    return target/"release/examples"/exe


def sample(root, name, exe, fixture, workers, gpu, fault, required, *, publisher=False):
    # Keep interrupted attempts for diagnosis. A completed run can be parsed
    # again with the same inputs and executable after a later case fails.
    role = "publisher" if publisher else "seeded"
    key = dict(workers=workers, gpu=gpu, fault=fault, required=required,
               executable=sha(exe), source=inventory(root/role), input_ids=sha(fixture/"content.ids"))
    receipt = root/(name+"-completed.json")
    if receipt.exists():
        saved = json.loads(receipt.read_bytes())
        require(key == saved["key"], "completed attempt has identical inputs and executable")
        folder = root / saved["folder"]
        require(folder.parent == root and folder.is_dir() and not folder.is_symlink(), "local attempt directory")
        require(sha(folder/"native.log") == saved["log_sha256"], "completed native log digest")
        code = saved["exit"]
    else:
        folder = Path(tempfile.mkdtemp(prefix=name+"-",dir=root))
    public = folder/"public"
    export = local_export("prove")
    env = {k:v for k,v in os.environ.items() if not k.startswith(("HL_", "DYLD_", "ASTRA_BATCH2_","A26_FIXED_"))}
    env.update(ZK60_MODELS=str(NATIVE_MODELS),HL_GPU=str(int(gpu)),HL_GPU_REQUIRED=str(int(required)),
               HL_CLASSIFY_HOST_FAST="0",HL_METAL_DEVICE_TABLES="1",HL_PB_ORACLE="0",
               HL_OWNER_PRIVATE_DIR=str(folder/"diagnostics"),RAYON_NUM_THREADS=str(workers))
    if fault:
        env[FAULT] = "1"
    if publisher:
        require(gpu and fault and required, "real publisher is only used for the required-device refusal")
        cmd = [exe, "prove", read_candidate(SPEC).flag, "--export", export, "--tables", export/"token_io",
             "--policy", POLICY, "--label", CONTEXT, "--content-file", fixture/"content.ids", "--chunk", "0",
             "--seq-dir", fixture/"activations/chunk", "--out", public/"receipt", "--owner-dir", folder/"owner"]
    else:
        cmd = [exe,export,fixture,folder,CONTEXT]
    log = folder/"native.log"
    if not receipt.exists():
        public.mkdir(mode=0o700)
        with log.open("xb") as out:
            code = subprocess.run(cmd,env=env,stdout=out,stderr=subprocess.STDOUT).returncode
    raw = log.read_bytes()
    refusals = folder/"diagnostics/refusals.log"
    diagnostics = refusals.read_bytes() if refusals.exists() else b""
    require(code==1, "expected deliberate terminal refusal from trained fixture")
    require(not any(p.is_file() for p in public.rglob("*")) and not (public/"receipt").exists() and
            not any(p.is_file() for p in (folder/"owner").rglob("*")), "no published or partial packet or owner artifact")
    count = raw.count(b"BATCH2-FAULT|after-first-upload")
    require(count == (1 if publisher else BLOCKS if fault else 0), "fault reached at the selected compact uploads")
    output = dict(workers=workers, gpu=gpu, required=required, fault_count=count, exit=code,
                  public_artifacts=0, native_log_sha256=sha(log), binary_sha256=key["executable"])
    def checkpoint():
        if not receipt.exists():
            state = dict(key=key, folder=folder.name, exit=code, log_sha256=output["native_log_sha256"])
            with tempfile.NamedTemporaryFile("w",dir=root,delete=False) as file:
                json.dump(state,file)
            os.replace(file.name,receipt)
        return output
    if publisher:
        require(("A12 compact slot sources: " + MESSAGE).encode() in raw + diagnostics and
                b'"event":"proved"' not in raw, "required-device refusal from the injected second upload")
        return checkpoint()
    require(STOP.encode() in raw+diagnostics, "reached final trained block before emitting an artifact")
    frames, states = ROW.findall(raw), STATE.findall(raw)
    indices = list(range(1,BLOCKS+1))
    require([int(x[0]) for x in frames] == [int(x[0]) for x in states] == indices, "all 26 ordered trained blocks")
    output["blocks"] = [dict(index=int(i),frame_bytes=int(n),frame_sha256=h.decode(),
                         transcript_state=s.decode(),transcript_draws=int(d))
                        for (i,n,h),(_,s,d) in zip(frames,states,strict=True)]
    counters = [json.loads(row) for row in TABLES.findall(raw)]
    require(len(counters)==BLOCKS and all(len(row)==8 for row in counters), "all trained slot-table counters")
    output["a12_counters"] = [sum(col) for col in zip(*counters,strict=True)]
    return checkpoint()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("stage","run"))
    parser.add_argument("work",type=Path)
    parser.add_argument("--native",type=Path)
    parser.add_argument("--expect-inventory")
    parser.add_argument("--fixture",type=Path)
    parser.add_argument("--baseline",action="store_true")
    parser.add_argument("--reference",type=Path)
    args = parser.parse_args()
    os.umask(0o077)
    root=args.work.resolve(strict=True)
    require(not root.stat().st_mode & 0o077,"private test workspace")
    if args.mode=="stage":
        require(args.native and args.expect_inventory, "exact detached source and checked inventory")
        record=dict(baseline=args.baseline,production_inventory=args.expect_inventory,
                    staged=dict(stage(root,args.native.resolve(strict=True),args.expect_inventory,args.baseline)))
        with (root/"controls-source.json").open("x") as out: json.dump(record,out,indent=2)
    else:
        from check_revision2_integration import read
        source=read(root/"controls-source.json")
        require(source["baseline"] == args.baseline, "selected fixture role")
        for role,pin in source["staged"].items():
            require(inventory(root/role)==pin,"unchanged test sources")
        fix=args.fixture.resolve(strict=True)
        pins=qualified_fixture(fix)
        seeded=build(root,"seeded")
        modes=[("cpu-1",1,False,False)]
        if not args.baseline:
            modes += [("cpu-3",3,False,False),("cpu-8",8,False,False),("metal-8",8,True,False),
                      ("metal-8-optional-decline",8,True,True)]
        samples={n:sample(root,n,seeded,fix,w,g,f,False) for n,w,g,f in modes}
        first=samples["cpu-1"]["blocks"]
        golden=read(SOL/"EXACT_V2_ORACLE_GATE.json")["first_block_parity"]
        require({k:first[0][k] for k in golden}==golden, "first block matches all independently tagged digest and transcript fields")
        if args.baseline:
            require(source["production_inventory"]==read(HERE/"REVISION2_INTEGRATION_GATE.json")["qualified_sources_sha256"],
                    "tagged source for the 26-block reference")
        else:
            require(args.reference is not None,"tagged 26-block digest reference")
            reference=read(args.reference)
            require(reference["source"]["baseline"] and reference["blocks"]==first,"exact tagged 26-block control")
            require(all(row["blocks"]==first for row in samples.values()),"all 26 frame bytes and transcript states")
            require(samples["metal-8"]["a12_counters"][5]>samples["metal-8-optional-decline"]["a12_counters"][5]
                    and samples["metal-8-optional-decline"]["a12_counters"][7]>samples["metal-8"]["a12_counters"][7],
                    "real residency hits without fault and host table declines with the optional fault")
            publisher=build(root,"publisher")
            samples["metal-required-decline"]=sample(root,"metal-required-decline",publisher,fix,8,True,True,True,publisher=True)
        result=dict(source=source,fixture=pins,blocks=first,
                    modes={k:{n:v for n,v in row.items() if n!="blocks"} for k,row in samples.items()})
        with (root/"controls-results.json").open("x") as out: json.dump(result,out,indent=2)
