"""Verify eight OS-random trained receipts in separate native server processes and four J31 receipts."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(sys.argv[1]).resolve(strict=True)
OUT = Path(sys.argv[2]).resolve()
sys.path.insert(0, str(ROOT))
from inputs import boundary_run, export, fixture_root, fixture_identity, NATIVE_MODELS
import d65_stream as driver

PROFILES = {
    "legacy": ("--dev-w16r2-public-content-only", "w16r2-dev-only/2", "e2f3ed604de0b3c85b726970f40a1892712ccd69ae9ca365c3f05eab5313dde7"),
    "v1": ("--dev-w16b6b-public-content-only", "w16b6b-dev-only/1", "bd45f8cb5f044df2d6ee75c665efa3a8da8a059893b595bbb4348a14e674eb46"),
    "v2": ("--dev-w16b6b-v2-public-content-only", "w16b6b-dev-only/2", "436fe34a4527d248b510280e6d1910e40ff53263629d06d539da748179ee1224"),
    "joint": ("--dev-w16b6j-public-content-only", "w16b6j-dev-only/1", "a7d627c37ed1d9d734d5466f1d10371621d32786a2d23757945811488bdf0600"),
}
def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()
def save(path, data):
    path.write_text(json.dumps(data, indent=2)+"\n")
def clean():
    return {k:v for k,v in os.environ.items() if not k.startswith(("HL_", "DYLD_", "A26_FIXED_", "D100_PHASE_", "D101_"))}
def serve(case, selector, role):
    prove = role == "prove"
    pin = PROFILES[selector]
    profile = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-" + pin[1]
    program = ROOT/("target-reference-metal" if prove else "target-reference-cpu")/"release/examples/zk60_classify"
    model = export("prove" if prove else "verify")
    diag = case/(role+"-diagnostics")
    diag.mkdir()
    env = clean()
    env.update(driver.NATIVE_SETTINGS, ZK60_MODELS=str(NATIVE_MODELS), HL_PB_ORACLE="0", HL_GPU=str(int(prove)),
               HL_GPU_REQUIRED="0", HL_OWNER_PRIVATE_DIR=str(diag), HL_A28_SEAL_AHEAD="0",
               HL_B6B_FIRST_FOLD_SLOTS="1", HL_PB_TIMING="0")
    if not prove:
        for key in driver.PROVER_ONLY_SETTINGS: env.pop(key,None)
    options = ["--witness-cache-gib","16"] if prove else ["--expect-statement",pin[2],"--min-bits","97"]
    command = [str(program),"serve" if prove else "check-serve","--export",str(model),"--tables",str(model/"token_io"),
               "--policies",driver.POLICY,"--label",driver.CONTEXT,"--lanes","1","--lane-threads","8" if prove else "4",*options,pin[0]]
    server = driver.bench.NativeServer(command,case/(role+".log"),env)
    receipt = case/"public/receipt"
    request = dict(id=case.name+"-"+role,policy=driver.POLICY,content_file=str(fixture_root()/"content.ids"),log=str(case/(role+"-events.log")))
    if prove:
        request.update(chunk=0,seq_dir=str(fixture_root()/"activations/chunk"),out=str(receipt),owner_dir=str(case/"owner"))
    else:
        request.update(expect_total=52,chunks=[dict(artifact=str(receipt),decommitment=str(case/"owner/input.dec"))])
    try:
        assert server.ready.wait(900), "native server startup timeout"
        assert server.start and (server.start.get("run_profile"),server.start.get("trained_statement_identity"))==(profile,pin[2]),(case,role,server.start)
        _,event=driver.completed(driver.response(server,request),server,"proved" if prove else "checked",request["id"])
    finally:
        server.close()
    return event["status"]
def single(case,selector,role):
    # The resident mode registers J and W16R2. Compact /1 and /2 use the release CLI.
    flag,part,identity=PROFILES[selector]
    prove=role=="prove"
    model=export("prove" if prove else "verify")
    program=ROOT/("target-reference-metal" if prove else "target-reference-cpu")/"release/examples/zk60_classify"
    receipt=case/"public/receipt"
    diag=case/(role+"-diagnostics")
    diag.mkdir()
    env=clean()
    env.update(driver.NATIVE_SETTINGS,ZK60_MODELS=str(NATIVE_MODELS),RAYON_NUM_THREADS="8" if prove else "4",
               HL_GPU=str(int(prove)),HL_GPU_REQUIRED="0",HL_PB_ORACLE="0",HL_PB_TIMING="0",
               HL_A28_SEAL_AHEAD="0",HL_OWNER_PRIVATE_DIR=str(diag),HL_B6B_FIRST_FOLD_SLOTS="1")
    if not prove:
        for key in driver.PROVER_ONLY_SETTINGS: env.pop(key,None)
    args=[str(program),role,"--export",str(model),"--tables",str(model/"token_io"),"--policy",driver.POLICY,"--label",driver.CONTEXT,flag]
    if prove:
        args+=["--content-file",str(fixture_root()/"content.ids"),"--chunk","0","--seq-dir",str(fixture_root()/"activations/chunk"),
               "--out",str(receipt),"--owner-dir",str(case/"owner")]
    else:
        args+=["--expect-statement",identity,"--min-bits","97","--artifact",str(receipt)]
        if role=="input-owner":
            args+=["--decommitment",str(case/"owner/input.dec"),"--content-file",str(fixture_root()/"content.ids")]
    with (case/(role+".log")).open("x") as out,(case/(role+".log.err")).open("x") as err:
        subprocess.run(args,cwd=case,env=env,stdout=out,stderr=err,check=True)
    events=[json.loads(ln) for ln in (case/(role+".log")).read_text().splitlines() if ln.startswith("{")]
    desired={"prove":"proved","verify":"classified","input-owner":"content-checked"}[role]
    final,=[x for x in events if x.get("event")==desired]
    assert final["verdict"]=="not-flagged" and final["chunk"]==0
    if role=="input-owner":
        assert final["content_total"]==52 and final["range"]==[0,52]
        return "content-checked"
    assert final["whole_run_floor_bits"]>=97 and final["policy"]==driver.POLICY
    if prove:
        assert final["segments"]==28
    else:
        assert final["trained_statement_identity"]==identity and final["published_by"]=="this verifier"
    return "proved" if prove else "checked"
def trained(selector,i):
    case=OUT/(selector+"-"+str(i))
    case.mkdir()
    (case/"public").mkdir()
    resident=selector in ("joint","legacy")
    method=serve if resident else single
    status=[method(case,selector,role) for role in ("prove","verify")]
    owner_check="resident check-serve" if resident else single(case,selector,"input-owner")
    receipt=case/"public/receipt"
    statement=receipt/"statement/statement.json"
    verified=json.loads(statement.read_bytes())
    flag,part,identity=PROFILES[selector]
    expected="hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-"+part
    assert (verified["run_profile"],verified["trained_statement_identity"])==(expected,identity)
    assert [verified[k] for k in ("T","content_length_n","blocks","verdict","policy")]==[128,52,26,"not-flagged",driver.POLICY]
    assert verified["whole_run_floor_bits"]>=97
    frames=sorted(receipt.glob("segment-*.bin"))
    assert [p.name for p in frames]==[f"segment-{k:03}.bin" for k in range(28)]
    ordered=[dict(index=k,size=p.stat().st_size,sha256=digest(p)) for k,p in enumerate(frames)]
    info=dict(selector=selector,index=i,status=status,entry_points=["serve","check-serve"] if resident else ["prove","verify","input-owner"],
              owner_content_check=owner_check,verified_statement_sha256=digest(statement),
              frame_inventory_sha256=hashlib.sha256("".join(f["sha256"] for f in ordered).encode()).hexdigest(),
              ordered_frames=ordered,verified={k:verified[k] for k in ("run_profile","trained_statement_identity","whole_run_floor_bits","T","blocks","content_length_n","verdict")})
    save(case/"accepted.json",info)
    print(case.name,"verified",flush=True)
    return info
def synthetic():
    target=OUT/"j31"
    target.mkdir()
    exe=Path((ROOT/"reference-test-bin").read_text().strip())
    env=clean()
    env.update(HL_GPU="1",HL_GPU_REQUIRED="1",HL_PB_ORACLE="0",HL_D100_MODE="reference",HL_D100_PER_SLOT="3",
               HL_D100_OUT=str(target/"reference"),HL_METAL_FUSED_RS="1",HL_METAL_SPARSE_FOLD="1",HL_B6B_WIDE_NTT="metal",
               HL_B6B_WIDE_COMMIT="metal",HL_B6B_FIRST_FOLD="metal",HL_B6B_FIRST_FOLD_SLOTS="1",RAYON_NUM_THREADS="8",HL_PB_TIMING="0")
    with (target/"native.log").open("x") as log:
        subprocess.run([exe,"--exact","--ignored","--nocapture","--test-threads=1","private_block::run::fork::tests::d100_j31::d100_j31_study"],cwd=target,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    events=[json.loads(line.split("D100 ",1)[1]) for line in (target/"native.log").read_text().splitlines() if "D100 {" in line]
    config,=[v for v in events if v["event"]=="config"]
    assert [config[k] for k in ("blocks","tokens","coins","check_backend","slots","workers")]==[32,128,"os","native_in_process_metal_build",1,1]
    save(target/"config.json",{k:config[k] for k in ("profile","blocks","tokens","coins","check_backend","slots","workers")})
    proofs={v["request"]:v for v in events if v["event"]=="proof_complete"}
    checks={v["request"]:v for v in events if v["event"]=="check_end"}
    proof_ends={v["request"]:v for v in events if v["event"]=="prove_end"}
    assert proofs.keys()==proof_ends.keys() and all(v["floor_bits"]>=97 for v in proof_ends.values())
    assert proofs.keys()==checks.keys() and len(proofs)==len({v["receipt_id"] for v in proofs.values()})==4
    accepted=[]
    for k,p in proofs.items():
        v=checks[k]
        assert v["accepted"] and v["frames"]==34 and v["bytes"]==p["bytes"] and v["receipt_id"]==p["receipt_id"]
        disk=target/"reference"/f"q{k}"/"frames"
        names=["d55-head.bin",*[f"d55-fork-{i:03}.bin" for i in range(32)],"d55-tail.bin"]
        assert {file.name for file in disk.iterdir()}==set(names)
        ordered=[dict(name=name,size=(disk/name).stat().st_size,sha256=digest(disk/name)) for name in names]
        assert sum(row["size"] for row in ordered)==v["bytes"]
        accepted.append(dict(request=k,receipt_id=v["receipt_id"],frames=v["frames"],bytes=v["bytes"],floor_bits=proof_ends[k]["floor_bits"],accepted=v["accepted"],ordered_frames=ordered,
                             frame_inventory_sha256=hashlib.sha256("".join(row["sha256"] for row in ordered).encode()).hexdigest()))
    assert len({v["frame_inventory_sha256"] for v in accepted})==4
    save(target/"accepted.json",accepted)
    print("j31 four unique receipts verified",flush=True)
def build_provenance():
    inventory=json.loads((ROOT/"study/example-binaries.json").read_bytes())
    record={}
    for name in ("metal","cpu"):
        exe=ROOT/("target-reference-"+name)/"release/examples/zk60_classify"
        row=inventory["reference-"+name]
        assert digest(exe)==row["sha256"] and exe.stat().st_size==row["bytes"]
        record[name]=row
    binary=Path((ROOT/"reference-test-bin").read_text().strip())
    record["synthetic_metal"]=dict(sha256=digest(binary),bytes=binary.stat().st_size)
    return record
def main():
    assert os.environ["ZK60_GUARD_RUN_ID"]
    os.umask(0o077)
    OUT.mkdir(mode=0o700,exist_ok=False)
    programs=build_provenance()
    save(OUT/"programs.json",programs)
    for role in ("prove","verify"): os.environ["D100_"+role.upper()+"_EXPORT"]=str(boundary_run.local_export(role))
    assert fixture_identity(fixture_root())==json.loads((ROOT/"fixture-pin.json").read_bytes())
    for selector in ("v1","v2","joint","legacy"):
        pair=[trained(selector,i) for i in range(2)]
        assert len({v["verified_statement_sha256"] for v in pair})==len({v["frame_inventory_sha256"] for v in pair})==2
    synthetic()
if __name__=="__main__": main()
