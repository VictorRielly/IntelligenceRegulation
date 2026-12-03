"""Bind the census artifacts to native source, binaries, guards and verified receipts."""
import argparse
import hashlib
import json
from pathlib import Path

def read(p):
    return json.loads(p.read_bytes())
def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def save(path,data):
    path.write_text(json.dumps(data,indent=2)+"\n")
def guard(p):
    g=read(p)
    assert g["exit"]==0 and not any(g[k] for k in ("guard_killed","refused","guard_error","gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))
    return {k:g[k] for k in ("run_id","label","class","ts_end","exit","enforcement","child_wall_seconds","peak_rss_gib","peak_vram_mib")}
def provenance(stage,requests,guard_path):
    candidate=stage/"fixed/positive-controls"; fresh=stage/"fresh"
    g={"fixed_build":guard(candidate/"build.guard.json"),"fixed_compute":guard(candidate/"compute.guard.json"),"fresh_compute":guard(guard_path)}
    waits=[]
    for kind in ("examples","tests"):
        candidates=sorted(fresh.glob("build-reference-"+kind+"-*/guard.json"))
        passed=[x for x in candidates if read(x).get("exit")==0]
        for failed in set(candidates)-set(passed):
            attempt=read(failed)
            assert attempt.get("refused") and attempt.get("child_wall_seconds") is None
            waits.append({k:attempt.get(k) for k in ("run_id","label","ts_end","exit","refused")})
        p,=passed
        g["fresh_build_"+kind]=guard(p)
    source=read(stage/"sources.json")
    fresh_programs=read(requests/"programs.json")
    bins={}
    for n in (3,8):
        b=read(candidate/f"bin-{n}.json")
        assert sha(Path(b["path"]))==b["sha256"]
        bins[str(n)]=b["sha256"]
    for name,exe in (("metal",fresh/"target-reference-metal/release/examples/zk60_classify"),
                     ("cpu",fresh/"target-reference-cpu/release/examples/zk60_classify"),
                     ("synthetic_metal",Path((fresh/"reference-test-bin").read_text().strip()))):
        assert fresh_programs[name]["sha256"]==sha(exe)
    here=Path(__file__).resolve().parent
    recipes={n:sha(here/n) for n in ("stage.py","owner.rs.txt","oracle.rs.txt","census.py","fresh.py","run_fresh.py","provenance.py","previous_bound.py")}
    native_tools={n:sha(fresh/n) for n in ("build.py","inputs.py")}
    return dict(source=source,recipes_sha256=recipes,original_fresh_tools_sha256=native_tools,
                fixed_control_binary_sha256=bins,fresh_programs=fresh_programs,guards=g,
                build_admission_expirations=sorted(waits,key=lambda x:x["ts_end"]),fixture=read(fresh/"fixture-pin.json"),
                fixed_observed_frame_inventory_sha256=sha(candidate/"ordered-frames.json"),plain_fixed_harness_revision=read(stage/"fixed/source-manifest.json")["revision"],
                fresh_synthetic_config=read(requests/"j31/config.json"))
def superseded_native(root):
    # The partial resident-mode attempt stopped on an unregistered /1 selector.
    from census import counts, native_lines, match
    g=read(root/"guard.json")
    assert g["exit"]==1 and not g["guard_killed"] and not g["refused"] and not g["guard_error"]
    failure=root/"requests/v1-0/prove.log.err"
    assert failure.read_text().strip()=="zk60_classify serve: unknown argument `--dev-w16b6b-public-content-only`"
    assert not (root/"requests/v1-0/accepted.json").exists()
    rows=[]
    for p in sorted((root/"requests").glob("joint-*")):
        acc=read(p/"accepted.json")
        assert acc["status"]==["proved","checked"]
        pair={s:counts(native_lines(p/(s+".log.err")),"joint",s) for s in ("prove","verify")}
        match(pair)
        rows.append(dict(index=acc["index"],inventory=acc["frame_inventory_sha256"],statement=acc["verified_statement_sha256"],
                         matched_per_side=len(pair["verify"]["eligible"]),occupied=sorted({v["occupied"] for v in pair["verify"]["eligible"].values()})))
    assert len(rows)==len({r["inventory"] for r in rows})==2
    return dict(run_id=g["run_id"],exit=g["exit"],failure=failure.read_text().strip(),prior_J=rows,guard_sha256=sha(root/"guard.json"))
def receipts(requests):
    obj={}
    labels={"legacy":"W16R2","v1":"/1","v2":"/2","joint":"J"}
    for key,name in labels.items():
        rows=[]
        for i in range(2):
            case=requests/(key+"-"+str(i));acc=read(case/"accepted.json")
            assert acc["selector"]==key and acc["index"]==i and acc["status"]==["proved","checked"]
            receipt=case/"public/receipt"
            assert sha(receipt/"statement/statement.json")==acc["verified_statement_sha256"]
            for frame in acc["ordered_frames"]:
                p=receipt/f"segment-{frame['index']:03}.bin"
                assert sha(p)==frame["sha256"] and p.stat().st_size==frame["size"]
            assert acc["frame_inventory_sha256"]==hashlib.sha256("".join(r["sha256"] for r in acc["ordered_frames"]).encode()).hexdigest()
            rows.append(acc)
        obj[name]=rows
    synthetic=read(requests/"j31/accepted.json")
    for r in synthetic:
        path=requests/"j31/reference"/f"q{r['request']}"
        assert r["accepted"] and len(r["ordered_frames"])==r["frames"]==34 and (path/"receipt.id").read_text()==r["receipt_id"]
        for frame in r["ordered_frames"]:
            p=path/"frames"/frame["name"]
            assert p.stat().st_size==frame["size"] and sha(p)==frame["sha256"]
        assert r["frame_inventory_sha256"]==hashlib.sha256("".join(v["sha256"] for v in r["ordered_frames"]).encode()).hexdigest()
    assert len({x["frame_inventory_sha256"] for rows in list(obj.values())+[synthetic] for x in rows})==12
    obj["J31"]=synthetic
    return obj
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ("stage","requests","fresh_guard","out"): ap.add_argument(k,type=Path)
    ap.add_argument("--superseded-resident-attempt",type=Path)
    a=ap.parse_args()
    source=provenance(a.stage,a.requests,a.fresh_guard)
    if a.superseded_resident_attempt:
        source["superseded_fresh_run"]=superseded_native(a.superseded_resident_attempt)
    save(a.out/"SOURCE.json",source)
    save(a.out/"FRESH_RECEIPTS.json",receipts(a.requests))
