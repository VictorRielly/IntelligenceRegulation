"""Reopen native control artifacts and summarize exact measured operations, scratch and CPU replay."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
REPO=Path.cwd()
BASE=REPO/"results/zk60_astra_d101_target5_baseline_20261203"
def read(p):return json.loads(p.read_bytes())
def save(p,x):p.write_text(json.dumps(x,indent=2)+"\n")
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def guard(p):
    g=read(p)
    assert g["exit"]==0 and not any(g[k] for k in ("guard_killed","refused","guard_error","gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))
    return {k:g.get(k) for k in ("run_id","label","class","ts_end","enforcement","exit","cap_gib","peak_rss_gib","peak_vram_mib","child_wall_seconds")}
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ("work","pins","out"):ap.add_argument(k,type=Path)
    a=ap.parse_args();w=a.work;out=a.out;out.mkdir(exist_ok=True)
    pins=read(a.pins);guards={};arms={}
    for side in ("ordinary-parent","ordinary-candidate","counted"):
        sources=w/side;pc=sources/"positive-controls"
        pd=read(sources/"source-manifest.json")
        ids={str(n):read(pc/f"bin-{n}.json") for n in (3,8)}
        assert all(sha(Path(v["path"]))==v["sha256"] for v in ids.values())
        arms[side]=dict(native_revision=pd["revision"],native_sha256=pd["native_sha256"],
                        ordinary_reference_sha256=pd["reference"]["source_sha256"],fixed_source=read(sources/"refusal-source-manifest.json"),
                        bin_sha256={k:v["sha256"] for k,v in ids.items()},frame_inventory_sha256=sha(pc/"ordered-frames.json"))
        for stage in ("build","compute"): guards[side+"-"+stage]=guard(pc/(stage+".guard.json"))
    witness=read(w/"witness/witness.json")
    guards["decline_witness"]=guard(w/"witness/guard.json")
    for row in witness["runs"]:assert sha(w/"witness"/f"threads-{row['threads']}.log")==row["log_sha256"]
    assert [r["threads"] for r in witness["runs"]]==[1,3,8]
    for stage in ("examples","tests"):
        good=[p for p in (w/"candidate").glob("build-reference-"+stage+"-*/guard.json") if read(p)["exit"]==0]
        p,=good; guards["candidate_release_"+stage]=guard(p)
    guards["parent_cpu_build"]=guard(w/"parent-cpu-guest/guard.json");guards["cross_cpu"]=guard(w/"cross/guard.json")
    cross=read(w/"cross/CROSS_CPU.json")
    assert cross["guard"]==guards["cross_cpu"]["run_id"]
    assert cross["first_parent"]==arms["ordinary-parent"]["native_revision"] and cross["candidate"]==arms["ordinary-candidate"]["native_revision"]
    public=w/"cross/requests"
    for label,row in cross["profiles"].items():
        if label=="J31":
            assert sha(public/"j31/parent-cpu.log")==row["native_log_sha256"]
            receipts=row["receipts"]; assert len(row["parent_cpu"])==len(receipts)==4
            for receipt in receipts:
                frames=public/f"j31/reference/q{receipt['request']}/frames"
                for f in receipt["ordered_frames"]:
                    assert sha(frames/f["name"])==f["sha256"] and (frames/f["name"]).stat().st_size==f["size"]
        else:
            case=public/(label+"-0");rec=row["receipt"];assert sha(case/"parent-cpu.log")==row["frozen_cpu_log_sha256"]
            assert sha(case/"public/receipt/statement/statement.json")==rec["verified_statement_sha256"]
            for f in rec["ordered_frames"]:
                frame=case/"public/receipt"/f"segment-{f['index']:03}.bin"
                assert sha(frame)==f["sha256"] and frame.stat().st_size==f["size"]
    src=dict(pins=pins,arms=arms,first_parent_reuse=read(w/"ordinary-parent/reuse.json"),guards=guards,
             baseline_sha256=sha(BASE/"FIXED_CENSUS.json"),independent_witness=witness,
             parent_cpu_guest=read(w/"parent-cpu-guest/build.json"))
    save(out/"SOURCE.json",src);save(out/"CROSS_CPU.json",cross)
if __name__=="__main__":main()
