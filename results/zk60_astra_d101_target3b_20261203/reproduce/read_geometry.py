"""Capture actual compact caller fields from the independently built Target 2 parent."""
import argparse
import hashlib
import json
from pathlib import Path
from parity_census import CASES, caller_geometry, read


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("census_parent",type=Path)
    p.add_argument("out",type=Path)
    args=p.parse_args()
    root=args.census_parent
    checks=root/"positive-controls"
    records=read(checks/"ordered-frames.json")
    guards={}
    for op in ("build","compute"):
        g=read(checks/(op+".guard.json"))
        assert g["exit"]==0 and not any(g.get(k) for k in ("guard_killed","refused","guard_error","gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))
        guards[op]=g["run_id"]
    source=read(root/"source-manifest.json")
    out=dict(revision=source["revision"],native_sha256=source["native_sha256"],guards=guards,profiles={},
             fixture_sources=read(root/"refusal-source-manifest.json"))
    for profile,(tag,blocks) in CASES.items():
        r=records[profile]
        assert r["honest_verified"] and len(r["frames"])==(34 if tag=="j31" else 28)
        path,=[p for p in checks.glob(tag+"-*/native.log") if hashlib.sha256(p.read_bytes()).hexdigest()==r["native_log_sha256"]]
        binary = read(checks / ("bin-8.json" if tag == "j31" else "bin-3.json"))
        assert r["binary_sha256"] == binary["sha256"]
        geometry = caller_geometry(path)
        compact = {(r["base_rows"], r["extra_rows"], r["extra_prefix"], r["physical_rows"]):r["calls"]
                   for r in geometry if (r["width"], r["code_log"], r["pads_per_row"]) == (2**20, 21, 275)}
        predicted = {(36,0,0,36):blocks, (40,2,15,42):blocks} if blocks else {}
        out["profiles"][profile]=dict(caller_geometry=geometry, matches_corrected_selector=(compact == predicted),
                                     native_log_sha256=r["native_log_sha256"],
                                     binary_sha256=r["binary_sha256"])
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(out,indent=2)+"\n")


if __name__=="__main__":
    main()
