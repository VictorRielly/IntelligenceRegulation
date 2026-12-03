"""Run fixed controls and verify paired first-W2 census rows for proof and intact verification."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

CASES={"W16R2":("legacy",0),"/1":("v1",26),"/2":("v2",26),"J":("joint",26),"J31":("j31",32)}
FIELDS=("terms","term_tile_intersections","tensor_leaves","full_sibling_pairs","clipped_terminal_singletons","observed_fused_pairs","removed_terminal_visits")
PATTERN=re.compile(r"D101_T3B_FIRST_W2 width=(\d+) fused=(true|false)((?: t3b_first_w2_[a-z_]+=\d+)+)")


def read(p):
    return json.loads(p.read_bytes())


def save(p,data):
    p.write_text(json.dumps(data,indent=2)+"\n")


def counts(row):
    return tuple(row[k] for k in FIELDS[:-2])


def scan(path,expect,blocks):
    sides={side:[] for side in ("prove","verify","refusal")}
    side="prove"
    for line in path.read_text().splitlines():
        if "D101-T3B-INTACT-VERIFY-BEGIN" in line:
            assert side=="prove"
            side="verify"
        if "D101-HONEST|accepted" in line:
            assert side=="verify"
            side="refusal"
        if "D101_T3B_FIRST_W2" not in line:
            continue
        marker=PATTERN.search(line)
        assert marker and marker[2]==("true" if expect else "false")
        width=int(marker[1])
        data={k.removeprefix("t3b_first_w2_"):int(v) for k,v in (s.split("=") for s in marker[3].split())}
        assert set(data)==set(FIELDS) and width==1<<20
        assert data["term_tile_intersections"]>=data["terms"]>0
        assert data["tensor_leaves"]==2*data["full_sibling_pairs"]+data["clipped_terminal_singletons"]
        assert data["full_sibling_pairs"]>0
        assert data["observed_fused_pairs"]==(data["full_sibling_pairs"] if expect else 0)
        assert data["removed_terminal_visits"]==2*data["observed_fused_pairs"]
        sides[side].append(data)
    assert side=="refusal" and len(sides["prove"])==len(sides["verify"])==blocks
    assert blocks or not sides["refusal"]
    assert Counter(map(counts,sides["prove"]))==Counter(map(counts,sides["verify"]))
    return sides


def caller_geometry(path):
    raw=path.read_text()
    caller=re.compile(r"D101-AH-GEOMETRY base=(\d+) extra=(\d+) prefix=(\d+) physical=(\d+) width=(\d+) depth=(\d+) pads=(\d+)")
    marker = "D101-T3B-INTACT-VERIFY-BEGIN"
    assert raw.count(marker) == 1 and raw.count("D101-HONEST|accepted") == 1
    before, after = raw.split(marker)
    assert "D101-HONEST|accepted" in after
    cases=Counter(tuple(map(int,m.groups())) for m in caller.finditer(before))
    assert sum(cases.values()) == before.count("D101-AH-GEOMETRY")
    geometry=[dict(base_rows=k[0],extra_rows=k[1],extra_prefix=k[2],physical_rows=k[3],width=k[4],
                   code_log=k[5],pads_per_row=k[6],calls=n) for k,n in sorted(cases.items())]
    return geometry


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("build","compute"))
    p.add_argument("work",type=Path)
    args=p.parse_args()
    w=args.work.resolve()
    helpers=Path.cwd()/"results/zk60_astra_d101_20261202/reproduce"
    for name in ("parity-parent","census-parent","parity-candidate","census-candidate"):
        root=w/name
        output=root/"positive-controls"
        gate=output/(args.action+".guard.json")
        if not gate.exists() or read(gate)["exit"]!=0:
            subprocess.run([sys.executable,"-B",helpers/"positive_controls.py",args.action,root],check=True)
        g=read(gate)
        assert g["exit"]==0 and not any(g.get(k) for k in ("guard_killed","refused","guard_error","gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))
        if name == "census-parent" and args.action == "compute":
            geometry_file = w / "evidence/PARENT_GEOMETRY.json"
            subprocess.run([sys.executable, "-B", Path(__file__).with_name("read_geometry.py"), root, geometry_file], check=True)
        print(args.action,name,g["run_id"],flush=True)
    if args.action=="build":
        return
    out=w/"evidence";out.mkdir(exist_ok=True)
    for left,right,n in (("parity-parent","parity-candidate","PARITY"),("parity-parent","census-parent","PARENT_CENSUS_PARITY"),
                         ("parity-candidate","census-candidate","CANDIDATE_CENSUS_PARITY")):
        subprocess.run([sys.executable,"-B",helpers/"check_controls.py",w/left,w/right,out/(n+".json")],check=True)
    data={}
    for variant in ("parent","candidate"):
        root=w/("census-"+variant)/"positive-controls"
        inventory=read(root/"ordered-frames.json")
        data[variant]={}
        for profile,(selector,blocks) in CASES.items():
            r=inventory[profile]
            matches=[p for p in root.glob(selector+"-*/native.log") if hashlib.sha256(p.read_bytes()).hexdigest()==r["native_log_sha256"]]
            path,=matches
            geometry=None
            if variant=="parent":
                geometry=caller_geometry(path)
            rows=scan(path,variant=="candidate",blocks)
            summary={side:dict(calls=len(measures),**{k:sum(v[k] for v in measures) for k in FIELDS})
                     for side,measures in rows.items()}
            data[variant][profile]=dict(rows=rows,totals=summary,baseline_metal_geometry=geometry,native_log_sha256=r["native_log_sha256"],binary_sha256=r["binary_sha256"])
    for profile in CASES:
        for side in ("prove","verify","refusal"):
            rows=[data[v][profile]["rows"][side] for v in ("parent","candidate")]
            assert Counter(map(counts,rows[0]))==Counter(map(counts,rows[1])),(profile,side)
    save(out/"CENSUS.json",data)
    for profile in CASES:
        print(profile,data["candidate"][profile]["totals"]["prove"],flush=True)

if __name__=="__main__":
    main()
