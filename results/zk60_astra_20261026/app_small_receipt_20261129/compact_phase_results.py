"""Aggregate only public phase names, elapsed times and dispatch counts from a trained /1 run."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from phase_results import COUNTERS, totals

A12=("device_builds","device_tables","host_tables_alongside","mapped_data_views","data_copies",
     "resident_data_hits","deferred_builds","host_declines")


def bucket(kind, name):
    if kind=="slot": return "slots"
    for prefix, tag in (("run: boundary B_k commitment","boundary"), ("run: boundary B_(k-1) opening","boundary"),
                        ("verify boundary","boundary"), ("A: commit (","source_A"), ("H: commit (","source_H"),
                        ("open M (","M"),("verify M (","M"),("M: mask commit (","M"),
                        ("compact: attached tower","tower"),("compact: verify tower","tower"),
                        ("compact: encode tower","tower_wire"),("compact: decode tower","tower_wire"),
                        ("frame:","stage_wire"), ("sink:","stage_wire"), ("frame+sink:","stage_wire")):
        if name.startswith(prefix): return tag
    return "other"


def summary(path, wall, prover):
    stages,edges,device_tables={}, {}, {}
    clocks,phases,details=defaultdict(list),defaultdict(list),defaultdict(list)
    process_cpu=defaultdict(float)
    table_routes=defaultdict(int)
    steps=defaultdict(list)
    workers=defaultdict(Counter)
    for line in path.read_text().splitlines():
        if line.startswith("ASTRA-PHASE|"):
            _,kind,name,s,*counts=line.split("|")
            assert len(counts)==len(COUNTERS)
            row=(float(s),*map(int,counts))
            if kind in ("stage","edge"):
                dest=stages if kind=="stage" else edges
                assert name not in dest
                dest[name]=row
            else:
                assert kind in ("slot","block")
                clocks[kind+"/"+name].append(row)
                phases[bucket(kind,name)].append(row)
        elif line.startswith("B6B-DETAIL|"):
            _,name,s=line.split("|")
            details[name].append(float(s))
        elif line.startswith("PHASE "):
            _,name,ms=line.split()
            details[name].append(float(ms)/1000)
        elif line.startswith("TREE "):
            _,role,*values=line.split()
            for name,ms in zip(("tree","encode","mask_encode","hash_salt_merkle"),values,strict=True):
                details[name+"_"+role].append(float(ms)/1000)
        elif line.startswith("B6B-TABLE|"):
            _,slot,route=line.split("|")
            table_routes[route]+=1
        elif line.startswith("B6B-WORKERS|"):
            _, launch_site, value = line.split("|")
            mask = int(value)
            external, pool = divmod(mask, 1 << 63)
            assert external in (0, 1) and pool < 1 << 8
            counts = workers[launch_site]
            counts["launches"] += 1
            counts["with_external_caller"] += external
            counts[f"with_{pool.bit_count()}_pool_workers"] += 1
        elif line.startswith("B6B-A12|"):
            _,name,data=line.split("|")
            device_tables[name]=json.loads(data)
        elif line.startswith("B6B-CPU|"):
            _,kind,name,cpu=line.split("|")
            process_cpu[bucket(kind,name)] += float(cpu)
        elif line.startswith("PB-SLOTSTEP slot "):
            fields=line.split("|")
            steps[fields[1].strip()].append(float(fields[2].split()[0]))
    assert set(stages)=={str(i) for i in range(28)}
    expected_edges={"boundary_commit","boundary_open"} if prover else {"boundary_open"}
    assert set(edges)==expected_edges
    assert len(phases["slots"])==26*23
    assert len(phases["tower"])==len(phases["tower_wire"])==26
    assert len(phases["boundary"])==(52 if prover else 26)
    if prover:
        for k in ("source_A","source_H"):assert len(phases[k])==26
        assert set(device_tables)==set(stages)
        for role in ("A","H","W2","W3","W4","BaseMask"):
            assert len(details["tree_"+role])==26
        for name in ("first","w2_batch","second","w3_batch","third","w4_batch","base"):
            assert len(details[name])==26
    else:
        for name in ("verify_first_replay","verify_w2_batch","verify_w3_replay","verify_w4_replay","verify_base"):
            assert len(details[name])==26
    endpoints=stages["0"][0]+stages["27"][0]-sum(v[0] for v in edges.values())
    inner_boundary=sum(v[0] for v in phases["boundary"])
    core=sum(stages[str(i)][0] for i in range(1,27))-inner_boundary
    outside=wall-sum(r[0] for r in stages.values())
    assert outside>=-0.001 and endpoints>=0
    active=sum(sum(v[0] for v in rows) for k,rows in phases.items() if k not in ("boundary","other"))
    phases["boundary"]+=list(edges.values())
    groups={k:dict(totals(v),process_cpu_seconds=process_cpu[k]) for k,v in phases.items()}
    # The unmarked remainder is part of the cores' wall time (including clock/printing overhead).
    groups["other"]["seconds_including_unmarked"]=core-active
    endpoints_devices={k:v for k,v in totals([stages["0"],stages["27"]]).items() if k in COUNTERS}
    for v in edges.values():
        for i,k in enumerate(COUNTERS):endpoints_devices[k]-=v[i+1]
    a12={}
    if device_tables:
        block_values=[a-b for a,b in zip(device_tables["26"],device_tables["0"],strict=True)]
        a12={"trained_blocks":dict(zip(A12,block_values,strict=True)),
             "all_stages":dict(zip(A12,device_tables["27"],strict=True))}
    return dict(native_seconds=wall,endpoint_seconds=endpoints,endpoint_device_counters=endpoints_devices,
                boundary_seconds=groups["boundary"]["seconds"],block_core_seconds=core,
                outside_stages_seconds=outside,groups=groups,stage_counters=totals(stages.values()),a12=a12,
                direct_slot_table_routes=dict(table_routes),
                subphases={k:{"seconds":sum(v),"intervals":len(v)} for k,v in sorted(details.items())},
                slot_steps={k:{"seconds":sum(v),"intervals":len(v)} for k,v in sorted(steps.items())},
                original_block_marks={k:totals(v) for k,v in sorted(clocks.items())},
                **({"kernel_workers": dict(sorted(workers.items()))} if workers else {}))


def results(root):
    def read(name): return json.loads((root/name).read_bytes())
    prove,verify=read("prove.log"),read("verify.log")
    census=read("profile-census.json")
    assert prove["receipt_bytes"]==census["proof_bytes"] and verify["trained_statement_identity"]==census["trained_identity"]
    assert prove["segments"] == len(census["segment_bytes"]) == len(census["segment_sha256"]) == 28
    assert sum(census["segment_bytes"]) == sum(census["components"].values()) == census["proof_bytes"]
    assert prove["whole_run_floor_bits"] == verify["whole_run_floor_bits"] == census["floor_bits"]
    assert prove["verdict"] == verify["verdict"] == census["verdict"]
    assert prove["policy"] == verify["policy"] == census["policy"]
    guards={}
    for n in ("prover-build","guest-build","prove","verify"):
        g=read(n+".guard.json")
        assert g["exit"]==0 and g["guard_killed"] is None
        guards[n]={k:g[k] for k in ("run_id","ts_end","child_wall_seconds","peak_rss_gib","peak_vram_mib")}
    return dict(source=read("source.json"),guards=guards,settings=prove["settings"],receipt=census,
                proof_bytes=census["proof_bytes"],floor_bits=census["floor_bits"],verdict=census["verdict"],
                prover_sha256=prove["binary_sha256"],guest_sha256=verify["binary_sha256"],native_prover_total=prove["total_seconds"],
                prove=summary(root/"b6b-request/prove.native.log",prove["prove_seconds"],True),
                verify=summary(root/"b6b-request/verify.native.log",verify["verify_seconds"],False))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work",type=Path)
    print(json.dumps(results(parser.parse_args().work),indent=2))
