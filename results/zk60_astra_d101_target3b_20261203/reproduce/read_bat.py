"""Reconcile the archived direct BAT scopes with independent proof readback and native request clocks."""
from collections import defaultdict
import csv
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import sys


def read(p):
    return json.loads(p.read_bytes())


def blocks(path, side, expected):
    by_block=defaultdict(dict)
    with path.open() as f:
        for row in csv.DictReader(f,delimiter="\t"):
            if row["kind"]!="wall" or row["side"]!=side:
                continue
            p=by_block[int(row["ordinal"])]
            phase=row["phase"]
            assert phase not in p
            p[phase]=tuple(int(row[v]) for v in ("calls","inclusive_ns","exclusive_ns"))
    assert len(by_block)==expected,(side,len(by_block),expected)
    chunks=[]
    for n in sorted(by_block):
        p=by_block[n]
        assert sum(x[2] for x in p.values())==p["ah_total"][1]
        assert p["w2_bat_claim_terms"][0]==1 and p["later_bat_claim_terms"][0]>=1
        chunks.append(p)
    return chunks


def summarize(run,profile,variant):
    repo=Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    sys.path[:0]=[str(repo/"results/zk60_astra_d101_20261202/reproduce"),
                  str(repo/"results/zk60_astra_d100_20261202/reproduce/runners")]
    from assemble import admission
    from account import three
    from read_j31 import serial
    from reduce_d101 import receipts_j31,receipts_3b
    gate=admission(run)
    assert gate["guard"]["peak_rss_gib"]<=64 and gate["guard"]["peak_vram_mib"]<=32768
    synthetic=profile=="J31"
    N={"J":26,"J31":32,"W16R2":0}[profile]
    proof=(serial if synthetic else three)(run)
    receipts=(receipts_j31 if synthetic else receipts_3b)(run)
    if synthetic:
        ids=[]
        for mode in ("reference","serial"):
            rows=read(run/(mode+".events.json"))
            digests=[r["receipt_id"] for r in rows if r["event"]=="check_end"]
            assert len(set(digests))==len(digests)==4
            receipts[mode]["verified_inventory_ids"]=digests
            ids.extend(digests)
        assert len(set(ids))==8
    else:
        for mode in ("reference","instrumented"):
            receipts[mode]["statement_sha256"]={side:[r["statement_sha256"] for r in read(run/mode/(side+".json"))]
                                                   for side in ("prove","check")}
    output={}
    for side in ("prove","check"):
        path=run/"serial.w2.tsv" if synthetic else run/"instrumented"/(side+".w2.tsv")
        scopes=blocks(path,"prove" if side=="prove" else "verify",4*N)
        phases={}
        if N:
            for i in range(4):
                rows=scopes[i*N:(i+1)*N]
                phases[i]={}
                for label,key,kind in (("first_w2_wall_s","w2_bat_claim_terms",2),("later_bat_wall_s","later_bat_claim_terms",2),
                                       ("bat_ntt_wall_s","bat_ntt",2),("opening_with_wire_s","ah_total",1)):
                    phases[i][label]=sum(r.get(key,(0,0,0))[kind] for r in rows)/1e9
                assert phases[i]["first_w2_wall_s"]>0 and phases[i]["later_bat_wall_s"]>0
        reps=[]
        for i,native in enumerate(proof[side]["repetitions"],1):
            assert native["accepted"] in (True,"proved","checked") and native["frames"]==(34 if synthetic else 28)
            reps.append(dict(**phases.get(i,{}),request_wall_s=native["wall_s"],request_cpu_core_s=native["process_cpu_s"],
                             complete_gpu_union_s=None if native["invalid_device_intervals"] else native["gpu_busy_s"],
                             missing_device_intervals=native["invalid_device_intervals"],frames=native["frames"],bytes=native["receipt_bytes"]))
        ref=(proof[side]["reference_repetitions"] if synthetic else
             [dict(wall_s=x["wall_s"],cpu_s=x["cpu_s"],bytes=x["receipt_bytes"]) for x in read(run/"reference"/(side+".json"))[1:]])
        output[side]=dict(repetitions=reps,warm_scopes=phases.get(0,{}),blocks_per_request=N,
                          medians={k:median(x[k] for x in reps) for k in reps[0] if k.endswith("_s") and all(x[k] is not None for x in reps)},
                          reference_repetitions=ref,reference_wall_median_s=median(x["wall_s"] for x in ref),
                          subphase_tsv_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    return dict(setting=variant,profile=profile,admission=gate,receipts=receipts,sides=output)
