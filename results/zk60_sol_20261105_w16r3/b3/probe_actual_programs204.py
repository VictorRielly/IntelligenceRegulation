#!/usr/bin/env python3
"""Actual190 terminal-program equations and independently reconstructed M list.

This is a component qualification. Definition/public-table provenance and full
Fiat-Shamir/PCS/joint-rank/privacy admission remain the enclosing gate's work.
"""
import copy
import datetime
import hashlib
import json
from pathlib import Path
import resource
import time

from d78_blake3_primitive184 import Blake3Primitive
from d78_token_bindings198 import load_token_capture
from d78_capture_program159 import check_slot_polynomial
from d78_mask_functionals203 import derive_functionals

HERE=Path(__file__).resolve().parent
PROFILE="hashline-zk-mr1/private-token-io-run-rung-lh-t32-w16r3-dev/1"
BLOCK="hashline-zk-mr1/private-block-rung-lh-t32-w16r3-d/1"
SOURCE_SHA="bb3be4194faf65f66a217e2bd5975778566db9c6202a634ddd2c3e9382d0a72f"
KINDS=["Private","Private","Host","Standalone",*(["Private"]*10),*(["Host"]*4),"Standalone","Standalone"]
BLOCK_GEOMETRY=[(14,1,4),(14,1,4),(5,1,3),(14,1,4),(14,1,3),(9,1,2),(9,1,2),(9,1,2),(9,2,3),(8,2,3),(10,1,2),(9,1,2),(9,1,2),(10,1,2),(14,1,5),(15,1,4),(14,1,4),(15,1,5),(14,1,3),(14,1,2)]


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def check(argument,arrays):
    return check_slot_polynomial(argument["program"],argument["tables"],argument["terminals"],argument["rho"],
        logical_first=argument["members"][0],main=argument["main"],extension=argument["extension"],degree=argument["degree"],
        public_values=arrays.public,terminal_polynomial=argument["terminal_polynomial"],sumcheck_final=argument["sumcheck_final"],c=argument["c"],mask_eval=argument["mask_eval"])


def main():
    started=time.monotonic()
    with Blake3Primitive()as primitive:
        envelope,_,_,_=load_token_capture(HERE/"D78_SAVED_TOKEN_11090/capture",primitive,
            source_manifest=HERE/"SOURCE-d78-188.json",source_sha256=SOURCE_SHA,profile=PROFILE,blocks=2,trusted_block_profile=BLOCK)
    evaluated={};programs=public_cells=fanouts=0
    for stage in envelope.stages[1:3]:
        assert stage["stage_kind"]=="BLOCK"
        for s,argument in enumerate(stage["arguments"]):
            assert tuple(argument[k]for k in ("main","extension","degree"))==BLOCK_GEOMETRY[s]
            value=check(argument,envelope.arrays)
            evaluated[stage["stage"],s]=value;programs+=1
            public_cells+=sum(t["len"]for t in argument["tables"]if t["kind"]=="public")
            fanouts+=sum(t["kind"]=="private_fanout"for t in argument["tables"])
    functional_count=0
    for stage in envelope.stages:
        args=stage["arguments"]
        if stage["stage_kind"]=="IN":
            geometry=[(8,1,3),(12,1,4),(12,1,4),(12,1,2)];kinds=["Standalone"]*4
        elif stage["stage_kind"]=="BLOCK":geometry=BLOCK_GEOMETRY;kinds=KINDS
        else:
            geometry=[(9,1,2),(12,1,4),(1,1,3),(12,1,4),(9,1,2),(12,1,5),(12,1,5),(12,1,4),(12,1,3),(12,1,2),(8,1,3)]
            kinds=["Standalone","Private","Host","Standalone","Private","Standalone","Host",*(["Standalone"]*4)]
        # Host coefficients and the fifteen IN/OUT terminal polynomials remain
        # conditional observations until the independent definition gate exists.
        hosts=[a["hosted"]for a in args]
        values=[evaluated.get((stage["stage"],s),a["terminal_polynomial"])for s,a in enumerate(args)]
        expected=derive_functionals(args,geometry=geometry,kinds=kinds,hosts=hosts,terminal_polynomials=values)
        assert expected==stage["mask"]["functionals"],stage["stage"]
        functional_count+=len(expected)
    negative=0
    base=envelope.stages[1]["arguments"][0]
    for choice in ["coefficient","terminal","cfs","public_digest","public_length","unused_terminal","noncanonical"]:
        altered=copy.deepcopy(base)
        if choice=="coefficient":altered["program"]["terms"][0]["coefficient"][0]^=1
        elif choice=="terminal":altered["terminals"][0][0]^=1
        elif choice=="cfs":altered["mask_eval"][0]^=1
        elif choice=="public_digest":altered["tables"][2]["sha256"]="00"*32
        elif choice=="public_length":altered["tables"][2]["len"]-=1
        elif choice=="unused_terminal":altered["terminals"].append([0,0])
        else:altered["c"][0]=0xffffffff00000001
        try:check(altered,envelope.arrays)
        except ValueError:negative+=1
        else:raise AssertionError((choice,"altered terminal program accepted"))
    args=envelope.stages[1]["arguments"];hosts=[a["hosted"]for a in args];values=[evaluated[1,s]for s in range(20)]
    for choice in ["mask_eval","c","rho","scalar","host","kind","geometry"]:
        altered=copy.deepcopy(args)
        if choice=="mask_eval":altered[0]["mask_eval"][0]^=1
        elif choice=="c":altered[0]["c"][0]^=1
        elif choice=="rho":altered[0]["rho"].pop()
        elif choice=="scalar":altered[3]["scalar"][0]^=1
        elif choice=="host":altered[2]["hosted"][0]["coefficient"][0]^=1
        elif choice=="kind":altered[0]["kind"]="Standalone"
        else:altered[0]["main"]-=1
        try:
            got=derive_functionals(altered,geometry=BLOCK_GEOMETRY,kinds=KINDS,hosts=hosts,terminal_polynomials=values)
            if got!=envelope.stages[1]["mask"]["functionals"]:raise ValueError("reconstructed M list differs")
        except ValueError:negative+=1
        else:raise AssertionError((choice,"altered M functional input accepted"))
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss+resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert peak<1536*1024*1024
    files=[Path(__file__),HERE/"d78_mask_functionals203.py",HERE/"d78_capture_program159.py",HERE/"d78_public_mask201.py",HERE/"d78_token_bindings198.py",HERE/"D78_CAPTURE_ENVELOPE_ACTUAL_200.json",HERE/"D78_PUBLIC_MASK_FALSIFIERS_202.json",HERE/"SOURCE-d78-188.json",HERE/"D78_SAVED_TOKEN_11090/capture/manifest.json"]
    report={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"status":"ACTUAL_NATIVE_BLOCK_TERMINAL_PROGRAMS_AND_ORDERED_MASK_FUNCTIONALS_PASS",
        "actual_native_capture":190,"block_terminal_programs_checked":programs,"public_table_cells_evaluated":public_cells,"b3_virtual_factors_checked":fanouts,
        "stage_mask_lists_reconstructed":4,"mask_functionals_reconstructed":functional_count,"alterations_refused":negative,"host_requests":0,
        "wall_seconds":time.monotonic()-started,"combined_parent_child_peak_rss_upper_bound_bytes":peak,
        "scope":"40actualblockprograms: independentGoldilocksFp2/publictableMLE/EqScaled/B3prefixreconstruction/terminal+CFS equations.84Mfunctionals reconstructed in native standalone/eval/deferredhostGamma order for55slots acrossIN/2blocks/OUT. Geometry/kinds areexplicit fixture-specific callerinputs; hostcoefficients,graphs/publictableprovenance and15IN/OUTpolynomials stillconditionalobservations. No fullstageFS/PCS/M/rank/nonlinear/privacy acceptance.",
        "proof_or_privacy_acceptance":False,"pins":{str(p.relative_to(HERE)):sha(p)for p in files}}
    with(HERE/"D78_ACTUAL_PROGRAM_FUNCTIONAL_FALSIFIERS_204.json").open("x")as f:json.dump(report,f,indent=2);f.write("\n")
    print(json.dumps({k:report[k]for k in ["block_terminal_programs_checked","mask_functionals_reconstructed","b3_virtual_factors_checked","alterations_refused","wall_seconds","combined_parent_child_peak_rss_upper_bound_bytes"]}))


if __name__=="__main__":main()
