#!/usr/bin/env python3
"""Replay actual190 continuously from derived header, with no checkpoint seeding."""
import copy
import datetime
import hashlib
import json
from pathlib import Path
import resource
import time

from d78_blake3_primitive184 import Blake3Primitive
from d78_token_bindings198 import load_token_capture
from d78_public_transcript186 import Batch,digest_bytes
from d78_public_pcs193 import Geometry
from d78_mask_functionals203 import derive_functionals
from d78_capture_chain205 import replay_observed_run
from probe_actual_programs204 import HERE,PROFILE,BLOCK,SOURCE_SHA,BLOCK_GEOMETRY,KINDS,check


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(envelope):
    stages=envelope.stages;plans=[];functionals=[]
    for k,stage in enumerate(stages):
        args=stage["arguments"]
        if k==0:
            geometry=[(8,1,3),(12,1,4),(12,1,4),(12,1,2)];kinds=["Standalone"]*4
            draws=[8,16,15,0];batches={};stage_geometry=(12,10,14)
            names=[("A-in",Geometry(12,4,256,256,10,"Coefficients"),digest_bytes(stage["a_root"])),
                   ("H-in",Geometry(12,4,256,256,14,"Coefficients"),digest_bytes(stage["h_root"])),
                   ("E-token-in",Geometry(8,8,256,256,6,"Coefficients"),digest_bytes(envelope.run["token_io"]["input_root"]))]
        elif k<3:
            geometry=BLOCK_GEOMETRY;kinds=KINDS
            draws=[5,5,13,16,10,15,9,9,14,15,14,15,10,14,84,21,20,24,48,0]
            batches={14:Batch((14,17,21,22),14,1,5),15:Batch((15,),15,1,4)};stage_geometry=(14,358,244)
            names=[("A",Geometry(14,2,280,280,358,"Coefficients"),digest_bytes(stage["a_root"])),
                   ("H",Geometry(14,2,280,280,244,"Coefficients"),digest_bytes(stage["h_root"])),
                   ("Input",Geometry(14,2,280,280,7,"Coefficients"),digest_bytes(stages[k-1]["boundary_committed"]["root"]))]
        else:
            geometry=[(9,1,2),(12,1,4),(1,1,3),(12,1,4),(9,1,2),(12,1,5),(12,1,5),(12,1,4),(12,1,3),(12,1,2),(8,1,3)]
            kinds=["Standalone","Private","Host","Standalone","Private","Standalone","Host",*(["Standalone"]*4)]
            draws=[9,0,7,14,12,23,19,3,15,0,8];batches={};stage_geometry=(12,121,50)
            names=[("A-out",Geometry(12,4,256,256,121,"Coefficients"),digest_bytes(stage["a_root"])),
                   ("H-out",Geometry(12,4,256,256,50,"Coefficients"),digest_bytes(stage["h_root"])),
                   ("B-out",Geometry(14,2,280,280,7,"Coefficients"),digest_bytes(stages[2]["boundary_committed"]["root"])),
                   ("E-token-out",Geometry(8,8,256,256,6,"Coefficients"),digest_bytes(envelope.run["token_io"]["output_root"]))]
        polys=[check(a,envelope.arrays)if k in (1,2)else a["terminal_polynomial"]for a in args]
        fs=derive_functionals(args,geometry=geometry,kinds=kinds,hosts=[a["hosted"]for a in args],terminal_polynomials=polys)
        plans.append({"geometry":geometry,"draws":draws,"batches":batches,"stage_geometry":stage_geometry,"roles":names});functionals.append(fs)
    return plans,functionals


def main():
    started=time.monotonic()
    with Blake3Primitive()as primitive:
        envelope,rule,tr,_=load_token_capture(HERE/"D78_SAVED_TOKEN_11090/capture",primitive,source_manifest=HERE/"SOURCE-d78-188.json",
            source_sha256=SOURCE_SHA,profile=PROFILE,blocks=2,trusted_block_profile=BLOCK)
        plans,fs=prepare(envelope)
        initial=tr.clone()
        result=replay_observed_run(envelope,tr,keys=rule.keys,stage_plans=plans,stage_functionals=fs,progress=lambda p:print(json.dumps(p),flush=True))
        # Full-run atomicity on a late change; the last tag must not advance the
        # caller's transcript even after all four M openings have passed.
        original=envelope.stages[-1]["end_tag"]
        envelope.stages[-1]["end_tag"]=copy.copy(original);envelope.stages[-1]["end_tag"][0]^=1
        try:replay_observed_run(envelope,initial,keys=rule.keys,stage_plans=plans,stage_functionals=fs)
        except ValueError as error:
            assert "stage end position tag"in str(error),error
            assert initial.counter==0 and initial.state.hex()==envelope.public_statement["binding"]
        else:raise AssertionError("late changed end tag accepted")
        envelope.stages[-1]["end_tag"]=original
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss+resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert peak<1536*1024*1024
    files=[Path(__file__),HERE/"d78_capture_chain205.py",HERE/"d78_mask_functionals203.py",HERE/"d78_public_mask201.py",HERE/"d78_public_pcs193.py",HERE/"d78_public_transcript186.py",HERE/"D78_ACTUAL_PROGRAM_FUNCTIONAL_FALSIFIERS_204.json",HERE/"D78_PUBLIC_MASK_FALSIFIERS_202.json",HERE/"SOURCE-d78-188.json",HERE/"D78_SAVED_TOKEN_11090/capture/manifest.json"]
    report={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"actual_native_capture":190,**result,
        "initial_counter":0,"terminal_counter":tr.counter,"terminal_state":tr.state.hex(),"late_tag_atomic_refusal":True,"host_requests":0,
        "wall_seconds":time.monotonic()-started,"combined_parent_child_peak_rss_upper_bound_bytes":peak,
        "scope":"Continuous actual190 capture FS chain from independentlyderivedheadercounter0: all55slots/definitiondraws/B2descriptors/sumchecks/terminals,4completeMopenings(allMerkle+polynomialchecks),13PCStranscriptsegments/derivedgroupkeys/lambdas/proximitychallenges/clearabsorbs/indices,and8positiontags. No checkpoint seeds state/counter. PCS equations/columns notcheckedhere; claims/hostcoefficients/definitionprovenance/INOUTpolynomials remainconditional. Fixture-specific geometry/counts;notgeneralD78gate orprivacyadmission.",
        "pins":{str(p.relative_to(HERE)):sha(p)for p in files}}
    with(HERE/"D78_ACTUAL_CONDITIONAL_CHAIN_206.json").open("x")as f:json.dump(report,f,indent=2);f.write("\n")
    print(json.dumps({k:report[k]for k in ["status","slots","mask_openings","pcs_fs_openings","terminal_counter","late_tag_atomic_refusal","wall_seconds","combined_parent_child_peak_rss_upper_bound_bytes"]}))


if __name__=="__main__":main()
