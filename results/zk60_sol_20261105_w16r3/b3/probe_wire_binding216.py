#!/usr/bin/env python3
"""Check all33.6MB actual190 receipt bytes plus targeted wire/capture attacks."""
import copy
import datetime
import hashlib
import json
from pathlib import Path
import resource
import struct
import time

from d78_blake3_primitive184 import Blake3Primitive
from d78_token_bindings198 import load_token_capture
from d78_capture_envelope197 import read_regular
from d78_wire_binding215 import WirePlan,compare_stage_wire,MAX_SEGMENT
from probe_actual_chain206 import prepare
from probe_actual_programs204 import HERE,PROFILE,BLOCK,SOURCE_SHA


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def plans_for(envelope):
    chain,_=prepare(envelope)
    counts=[(2,3,2,1),(1,1,22,3,2,1,1,1,2,2,1,1,1,1,49,10,10,12,64,1),
            (1,1,22,3,2,1,1,1,2,2,1,1,1,1,49,10,10,12,64,1),(2,1,11,2,1,19,12,8,2,1,2)]
    groups=[(3,4,1),(33,8,2),(33,8,2),(18,6,2,1)]
    magic=(b"HLPTKIN1",b"HLPRUNS1",b"HLPRUNS1",b"HLPTKOT1")
    return [WirePlan(magic[k],4,k,k<3,tuple((*g,terms)for g,terms in zip(plan["geometry"],counts[k])),
        tuple((name,geometry,count)for (name,geometry,_),count in zip(plan["roles"],groups[k])))for k,plan in enumerate(chain)]


def main():
    started=time.monotonic();root=HERE/"D78_SAVED_TOKEN_11090"
    with Blake3Primitive()as primitive:
        envelope,_,_,_=load_token_capture(root/"capture",primitive,source_manifest=HERE/"SOURCE-d78-188.json",
            source_sha256=SOURCE_SHA,profile=PROFILE,blocks=2,trusted_block_profile=BLOCK)
    plans=plans_for(envelope);positive=[];negative=0;categories=[]
    for k,(stage,plan)in enumerate(zip(envelope.stages,plans)):
        raw=read_regular(root,f"segment_{k:03}.bin",MAX_SEGMENT)
        result=compare_stage_wire(raw,stage,binding=bytes(envelope.run["run_binding"]),plan=plan,arrays=envelope.arrays)
        positive.append(result)
        for category,span in result["first_spans"].items():
            altered=bytearray(raw);altered[span["offset"]]^=1
            try:compare_stage_wire(altered,stage,binding=bytes(envelope.run["run_binding"]),plan=plan,arrays=envelope.arrays)
            except ValueError:negative+=1;categories.append([k,category])
            else:raise AssertionError((k,category,"changed serialized value accepted"))
        for changed in (raw[:-1],raw+b"\x00"):
            try:compare_stage_wire(changed,stage,binding=bytes(envelope.run["run_binding"]),plan=plan,arrays=envelope.arrays)
            except ValueError:negative+=1
            else:raise AssertionError("changed serialized length accepted")
        # Both raw and observation carry the same noncanonical scalar: fail on
        # field grammar rather than a mere byte mismatch.
        altered=bytearray(raw);changed_stage=copy.deepcopy(stage)
        offset=result["first_spans"]["slot.scalar"]["offset"]
        struct.pack_into("<Q",altered,offset,0xffffffff00000001)
        changed_stage["arguments"][0]["scalar"][0]=0xffffffff00000001
        try:compare_stage_wire(altered,changed_stage,binding=bytes(envelope.run["run_binding"]),plan=plan,arrays=envelope.arrays)
        except ValueError:negative+=1
        else:raise AssertionError("coherent noncanonical wire scalar accepted")
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss+resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert peak<1536*1024*1024
    files=[Path(__file__),HERE/"d78_wire_binding215.py",HERE/"probe_actual_chain206.py",HERE/"D78_ACTUAL_CONDITIONAL_OPENINGS_209.json",HERE/"D78_ENDPOINT_INTEGER_FALSIFIERS_214.json",HERE/"SOURCE-d78-188.json",root/"capture/manifest.json",*[root/f"segment_{k:03}.bin"for k in range(4)],HERE/"source-d78-188/hashline/src/private_block/wire.rs",HERE/"source-d78-188/hashline/src/private_block/token_io.rs",HERE/"source-d78-188/hashline/src/private_block/token_io/run.rs",HERE/"source-d78-188/zkp-core/src/pcs.rs",HERE/"source-d78-188/hashline/src/zk.rs"]
    report={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"status":"ALL_ACTUAL_SERIALIZED_RECEIPT_VALUES_BOUND_TO_CAPTURE_PASS",
        "actual_native_capture":190,"segments":4,"total_bytes":sum(p["bytes"]for p in positive),"wire_reads":sum(p["reads"]for p in positive),
        "segment_results":positive,"wire_alterations_refused":negative,"changed_value_categories":categories,"host_requests":0,
        "wall_seconds":time.monotonic()-started,"combined_parent_child_peak_rss_upper_bound_bytes":peak,"proof_or_privacy_acceptance":False,
        "scope":"Independent bounded wire reader consumes all4 savednative190segments. Every header,root,scalar,round,terminal,Mq/prox/column/index/salt/path,PCSgroup/prox/column/index/salt/path,andtrailer matches capture. Canonicalfieldwords/exactlength/fixedcallergeometry checked; no framecount controlsallocation. Native layouts stillneedgeneralindependentderivation; definitions/publictables/15INOUTpolynomials/rank/privacy remainopen. Byte provenance plus209 equation checks is not a full gate.",
        "pins":{str(p.relative_to(HERE)):sha(p)for p in files}}
    with(HERE/"D78_WIRE_CAPTURE_BINDING_FALSIFIERS_216.json").open("x")as f:json.dump(report,f,indent=2);f.write("\n")
    print(json.dumps({k:report[k]for k in ["status","segments","total_bytes","wire_reads","wire_alterations_refused","wall_seconds","combined_parent_child_peak_rss_upper_bound_bytes"]}))


if __name__=="__main__":main()
