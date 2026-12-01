#!/usr/bin/env python3
"""Authenticate actual190 token folds from its pinned public synthetic recipe."""
import copy
import datetime
import hashlib
import json
from pathlib import Path
import resource
import time

from d78_blake3_primitive184 import Blake3Primitive
from d78_token_bindings198 import load_token_capture
from d78_token_model_tables220 import check_public_model_tables
from probe_actual_programs204 import HERE,PROFILE,BLOCK,SOURCE_SHA


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def public_fixture_words():
    # Exact public recipe of188 token_io/tests.rs::fx_d78_rung. This is
    # explicitly not an exporter, trained checkpoint or a private input.
    v,d,tokens=300,384,32
    embedding=[0]*(v*d)
    for t in range(tokens):
        for i in range(d):embedding[(t+1)*d+i]=(((t*d+i)*37+11)%201)-100
    head=[1 if (i*17+i//d)%3==0 else -1 for i in range(v*d)]
    return embedding,head,[1]*v


def main():
    started=time.monotonic();negative=0
    with Blake3Primitive()as primitive:
        envelope,_,_,_=load_token_capture(HERE/"D78_SAVED_TOKEN_11090/capture",primitive,source_manifest=HERE/"SOURCE-d78-188.json",
            source_sha256=SOURCE_SHA,profile=PROFILE,blocks=2,trusted_block_profile=BLOCK)
        embedding,head,multipliers=public_fixture_words()
        assert envelope.run["token_io"]["V"]==300 and envelope.run["token_io"]["d"]==384 and envelope.run["token_io"]["T"]==32
        result=check_public_model_tables(envelope,primitive,embedding=embedding,head=head,multipliers=multipliers)
        for choice in ("embedding","head","multiplier","embedding_point","head_point","embedding_class","head_class","multiplier_class"):
            emb=embedding.copy();hd=head.copy();mult=multipliers.copy()
            original_stages=envelope.stages
            if choice=="embedding":emb[384]+=1
            elif choice=="head":hd[0]=-hd[0]
            elif choice=="multiplier":mult[0]=2
            elif choice=="embedding_class":emb[0]=32768
            elif choice=="head_class":hd[0]=-128
            elif choice=="multiplier_class":mult[0]=0
            else:
                envelope.stages=copy.deepcopy(original_stages)
                if choice=="embedding_point":envelope.stages[0]["r_emb"][0][0]^=1
                else:envelope.stages[3]["arguments"][4]["definition_challenges"][0][0]^=1
            try:check_public_model_tables(envelope,primitive,embedding=emb,head=hd,multipliers=mult)
            except ValueError:negative+=1
            else:raise AssertionError((choice,"changed public model or fold point accepted"))
            finally:envelope.stages=original_stages
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss+resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert peak<1536*1024*1024
    files=[Path(__file__),HERE/"d78_token_model_tables220.py",HERE/"D78_TOKEN_TERMINAL_FALSIFIERS_218.json",HERE/"D78_INTEGRATED_CONDITIONAL_CAPTURE_219.json",HERE/"SOURCE-d78-188.json",HERE/"D78_SAVED_TOKEN_11090/capture/manifest.json",HERE/"source-d78-188/hashline/src/private_block/token_io.rs",HERE/"source-d78-188/hashline/src/private_block/token_io/tests.rs",HERE/"source-d78-188/hashline/src/private_block/token_io/stage_in.rs"]
    report={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),**result,"actual_native_capture":190,
        "public_fixture_recipe":"source188 token_io/tests.rs::fx_d78_rung: V300,d384,T32; fixed public embedding/head/multipliers",
        "alterations_refused":negative,"host_requests":0,"wall_seconds":time.monotonic()-started,"combined_parent_child_peak_rss_upper_bound_bytes":peak,
        "scope":"Independent reconstruction ofboth publicmodeldigests andboth tokenfoldtables fromthepinnedpublicsyntheticnativefixture recipe. No externaltrainedweights,privateinput,proverwitness,ownerentropy ornativeverifier.8alterations coverwords/multipliers/classes/foldpoints. Closes the2tokenmodel-foldtableprovenance obligations of218/219 for thisactualfixture only. Blockmodel/program/private-descriptor/plane-index/generalgeometry/schedule/rank/privacy remainopen. No trained8B orfulladmissionclaim.",
        "pins":{str(p.relative_to(HERE)):sha(p)for p in files}}
    with(HERE/"D78_PUBLIC_TOKEN_MODEL_FALSIFIERS_221.json").open("x")as f:json.dump(report,f,indent=2);f.write("\n")
    print(json.dumps({k:report[k]for k in ["status","public_model_words","model_fold_tables_checked","alterations_refused","wall_seconds","combined_parent_child_peak_rss_upper_bound_bytes"]}))


if __name__=="__main__":main()
