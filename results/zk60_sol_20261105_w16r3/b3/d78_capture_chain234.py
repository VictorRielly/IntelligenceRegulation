"""Continuous FS replay with caller-derived hosts, claims and stage geometry.

This deliberately returns a conditional diagnostic, not admission. The caller
still owes definition/public-table provenance, derived joint PCS claims and
wire decoding. No captured checkpoint is ever used to set state or counter. Shared hash
primitive: native blake3 1.8.7 worker; Python owns protocol arithmetic.
"""
from d78_capture_program159 import field
from d78_public_transcript186 import require,digest_bytes,fp2_bytes,Batch,replay_slot
from d78_public_pcs193 import Geometry,group_claims,vector_values,verify_opening
from d78_public_mask201 import verify_mask


def position_tag(tr):
    return fp2_bytes(tr.clone().challenges(2))


def absorb_root(tr,label,root,rows,log):
    tr.absorb(label,root);tr.absorb_u64(b"rows",rows);tr.absorb_u64(b"log-cols",log)


def replay_pcs_fs(tr,observed,*,geometry,root,arrays):
    """FS only. Clear-vector equations and sampled columns are not checked here."""
    geometry.validate()
    require(observed["params"]=={"log_cols":geometry.log_cols,"inv_rate":geometry.inv_rate,"num_col_checks":geometry.checks},"PCS FS geometry")
    require(observed["commitment"]=={"root":list(root),"rows":geometry.rows} and observed["q_pad"]==geometry.q_pad,"PCS FS commitment")
    keys,groups,_=group_claims(observed["claims"],geometry)
    require(len(groups)==len(observed["groups"]),"PCS FS grouping")
    twin=tr.clone();twin.check(observed["before"])
    vectors=[]
    for key,members,record in zip(keys,groups,observed["groups"]):
        require(record["members"]==members,"PCS FS members")
        require(record["key"]=={"tail":[list(v)for v in key[0]],"offset":key[1],"len":key[2]},"PCS FS group key")
        require(twin.challenges(len(members))==[field(v)for v in record["lambdas"]],"PCS FS lambdas")
        vectors.append(vector_values(record["vector"],"fp2",geometry.n+geometry.q_pad,arrays))
    proximity=[twin.challenge_fp2()for _ in range(geometry.rows)]
    require(proximity==list(vector_values(observed["proximity_rhos"],"fp2",geometry.rows,arrays)),"PCS FS proximity challenges")
    for vector in vectors:twin.absorb_fp2(b"pcs-vec",vector)
    twin.absorb_fp2(b"pcs-prox",vector_values(observed["proximity_vector"],"fp2",geometry.n+geometry.q_pad,arrays))
    indices=twin.challenge_indices(geometry.checks,geometry.nn)
    require(indices==[c["index"]for c in observed["columns"]],"PCS FS sampled indices")
    twin.check(observed["after"]);tr.replace(twin)


def replay_observed_run(envelope,tr,*,keys,stage_plans,stage_functionals,full_pcs=False,progress=None):
    """Caller plans fix geometry, draw counts, batch descriptors and role roots.

    Host coefficients and PCS claims must be supplied in the caller plan. With
    full_pcs=True the PCS equations/Merkle paths are also checked, conditional
    on those claims; this still is not a full run or privacy gate.
    """
    require(len(stage_plans)==len(envelope.stages)==len(stage_functionals),"observed run stage census")
    run=envelope.run;twin=tr.clone();slots=masks=roles=0;points=[]
    for k,(stage,plan,functionals)in enumerate(zip(envelope.stages,stage_plans,stage_functionals)):
        require(stage["stage"]==k,"observed run stage order")
        twin.check(stage["header"])
        require(digest_bytes(stage["start_tag"])==position_tag(twin),"stage start position tag")
        twin.absorb_u64(b"pb-run-stage",k)
        digest=run["token_io"]["embedding_digest"]if k==0 else run["token_io"]["head_digest"]if k==len(stage_plans)-1 else run["block_digests"][k-1]
        require(stage["block_digest"]==digest,"stage public digest")
        twin.absorb(b"pb-run-block",digest_bytes(digest))
        if k<len(stage_plans)-1:
            boundary=stage["boundary_committed"]
            require(boundary["boundary"]==k and (boundary["rows"],boundary["log_cols"])==plan["boundary_geometry"],"caller-derived boundary geometry")
            absorb_root(twin,b"B",digest_bytes(boundary["root"]),*plan["boundary_geometry"])
        else:require(stage["boundary_committed"]is None,"OUT commits no boundary")
        log,arows,hrows=plan["stage_geometry"]
        require((stage["log_cols"],stage["a_rows"],stage["h_rows"])==(log,arows,hrows),"caller stage geometry")
        absorb_root(twin,b"A",digest_bytes(stage["a_root"]),arows,log)
        twin.absorb(b"M",digest_bytes(stage["mask_root"]))
        logup=twin.challenges(plan["logup_draws"])
        require(logup==[field(v)for v in stage["logup_challenges"]],"stage LogUp challenges")
        require(twin.challenges(plan["embedding_draws"])==[field(v)for v in stage["r_emb"]],"stage embedding point")
        absorb_root(twin,b"H",digest_bytes(stage["h_root"]),hrows,log)
        args=stage["arguments"]
        require(len(args)==len(plan["geometry"])==len(plan["draws"])==len(plan["hosts"]),"caller slot count")
        scalars=[]
        for s,(arg,geometry,draws)in enumerate(zip(args,plan["geometry"],plan["draws"])):
            require(len(arg["definition_challenges"])==draws,"caller definition draw count")
            batch=plan["batches"].get(s)
            if k in (0,len(stage_plans)-1):
                require("batch_weights"not in arg and "batch_point"not in arg,"nonB2 token-stage capture format")
                arg={**arg,"batch_weights":[],"batch_point":[]}
            replay_slot(twin,arg,slot=s,batch=batch,geometry=geometry,hosts=plan["hosts"][s],prior_scalars=scalars)
            scalars.append(field(arg["scalar"]));slots+=1
        specs=tuple((n+e,d)for n,e,d in plan["geometry"])
        verify_mask(twin,stage["mask"],specs=specs,functionals=functionals,root=digest_bytes(stage["mask_root"]),keys=keys,arrays=envelope.arrays)
        masks+=1
        require([r["role"]for r in stage["roles"]]==[r[0]for r in plan["roles"]],"caller opening order")
        for observed,(name,geometry,root)in zip(stage["roles"],plan["roles"]):
            if full_pcs:
                verify_opening(twin,observed,geometry=geometry,claims=plan["claims"][name],root=root,keys=keys,arrays=envelope.arrays)
            else:replay_pcs_fs(twin,observed,geometry=geometry,root=root,arrays=envelope.arrays)
            roles+=1
            if progress:progress({"stage":k,"role":name,"counter":twin.counter,"pcs_equations_checked":full_pcs})
        require(digest_bytes(stage["end_tag"])==position_tag(twin),"stage end position tag")
        points.append({"stage":k,"state":twin.state.hex(),"counter":twin.counter})
    tr.replace(twin)
    return {"status":"CONDITIONAL_OBSERVED_RUN_CHAIN_AND_MASKS_PASS","slots":slots,"mask_openings":masks,"pcs_fs_openings":roles,
            "pcs_equations_and_merkle_checked":full_pcs,"stage_endpoints":points,"proof_or_privacy_acceptance":False,
            "pending":["definition/public-table provenance","independently derived joint PCS claims","independent serialized-wire decoding","endpoint specs/full schedule derivation","nonlinear/rank/privacy gates"]}
