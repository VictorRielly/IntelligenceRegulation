"""Typed token/model calibration, public-statement and header binding replay.

Consumes the strict197 envelope; does not admit full run proofs or privacy.
Endpoint-spec, schedule, definition, joint PCS/M and rank checks remain.
"""
import hashlib
import math
from pathlib import Path

from d78_capture_envelope197 import load_capture, read_regular, sha, need, digest, MAX_RECEIPT
from d78_public_transcript186 import HashRule, Transcript, digest_bytes, word
from d78_capture_program159 import P

REGISTERED = {
    "hashline-zk-mr1/private-token-io-run-rung-lh-t32-w16r3-dev/1": {
        "block_profile":"hashline-zk-mr1/private-block-rung-lh-t32-w16r3-d/1",
        "tokens":32,"width":384,"hidden":768,"q_heads":16,"kv_heads":8,"head_dim":64,
    },
    "hashline-zk-mr1/private-token-io-run-llama-3-8b-t128-lh-w16r3/1": {
        "block_profile":"hashline-zk-mr1/private-block-llama-3-8b-t128-lh-w16r3/1",
        "tokens":128,"width":4096,"hidden":14336,"q_heads":32,"kv_heads":8,"head_dim":128,
    },
}
TIER={"name":"mvp-95-whole-run (D27)","opened_cols":256,"stage_log_n":12,
      "stage_inv_rate":4,"ep_log_n":8,"ep_inv_rate":8}
TAIL=" (the tier's name refers to the D27 named workload, Llama-3-8B T512; the binding figure is the run statement's derived whole-run figure)"


def bounded(value,low,high,label):
    need(type(value)is int and low<=value<=high,label)
    return value


def token_description(run,*,trusted_profile,trusted_block_profile):
    need(trusted_profile in REGISTERED,"registered D78 token profile")
    expected=REGISTERED[trusted_profile]
    need(expected["block_profile"]==trusted_block_profile,"trusted token/block profile pair")
    need(run["profile"]==trusted_profile and run["block_profile"]==trusted_block_profile,"token/block identity")
    sh,tp=run["shape"],run["token_io"]
    need(sh["profile"]==trusted_block_profile,"block shape profile")
    for key in ["tokens","width","hidden","q_heads","kv_heads","head_dim"]:
        need(type(sh[key])is int and sh[key]==expected[key],"registered block geometry "+key)
    need(tp["run_profile"]==trusted_profile and tp["mode"]=="i","token profile/mode")
    need(tp["tier"]==TIER and all(type(tp["tier"][k])is int for k in TIER if k!="name"),"registered token tier")
    v=bounded(tp["V"],2,1 << 17,"vocabulary class")
    vpad=1 << (v-1).bit_length()
    need(type(tp["V_pad"])is int and tp["V_pad"]==vpad,"vocabulary padding")
    d=bounded(tp["d"],1,1 << 20,"model width")
    need(d==sh["width"] and tp["T"]==sh["tokens"] and type(tp["T"])is int,"token/model geometry")
    dpad=1 << (d-1).bit_length()
    need(type(tp["d_pad"])is int and tp["d_pad"]==sh["d_pad"]==dpad,"model padding")
    need(type(tp["t_pad"])is int and tp["t_pad"]==sh["t_pad"]==sh["tokens"],"token padding")
    bos=bounded(tp["bos"],0,v-1,"BOS class")
    norm=tp["final_norm"]
    need(set(norm)=={"g0","cn","tn","ceps"},"final norm fields")
    g0=bounded(norm["g0"],1,127,"final norm gain")
    cn=bounded(norm["cn"],1,1 << 20,"final norm multiplier")
    tn=bounded(norm["tn"],1,16,"final norm shift")
    ceps=bounded(norm["ceps"],1,1 << 40,"final norm epsilon")
    dmax=math.isqrt(ceps+d*32768*32768)
    need(2*dmax<1 << 24,"isqrt limb class")
    wrho=tn+1+dmax.bit_length()
    need(wrho==32,"final norm remainder width")
    need(type(tp["mult_bits"])is int and tp["mult_bits"]==12,"head multiplier class")
    top=((2*d*127*127*(1 << 12)) << (vpad.bit_length()-1))+v-1
    window=top.bit_length();limbs=(window+7)//8
    need(type(tp["window_bits"])is int and tp["window_bits"]==window,"keyed window derivation")
    need(type(tp["limbs"])is int and tp["limbs"]==limbs,"keyed limb derivation")
    need((1 << (8*limbs))+(1 << window)<P,"keyed identity no-wrap class")
    need(tp["variant"] in ["public-row","P-selector-sealed-in-input","F-selector-sealed-in-output"],"selector variant")
    embedding=digest_bytes(tp["embedding_digest"]).hex()
    head=digest_bytes(tp["head_digest"]).hex()
    tier=(f"tier {TIER['name']}: Q=256 stage-row 2^12 rate 1/4 "
          "token-endpoint-row 2^8 rate 1/8 lookup-field F_p^2")
    return (f"token-io: V={v} V_pad={vpad} d={d} d_pad={dpad} T={tp['T']} BOS={bos} "
            f"final-norm g0={g0} cn={cn} tn={tn} ceps={ceps} wrho={wrho} dmax={dmax} "
            f"head-words=[-127,127] head-multipliers=[1,2^12] keyed-window={window} byte-limbs={limbs} "
            f"no-pin embedding={embedding} head={head} variant={tp['variant']} mode=next-token {tier}{TAIL}")


def check_token_binding(run,public,primitive,*,trusted_profile,trusted_block_profile):
    description=token_description(run,trusted_profile=trusted_profile,trusted_block_profile=trusted_block_profile)
    need(run["parameter_line"]==public["parameter_line"] and ("/"+description+"/") in run["parameter_line"],"typed token parameter text")
    encoded=description.encode()
    token_digest=primitive.hash(b"hashline/token-io/profile/v1"+word(len(encoded))+encoded)
    model=bytes.fromhex(digest(public["model_identity"]))
    calibration=primitive.hash(b"hashline/token-io-calibration/v1"+model+token_digest)
    need(digest_bytes(run["calibration"])==calibration,"composed model/token calibration")
    blocks=bounded(run["blocks"],1,32,"block count")
    need(len(run["block_digests"])==blocks==len(public["block_digests"]),"block digest census")
    block_digests=[digest_bytes(v)for v in run["block_digests"]]
    need([v.hex()for v in block_digests]==public["block_digests"],"public block identities")
    tp=run["token_io"]
    statement=primitive.hash(b"hashline/token-io-run-blocks/v1"+b"".join(block_digests)+digest_bytes(tp["embedding_digest"])+digest_bytes(tp["head_digest"]))
    need(digest_bytes(run["public_statement_digest"])==statement,"derived public statement")
    input_root=digest_bytes(tp["input_root"]);output_root=digest_bytes(tp["output_root"])
    need(input_root.hex()==public["input_root"] and output_root.hex()==public["output_root"],"public endpoint roots")
    policy=(b"token-io-expected/v1"+digest_bytes(tp["input_endpoint"]["statement_digest"])+input_root
            +digest_bytes(tp["output_endpoint"]["statement_digest"])+output_root)
    need(type(run["expected_policy"])is list and all(type(v)is int and 0<=v<=255 for v in run["expected_policy"]),"expected policy bytes")
    need(bytes(run["expected_policy"])==policy and hashlib.sha256(policy).hexdigest()==run["expected_policy_sha256"],"expected endpoint policy binding")
    sh=run["shape"]
    shape_words=[blocks,sh["tokens"],sh["width"],sh["hidden"],sh["q_heads"],sh["kv_heads"],sh["head_dim"],tp["V"]]
    need(run["run_shape_words"]==shape_words and all(type(v)is int for v in run["run_shape_words"]),"run header shape words")
    rule=HashRule(primitive,trusted_block_profile);rule.check_capture(run["hash_tag"])
    need(run["transcript_domain"]==trusted_profile and bytes(run["transcript_domain_bytes"])==trusted_profile.encode(),"trusted transcript domain")
    tr=Transcript(primitive,trusted_profile.encode(),key=rule.keys["transcript"])
    tr.absorb(b"run-shape",b"".join(word(v)for v in shape_words))
    tr.absorb(b"expected-IO",policy)
    tr.absorb(b"public-statement",statement)
    tr.absorb(b"parameters",run["parameter_line"].encode())
    tr.absorb(b"calibration",calibration)
    tr.absorb(b"schedule",digest_bytes(run["schedule_digest"]))
    need(tr.state==digest_bytes(run["run_binding"]) and tr.state.hex()==public["binding"],"independent run header binding")
    return rule,tr,{"token_profile_digest":token_digest.hex(),"composed_calibration_digest":calibration.hex(),
                    "public_statement_digest":statement.hex(),"run_binding":tr.state.hex(),
                    "typed_registered_token_profile":True,"independent_header_binding":True}


def load_token_capture(directory,primitive,*,source_manifest,source_sha256,profile,blocks,trusted_block_profile):
    envelope=load_capture(directory,source_manifest=source_manifest,source_sha256=source_sha256,profile=profile,blocks=blocks)
    rule,tr,bindings=check_token_binding(envelope.run,envelope.public_statement,primitive,trusted_profile=profile,trusted_block_profile=trusted_block_profile)
    for k,stage in enumerate(envelope.stages):
        raw=read_regular(Path(directory).parent,f"segment_{k:03}.bin",MAX_RECEIPT)
        need(len(raw)==stage["segment_bytes"] and sha(raw)==stage["segment_sha256"],"receipt changed after envelope authentication")
        need(primitive.hash(raw).hex()==envelope.public_statement["segment_blake3"][k],"public saved receipt BLAKE3")
    report=envelope.report()
    report.update(status="ACTUAL_CAPTURE_ENVELOPE_TOKEN_CALIBRATION_AND_HEADER_ONLY",receipt_blake3_checked=True,
                  independently_derived_domain_keys=4,**bindings)
    report["pending"].remove("BLAKE3 saved-statement hashes")
    report["pending"].remove("typed token calibration/model composition")
    report["pending"].append("independent endpoint-spec and full schedule derivation")
    return envelope,rule,tr,report
