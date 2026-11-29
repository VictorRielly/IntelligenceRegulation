"""Reconstruct the retained W16B6B verifier's per-attempt floor from its inputs.

The column misses, field terms and lookup counts are evaluated as rational
numbers. The inherited sumcheck constant is the only irrational term and is
bracketed by two integer powers of two for the exact floor comparison. This
reproduces the native allowance and checks its rounding; it is not a proof of
the underlying protocol reductions or of production privacy.
"""

import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import log2
from pathlib import Path
import re
import tarfile

from audit_archive import HERE, KIT, STATEMENT, need, sha
from audit_tower_bound import E, GEOMETRY, inspect as inspect_tower


EXPORT_SHA = "9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a"
EXPORT = Path.home() / "zk60-artifacts/a29-uniform-calibration/export_u1/profile.json"


def pow2(k):
    return 2**k if k >= 0 else Q(1, 2**-k)


def pad(n):
    return pow2((n - 1).bit_length())


def miss_general(k, n, queries):
    return Q(2 * n + k, 3 * n)**queries


def miss_unique(k, n, queries):
    return Q(n - (n - k)//2 - 1, n)**queries


def narrow_limb(bits):
    need(1 <= bits <= 24, "native W16 remainder window")
    return (bits + 15)//16


def inspect(archive, export_path):
    audit = json.loads((HERE / "GUEST_VERIFICATION_AUDIT.json").read_bytes())
    metric = json.loads((HERE / "METRIC_RECHECK.json").read_bytes())
    need(sha(archive) == metric["archive_sha256"], "receipt archive identity")
    with tarfile.open(archive, "r:") as package:
        with package.extractfile(STATEMENT) as item:
            receipt = item.read()
    need(hashlib.sha256(receipt).hexdigest() == audit["files"][STATEMENT]["sha256"], "accepted statement hash")
    statement = json.loads(receipt)
    params = statement["parameter_line"]
    m = re.match(r"T(\d+)/d(\d+)/f(\d+)/H(\d+)/KV(\d+)/dh(\d+)/log_cols(\d+)/inv_rate(\d+)/Q(\d+)/", params)
    need(m, "canonical trained geometry")
    t, d, f, h, kv, dh, core_log, core_rate, core_q = map(int, m.groups())
    need((t, d, f, h, kv, dh, core_log, core_rate, core_q) == (128, 3072, 9216, 32, 8, 128, 14, 2, 280),
         "installed non-division-dictionary T128 W16B6B profile")
    need(statement["T"] == t and statement["run_profile"] == audit["profile"]
         and statement["blocks"] == audit["blocks"] == 26, "26 verified trained blocks")
    need("boundaries-B_in-B_out-and-interior-log_n12-rate8-pad280" in params
         and "Q=256 stage-row 2^12 rate 1/4 token-endpoint-row 2^8 rate 1/8 lookup-field F_p^2" in params
         and "V=131072 V_pad=131072 d=3072 d_pad=4096" in params, "verified boundaries and classifier tier")
    export_bytes = export_path.read_bytes()
    need(hashlib.sha256(export_bytes).hexdigest() == EXPORT_SHA, "pinned installed export calibration")
    export = json.loads(export_bytes)
    cal = export["profile_constants"]
    l = statement["blocks"]

    # shape.rs::{w16_windows, natural_log, lookups_per_position};
    # accuracy_precision.rs LowH24 derives Ao+14, score+12 and down+14.
    ao, down, score, gate, softmax = map(narrow_limb, (
        cal["sh_ao"] + 14, cal["sh_z"] + 14, cal["sh_s"] + 12,
        export["uniform_calibration_derivation"]["uniform"]["gate"], (t - 1).bit_length() + cal["f_e"],
    ))
    extents = dict(L=16*pad(t), D=pad(t)*pad(d), F=pad(t)*pad(f), Q=pad(t)*pad(h)*dh,
                   Kv=pad(t)*kv*dh, S=pad(h)*pad(t)**2)
    domains = {k: max(pow2(core_log), n) for k, n in extents.items()}
    queries = dict(L=2, D=15+ao+down, F=gate+1+1+2+1, Q=6, Kv=6, S=2+score+1+2*softmax)
    block_logup_queries = sum(domains[k]*queries[k] for k in domains) + domains["S"] + domains["F"]
    block_logup_table = 256 + 256 + 4096*4  # byte, exponent, maximum ACT3 groups
    stage_w = 4096
    input_adjusted = max(pad(t), stage_w) + 131072*(3+12) + t*12
    output_adjusted = stage_w*(1+4+2*4) + 3*256 - 1
    block_adjusted = block_logup_queries + 4*block_logup_table - 1
    numerator = l*block_adjusted + input_adjusted + output_adjusted

    block_w = pow2(core_log)
    enc = block_w*core_rate  # also 4096*8 at a boundary
    # Keep every inherited term, including the unused old A/H allowances.
    # These two header figures are budget counts, not physical tower lists.
    inherited_unique = 2*l + (l+1)
    inherited_other = 4 + (l+2) + 1  # stage A/H, M, input token endpoint
    inherited_total = inherited_unique + inherited_other
    need(f"{inherited_total}-openings-column-plus-logup" in params
         and f"with-{inherited_unique}-block-and-boundary-openings" in params, "inherited allowance count in canonical text")
    column = (
        4*miss_general(stage_w+256, stage_w*4, 256)  # IN/OUT A/H
        + (l+2)*miss_general(1024, 4096, 256)       # retained M
        + miss_general(256+256, 256*8, 256)         # token-input endpoint
        + 2*l*miss_unique(block_w+core_q, enc, core_q)  # conservative old A/H
        + (l+1)*miss_unique(stage_w+core_q, enc, core_q)
    )
    logup = Q(numerator, E)
    field = inherited_other * pow2(-113) + inherited_unique * max(pow2(-113), Q(enc+4096, E))

    tower_terms = inspect_tower()
    tower = l * (sum(count*miss_unique(pow2(w)+q, pow2(n), q) for w, n, q, _, count in GEOMETRY)
                 + Q(tower_terms["field_fold_line_numerator"] + tower_terms["field_base_line_numerator"]
                     + tower_terms["native_small_field_allowance"], E))
    need(abs(-log2(float(tower)) - tower_terms["negative_log2_native_tower_allowance_26_blocks"]) < 1e-12,
         "full classifier uses the separately checked exact tower allowance")
    remainder = column + logup + field + tower
    lower = remainder + (l+2)*pow2(-118)
    upper = remainder + (l+2)*pow2(-117)
    reported = statement["whole_run_floor_bits"]
    need(reported == audit["reported_floor_bits"] == 97
         and pow2(-reported-1) < lower < upper < pow2(-reported),
         "exactly the independently accepted whole-bit floor, even with rounded-out sumcheck terms")
    sumcheck = (l+2)*2**-117.2

    def bits(p):
        return -log2(float(p))

    return {
        "profile": statement["run_profile"], "scope": "arithmetic reconstruction of the retained per-attempt allowance only",
        "pinned_export_profile_sha256": EXPORT_SHA, "blocks": l,
        "inherited_opening_allowance_counts": {
            "ordinary": inherited_total, "at_unique_decoding_radius": inherited_unique,
            "retained_ordinary_openings": inherited_total-2*l, "unused_legacy_ah_allowances_kept": 2*l,
        },
        "tower_sampling_relations_per_block": tower_terms["sampling_relations_per_block"],
        "lookup_census": {"padded_domain_extents": domains, "queries_per_position": queries,
                          "block_adjusted_numerator": block_adjusted, "input_adjusted_numerator": input_adjusted,
                          "output_adjusted_numerator": output_adjusted, "classifier_total_numerator": numerator},
        "negative_log2_allowances": {
            "inherited_columns": bits(column), "lookup": bits(logup), "inherited_pcs_field": bits(field),
            "inherited_sumcheck": bits(sumcheck), "towers": bits(tower),
            "all_terms": bits(float(remainder) + sumcheck),
            "all_terms_lower_bound_bits": bits(upper), "all_terms_upper_bound_bits": bits(lower),
        },
        "arithmetic_whole_bit_floor": reported, "agrees_with_independent_cpu_receipt": True,
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", type=Path, default=KIT / "classifier-receipt.tar")
    ap.add_argument("--export-profile", type=Path, default=EXPORT)
    options = ap.parse_args()
    print(json.dumps(inspect(options.archive, options.export_profile), indent=2))
