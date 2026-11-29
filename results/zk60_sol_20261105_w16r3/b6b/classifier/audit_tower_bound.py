"""Cross-check the per-block error allowance used by the retained W16B6B build.

This checks the arithmetic, not the underlying reduction. In particular it
uses the reviewed delta/2 line and sampling terms, the native per-attempt
Fiat–Shamir convention and the existing D27 allowances for the ordinary
classifier. It does not assert a whole-run zero-knowledge theorem.
"""

from fractions import Fraction
import json
from math import log2
from pathlib import Path


HERE = Path(__file__).resolve().parent
P = 2**64 - 2**32 + 1
E = P**2
L = 26
GEOMETRY = ((20, 21, 275, 7, 2), (15, 20, 120, 6, 2),
            (10, 15, 120, 6, 2), (11, 16, 120, 0, 1))


def inspect():
    source = (HERE / "block_compact.rs").read_text()
    # Do not silently re-use this census for a changed native plan.
    for line in ("policy(275), 21, 1<<15, policy(120), 20",
                 "width: 1024, policy: policy(120), code_log: 15",
                 "width: 2048, policy: policy(120), code_log: 16",
                 "((7u64<<21) + (6u64<<20) + (6u64<<15))", "((1u64<<16)+4096)"):
        if line not in source:
            raise ValueError("native geometry or allowance changed: " + line)
    line_numerator, columns, stages = 0, Fraction(0), []
    for log_width, depth, q, rounds, lists in GEOMETRY:
        width, n = 2**log_width, 2**depth
        radius = (n - width - q) // 2
        assert radius >= 1
        miss = Fraction(n - radius - 1, n) ** q
        columns += lists * miss
        line_numerator += rounds * n
        stages.append(dict(width=width, domain=n, samples=q, fold_rounds=rounds,
                           distinct_relations=lists, unique_decoding_radius=radius,
                           minus_log2_column_one_relation=-log2(float(miss))))

    # Count each independent BAT weight as an event allowance, which is
    # conservative even if batching is charged as one event per relation.
    source_batch_weights = 111 + 44 + 1
    later_batch_weights = sum(1 + 2 * q for _, _, q, rounds, _ in GEOMETRY if rounds)
    sumcheck_field_allowance = 2 * sum(r[3] for r in GEOMETRY)
    small_field = source_batch_weights + later_batch_weights + sumcheck_field_allowance + 3 + 1 + 1
    base_line = 2**GEOMETRY[-1][1]
    # The two 128-bit words are reduced mod p. Use a point-probability
    # bound that also allows conditioning on a nonzero challenge.
    modulus = 2**128
    max_pt = Fraction((modulus + P - 1) // P, modulus) ** 2
    conditioned = max_pt / (1 - max_pt)
    reviewed_terms = columns + (line_numerator + base_line + small_field) * conditioned
    native_allowance = columns + Fraction(line_numerator + base_line + 4096, E)
    assert reviewed_terms < native_allowance

    receipt = json.loads((HERE / "GUEST_VERIFICATION_AUDIT.json").read_bytes())
    assert receipt["reported_floor_bits"] == 97 and receipt["blocks"] == L
    overlay = (HERE / "overlay.py").read_text()
    assert "super::run::omitted_bound(col.len(), special, special_field, l + 2)" in overlay
    assert "+ if super::super::block_compact::enabled(sh) {l as f64 * super::super::block_compact::tower_error()}" in overlay
    return {
        "scope": "Exact arithmetic cross-check of the native per-attempt tower allowance only",
        "profile": receipt["profile"],
        "stages": stages,
        "field_fold_line_numerator": line_numerator,
        "field_base_line_numerator": base_line,
        "small_field_allowance_including_nonzero_and_bat": small_field,
        "native_small_field_allowance": 4096,
        "sampling_relations_per_block": sum(s["distinct_relations"] for s in stages),
        "arithmetic_bound_dominated_by_native_allowance": True,
        "negative_log2_native_tower_allowance_per_block": -log2(float(native_allowance)),
        "negative_log2_native_tower_allowance_26_blocks": -log2(float(native_allowance * L)),
        "native_preserves_all_legacy_classifier_allowances": True,
        "whole_run_floor_reported_and_accepted_by_guest": receipt["reported_floor_bits"],
    }


if __name__ == "__main__":
    print(json.dumps(inspect(), indent=2))
