"""Exact finite rank of source-derived CFS mask coefficient functionals.

This is an M-channel diagnostic, not a whole-view privacy or simulator gate.
The caller owes authenticated specs/challenges/host coefficients and must keep
the A/H/boundary/PCS/nonlinear/repeated-proof obligations separate.
"""
from d78_capture_program159 import P, ZERO, ONE, field, add, mul
from d78_mask_functionals203 import inverse
from d78_public_transcript186 import require


def sparse_rank(rows):
    """Fp2 elimination with deterministic leftmost pivots; no floating point."""
    basis = {}
    for original in rows:
        row = {key: field(value) for key, value in original.items() if field(value) != ZERO}
        require(all(type(key) is int and key >= 0 for key in row), "mask rank column index")
        while row:
            pivot = min(row)
            if pivot not in basis:
                scale = inverse(row[pivot])
                basis[pivot] = {key: mul(value, scale) for key, value in row.items()}
                break
            scale = mul((-1 % P, 0), row[pivot])
            for key, value in basis[pivot].items():
                value = add(row.get(key, ZERO), mul(scale, value))
                if value == ZERO:
                    row.pop(key, None)
                else:
                    row[key] = value
    return len(basis), sorted(basis)


def coefficient_matrix(specs, functionals):
    """Each slot has its own (n*degree+2) Fp2 mask polynomial coefficients."""
    require(type(specs) in (list, tuple) and 1 <= len(specs) <= 64, "mask rank slot census")
    offsets, variables = [], 0
    for spec in specs:
        require(type(spec) in (list, tuple) and len(spec) == 2, "mask rank spec grammar")
        n, degree = spec
        require(type(n) is int and 1 <= n <= 20 and type(degree) is int and 2 <= degree <= 5, "mask rank spec dimensions")
        require(n * degree + 2 + 256 <= 512, "mask rank native coefficient capacity")
        offsets.append(variables)
        variables += n * degree + 2
    require(type(functionals) is list and 1 <= len(functionals) <= 2 * len(specs), "mask rank functional census")
    rows = []
    for functional in functionals:
        require(type(functional) is dict and set(functional) == {"terms", "value"}, "mask rank functional grammar")
        field(functional["value"])
        terms = functional["terms"]
        require(type(terms) is list and 1 <= len(terms) <= len(specs), "mask rank term census")
        row, seen = {}, set()
        for term in terms:
            require(type(term) is dict and set(term) == {"slot", "weights"}, "mask rank term grammar")
            slot = term["slot"]
            require(type(slot) is int and 0 <= slot < len(specs) and slot not in seen, "mask rank slot reference")
            seen.add(slot)
            weights = term["weights"]
            require(type(weights) is list and len(weights) == specs[slot][0] * specs[slot][1] + 2, "mask rank coefficient count")
            for at, value in enumerate(weights):
                value = field(value)
                if value != ZERO:
                    row[offsets[slot] + at] = value
        rows.append(row)
    return rows, variables


def mask_rank(specs, functionals):
    rows, variables = coefficient_matrix(specs, functionals)
    rank, pivots = sparse_rank(rows)
    require(rank == len(rows), "CFS mask functional rank loss")
    return {"functionals": len(rows), "coefficient_variables_fp2": variables,
            "rank_fp2": rank, "pivot_columns": pivots,
            "whole_view_privacy_established": False}
