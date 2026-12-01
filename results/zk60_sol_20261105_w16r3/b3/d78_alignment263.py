"""Independent accuracy_groups/accuracy_aligned parameter derivation.

Inputs must come from the caller's trusted model record. This module checks the
native parameter classes and derives coefficients; it does not authenticate a
checkpoint, a model identity, or a public fixture recipe.
"""
from functools import lru_cache
import math

from d78_public_transcript186 import require

MEMBERS = ((-5, -13), (-4, -13), (-4, -12), (-3, -12), (-3, -11),
           (-2, -11), (-1, -11), (-1, -10), (-1, -9))
FIELDS = {"registry", "stack", "groups", "ids", "gate_multipliers",
          "base_in", "base_out", "base_sh_g", "base_sh_h"}


def integer(value, lo, hi):
    require(type(value) is int and lo <= value <= hi, "aligned parameter integer type/range")
    return value


def derive_alignment(parameters):
    require(type(parameters) is dict and set(parameters) == FIELDS, "aligned parameter fields")
    registry, stack = parameters["registry"], parameters["stack"]
    require(type(registry) is str and registry in ("Standard", "Shieldstral"), "aligned registry")
    require(type(stack) is str and stack in ("Low", "LowH24", "Legacy"), "aligned stack")
    require(stack != "Legacy", "R13 aligned scaling requires an explicit LOW stack")
    groups, ids, gate = (parameters[key] for key in ("groups", "ids", "gate_multipliers"))
    require(type(groups) is list and type(ids) is list and type(gate) is list, "aligned parameter arrays")
    require(all(type(g) is list and len(g) == 2 for g in groups), "aligned group fields")
    groups = [tuple(integer(v, -(1 << 31), (1 << 31) - 1) for v in group) for group in groups]
    ids = [integer(v, 0, (1 << 64) - 1) for v in ids]
    gate = [integer(v, 0, (1 << 64) - 1) for v in gate]
    base_in, base_out = (integer(parameters[key], -(1 << 31), (1 << 31) - 1)
                         for key in ("base_in", "base_out"))
    sh_g, sh_h = (integer(parameters[key], 0, (1 << 32) - 1) for key in ("base_sh_g", "base_sh_h"))
    require(1 <= len(groups) <= 4 and ids and len(ids) == len(gate),
            "R13 groups: one to four groups and matching nonempty channel arrays required")
    members = MEMBERS + (((0, -8),) if registry == "Shieldstral" else ())
    require((base_in, base_out) in members and 1 <= sh_g <= 8 and 13 <= sh_h <= 16,
            "R13 groups: base member or shift is outside the declared class")
    require(all(group in members for group in groups) and all(a < b for a, b in zip(groups, groups[1:])),
            "R13 groups: registry members must be unique and in canonical order")
    require(all(i < len(groups) for i in ids) and set(ids) == set(range(len(groups)))
            and all(1 <= m <= 64 for m in gate),
            "R13 groups: invalid group id, unused group or non-narrow gate multiplier")
    gate_shifts = [sh_g + 10 + groups[i][0] - base_in for i in ids]
    product_shifts = [sh_h - 8 - (groups[i][1] - base_out) for i in ids]
    gate_shift, original_product_shift = max(17, max(gate_shifts)), max(1, max(product_shifts))
    product_lo, product_hi = (0, 13) if registry == "Shieldstral" else (1, 12)
    require(all(1 <= v <= 24 for v in gate_shifts) and gate_shift <= 24
            and all(product_lo <= v <= product_hi for v in product_shifts),
            "R13 groups: effective shift is outside the counted window")
    gate_coefficients = [m << (gate_shift - shift) for m, shift in zip(gate, gate_shifts)]
    original_product_coefficients = [1 << (original_product_shift - shift) for shift in product_shifts]
    require(all(g <= 1 << 14 and h <= 1 << 8
                for g, h in zip(gate_coefficients, original_product_coefficients)),
            "R13 groups: folded coefficient exceeds the no-wrap class")
    exponents = [24 - sh_h + e_out - base_out for _, e_out in groups]
    exponent_lo, exponent_hi = (3, 16) if registry == "Shieldstral" else (4, 15)
    require(all(exponent_lo <= e <= exponent_hi for e in exponents),
            "R13 derived table: scale exceeds the no-wrap class")
    coefficients = [1 << e for e in exponents]
    return {
        "registry": registry, "stack": stack,
        "gate": {"shift": gate_shift, "multipliers": gate_coefficients},
        "product": {"shift": 24 if stack == "Low" else 16,
                    "multipliers": [coefficients[i] for i in ids]},
        "table_specs": [{"e_in": e_in, "e_out": e_out, "coefficient": coefficient}
                        for (e_in, e_out), coefficient in zip(groups, coefficients)],
    }


@lru_cache(maxsize=160)
def scaled_table(registry, e_in, e_out, coefficient):
    """Public quantizer output only; no model matrix or witness is read."""
    require(registry in ("Standard", "Shieldstral"), "aligned registry")
    require((e_in, e_out) in MEMBERS or registry == "Shieldstral" and (e_in, e_out) == (0, -8),
            "R13 SiLU: int12 input and a member of the profile registry required")
    integer(coefficient, 1, 1 << (16 if registry == "Shieldstral" else 15))
    values = []
    for gate in range(-2048, 2048):
        x = gate * 2.0 ** (e_in - 4)
        word = math.floor((x / (1.0 + math.exp(-x))) / 2.0 ** e_out + 0.5)
        if (e_in, e_out) in MEMBERS:
            word = max(-32767, min(32767, word))
        else:
            require(-32767 <= word <= 32767,
                    "R13 Shieldstral SiLU: generated word exceeds signed16")
        value = word * coefficient
        require(abs(value) <= 32767 * (1 << (16 if registry == "Shieldstral" else 15)),
                "R13 derived table: output exceeds the profile signed-word class")
        values.append(value)
    return tuple(values)


def public_fixture_activation(hidden, base):
    """Hand-transcribed range16_tests::case(...,2) public recipe, not model authentication."""
    return {"registry": "Standard", "stack": "LowH24", "groups": [[-4, -13], [-3, -12]],
            "ids": [i % 2 for i in range(hidden)], "gate_multipliers": [1 + i % 64 for i in range(hidden)],
            "base_in": -3, "base_out": -11, "base_sh_g": base["gate"], "base_sh_h": base["product"]}
