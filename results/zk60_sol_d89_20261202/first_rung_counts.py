#!/usr/bin/env python3
"""Count the installed and half-width D89 block towers; no prover or benchmark."""
from decimal import Decimal, localcontext
from math import ceil, log2

P = 2**64 - 2**32 + 1
STAGE = 2**14
SOURCE_PADS = 275
W2_PADS = 138


def shapes(width, depth):
    a = ceil((2280 * STAGE + 2 * 111) / width)
    h = ceil((2516 * STAGE + 2 * 44) / width)
    k = (a + h - 1).bit_length()
    w2 = ceil((width + 2 * SOURCE_PADS + 2 * k + 1) / 2**15)
    k2 = (w2 - 1).bit_length()
    return (a, h, k, w2, k2, (a + h + 2) * 2**depth, 2 * (w2 + 1) * 2**18)


def expected_tree(depth, t, lanes):
    with localcontext() as ctx:
        ctx.prec = 50
        def empty(nodes, m):
            return (1 - Decimal(m) / nodes) ** t

        n = 2**depth
        leaves = n * (1 - empty(n, 1))
        missing = sum(n * (empty(n, 1) - empty(n, 2)) for n in (2**i for i in range(1, depth + 1)))
        return 32 * missing + (32 + 8 * lanes) * leaves


def partial_wire(width, depth):
    a, h, k, w2, k2, *_ = shapes(width, depth)
    # First and W2 only. Later terms and fixed headers cancel in the delta.
    w2_lanes = 2 * (w2 + 1)
    fixed = 2 * (32 + 16) + 32 * (k + k2) + 8 * (SOURCE_PADS + W2_PADS)
    full = fixed + SOURCE_PADS * (64 + 8 * (a + h + 2) + 64 * depth)
    full += W2_PADS * (32 + 8 * w2_lanes + 32 * 18)
    expected = fixed + expected_tree(depth, SOURCE_PADS, a) + expected_tree(depth, SOURCE_PADS, h + 2)
    expected += expected_tree(18, W2_PADS, w2_lanes)
    return full, expected


def tower_error(width, depth):
    _, _, k, _, k2, *_ = shapes(width, depth)
    rungs = [(width, 275, depth, k), (2**15, 138, 18, k2),
             (2**10, 120, 15, 6), (2**11, 120, 16, 1)]
    columns = sum((1 if i == 3 else 2) * (1 - (((2**d - w - q) // 2) + 1) / 2**d) ** q
                  for i, (w, q, d, r) in enumerate(rungs))
    return columns + (4096 + sum(r * 2**d for w, q, d, r in rungs)) / P**2


base = (2**20, 21)
narrow = (2**19, 20)
assert shapes(*base)[:5] == (36, 40, 7, 33, 6)
assert shapes(*narrow)[:5] == (72, 79, 8, 17, 5)
assert round(-log2(tower_error(*base)), 4) == 104.0138
for name, params in [('installed', base), ('narrow', narrow)]:
    a, h, k, r2, k2, src, w2 = shapes(*params)
    full, expected = partial_wire(*params)
    print(f'{name}: A={a} H={h}+2 rounds={k}/{k2}/6 W2={r2} physical={2*(r2+1)} '
          f'encoded_source_words={src} encoded_W2_words={w2} dense_cells={2**k*params[0]} '
          f'two_rung_full_B={full} two_rung_expected_B={expected:.2f} tower_bits={-log2(tower_error(*params)):.4f}')
full0, expected0 = partial_wire(*base)
full1, expected1 = partial_wire(*narrow)
assert full1 - full0 == 112072
print(f'delta full and expected (B/block): {full1-full0}, {expected1-expected0:.2f}')
for blocks in (26, 32):
    print(f'{blocks} blocks delta expected: {(expected1-expected0)*blocks:.2f} B')
old_run = 2**-97.2751
new_run = old_run + 32 * (tower_error(*narrow) - tower_error(*base))
assert -log2(new_run) >= 97
print(f'J31 whole-run bits (rounded original budget, all other terms fixed): {-log2(new_run):.4f}')
