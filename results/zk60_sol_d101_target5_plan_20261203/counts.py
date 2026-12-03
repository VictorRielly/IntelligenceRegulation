#!/usr/bin/env python3
"""Reproduce arithmetic-work bounds from the admitted T3b/T4 censuses."""

from hashlib import sha256
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
FILES = ('results/zk60_astra_d101_target4_20261203/CENSUS.json',
         'results/zk60_astra_d101_target3b_20261203/CENSUS.json')
W, TILE, MICRO = 1 << 20, 1 << 12, 1 << 8


def lo_stats(row, bat):
    e, c = row['eval_by_depth'], row['constant_by_depth']
    old = sum(n * (1 << d) for d, n in enumerate(e) if d >= 8) // MICRO
    assert all(not n for d, n in enumerate(e) if 0 < d < 8 and d != 7)
    group = row['suffix_census']
    # Only d=7 and d>=8 keys. (Long: 256-entry suffix, short: 128.)
    keys = group['t4_unique_low_entries'] // 128 - group['t4_unique_low_suffixes']
    assert keys == 27 and keys + 2 == group['t4_unique_low_suffixes']
    term_eval_leaves = sum(n * (1 << d) for d, n in enumerate(e))
    term_const_leaves = sum(n * (1 << d) for d, n in enumerate(c))
    assert sum(e) + sum(c) == bat['terms']
    assert term_eval_leaves == bat['tensor_leaves']
    assert row['counts']['t4_tiles'] == bat['term_tile_intersections']
    # Aligned dyadic terms of d>12 repeat their one-sided prefix tree once
    # per 4096-word worker. The full low tree is never clipped at 256 words.
    old_mul = sum(n * ((1 << d) - 1 if d <= 12 else ((1 << d) // TILE) * (TILE-1+d-12))
                  for d, n in enumerate(e))
    bound = min(old, keys * (W // MICRO))
    cut = old - bound
    new_mul_max = old_mul - cut * (MICRO-1)
    return dict(input_terms=bat['terms'], baseline_eval_leaves=term_eval_leaves,
                baseline_constant_leaves=term_const_leaves, normalized_long_keys=keys,
                baseline_long_microtiles=old, max_occupied_output_cells=bound,
                min_removed_microtile_walks=cut, baseline_fp2_products_per_block=old_mul,
                max_candidate_fp2_products_per_block=new_mul_max,
                min_removed_fp2_products_per_block=old_mul-new_mul_max,
                min_net_removed_leaf_and_group_adds=cut*MICRO-old,
                scale_payload_bytes_per_live_worker=keys * (TILE//MICRO) * 16)


def main():
    raw = [(ROOT / f).read_bytes() for f in FILES]
    t4, t3b = [json.loads(blob) for blob in raw]
    result = {}
    for name in ('/1', '/2', 'J', 'J31'):
        blocks = t4[name]['blocks']
        stats = []
        for side in ('prove', 'verify'):
            bat = t3b['parent'][name]['rows'][side]
            assert len(blocks) == len(bat)
            stats.extend(lo_stats(r,t) for r,t in zip(blocks,bat))
        assert all(s == stats[0] for s in stats)
        d = stats[0]
        result[name] = dict(blocks=len(blocks), **d,
                            min_removed_fp2_products_per_request=d['min_removed_fp2_products_per_block']*len(blocks))
    assert not t4['W16R2']['blocks'] and all(not t3b['parent']['W16R2']['rows'][s] for s in ('prove','verify'))
    print(json.dumps(dict(source_sha256={p:sha256(b).hexdigest() for p,b in zip(FILES,raw)},
        compact_profiles=result, legacy_W16R2_calls=0,
        scope='Bounds on arithmetic for the archived aligned native geometry, not exact occupied-cell counts or timing.'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
