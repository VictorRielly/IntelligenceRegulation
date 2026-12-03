"""Validate the first-fold baseline against its actual term histograms and native receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import re

PROFILES = {'W16R2': ('legacy', 0), '/1': ('v1', 26), '/2': ('v2', 26), 'J': ('joint', 26), 'J31': ('j31', 32)}
PREFIX = 'D101_T4_FIRST_FOLD '
CLOCKS = ('t4_begin_metadata_ns', 't4_begin_flatten_ns', 't4_begin_slot_wait_ns',
          't4_begin_source_alloc_ns', 't4_begin_upload_ns', 't4_begin_other_buffers_ns')


def read(path):
    return json.loads(path.read_bytes())


def counts(eval_terms, constant_terms):
    expected = dict(t4_tiles=0, t4_expected_cached_eval_tiles=0, t4_eq_old_gpu_products=0,
                    t4_eq_new_cpu_products=0, t4_eq_table_bytes=0, t4_eq_logical_read_bytes=0,
                    t4_eq_old_point_bytes=0, t4_begin_source_bytes=76 * 2**20 * 8)
    assert len(eval_terms) == len(constant_terms) == 21
    for depth, (eval_count, const_count) in enumerate(zip(eval_terms, constant_terms)):
        assert all(type(n) is int and n >= 0 for n in (eval_count, const_count))
        if not eval_count and not const_count:
            continue
        length = 1 << depth
        low_bits = min(depth, 8)
        high_bits = depth - low_bits
        low_entries = 1 << low_bits
        high_entries = 1 << high_bits
        expected['t4_eq_new_cpu_products'] += eval_count * (low_entries + high_entries - 2)
        expected['t4_eq_old_point_bytes'] += eval_count * depth * 16
        expected['t4_eq_table_bytes'] += eval_count * (low_entries + high_entries) * 16
        for start in range(0, length, 4096):
            width = min(4096, length - start)
            high_in_tile = width // low_entries
            expected['t4_tiles'] += eval_count + const_count
            expected['t4_expected_cached_eval_tiles'] += 7 * eval_count
            expected['t4_eq_old_gpu_products'] += 7 * eval_count * (high_in_tile * high_bits + low_entries * low_bits)
            expected['t4_eq_logical_read_bytes'] += 7 * eval_count * (high_in_tile + low_entries) * 16
    return expected


def block(line):
    meta, arrays = line.split(PREFIX, 1)[1].split(' eval_by_depth=', 1)
    eval_raw, constant_raw = arrays.split(' constant_by_depth=')
    eval_terms, constants = json.loads(eval_raw), json.loads(constant_raw)
    items = meta.split()
    parsed = {k:int(v) for k,v in (x.split('=', 1) for x in items)}
    assert len(parsed) == len(items)
    for key, expected in dict(a=36, h=40, width=2**20, extent=128, rounds=7).items():
        assert parsed.pop(key) == expected
    clocks = {k:parsed.pop(k) for k in CLOCKS}
    assert all(n >= 0 for n in clocks.values()) and clocks['t4_begin_upload_ns'] > 0
    assert parsed == counts(eval_terms, constants)
    assert sum(eval_terms) > 0 and parsed['t4_eq_old_gpu_products'] > 0
    # The production draft reserves 48 bytes per tile descriptor, 48 for the partials,
    # 16 per extension-field table entry, and one Fp2 row weight per source row.
    fixed = 96 * parsed['t4_tiles'] + 76 * 16
    metadata = fixed + parsed['t4_eq_table_bytes']
    fits = parsed['t4_expected_cached_eval_tiles'] > 0 and metadata <= 3 * 2**20
    return dict(eval_by_depth=eval_terms, constant_by_depth=constants, counts=parsed, clocks=clocks,
                fixed_descriptor_partial_weight_bytes=fixed, available_factor_bytes=3*2**20-fixed,
                original_point_metadata_bytes=fixed+parsed['t4_eq_old_point_bytes'],
                free_bytes_after_original_points=3*2**20-fixed-parsed['t4_eq_old_point_bytes'],
                projected_slot_metadata_bytes=metadata, fits_existing_slot=bool(fits))


def low_counts(line, parent):
    fields = line.split('D101_T4_LOW_CENSUS ', 1)[1].split()
    got = {k:int(v) for k,v in (item.split('=', 1) for item in fields)}
    assert len(got) == len(fields)
    current = tree = barriers = 0
    for depth, terms in enumerate(parent['eval_by_depth']):
        lanes = 1 << min(depth, 8)
        tiles = max(1, (1 << depth) // 4096)
        groups = 7 * terms * tiles
        current += groups * lanes * min(depth, 8)
        tree += groups * (lanes - 1)
        barriers += groups * min(depth, 8)
    distinct = got['t4_unique_low_suffixes']
    entries = got['t4_unique_low_entries']
    assert 0 < distinct <= sum(parent['eval_by_depth'][1:])
    assert 2*distinct <= entries <= 256*distinct
    assert got['t4_unique_low_bytes'] == entries * 16
    assert got['t4_once_low_cpu_products'] == entries - distinct
    assert got['t4_gpu_old_low_products'] == current
    assert got['t4_gpu_tree_low_products'] == tree
    assert got['t4_gpu_tree_stage_barriers'] == barriers
    assert got['t4_old_logical_metadata_bytes'] == parent['original_point_metadata_bytes']
    assert got['t4_headroom_at_3mib_after_old_points'] == max(0,parent['free_bytes_after_original_points'])
    return got


def bounded(line, row):
    fields = line.split('D101_T4_BOUNDED_PLAN ', 1)[1].split()
    r = {k:int(v) for k,v in (item.split('=', 1) for item in fields)}
    assert len(r) == len(fields) == 8
    groups, tiles = r['selected_groups'], r['cached_tiles']
    assert 0 <= groups <= row['suffix_census']['t4_unique_low_suffixes']
    assert 2*groups <= tiles <= row['counts']['t4_tiles']
    assert r['old_low_products_covered'] == 7*8*256*tiles and r['once_cpu_table_products'] == 255*groups
    assert r['old_low_products_covered'] <= row['suffix_census']['t4_gpu_old_low_products']
    if groups:
        used, bound = r['serialized_metadata_bytes'], r['conservative_metadata_bytes']
        assert row['fixed_descriptor_partial_weight_bytes'] + groups*4096 <= used <= bound <= 3*2**20
        assert r['serialize_ns'] > 0
    else:
        assert tiles == r['serialized_metadata_bytes'] == r['conservative_metadata_bytes'] == r['serialize_ns'] == 0
    assert r['plan_ns'] > 0
    return r


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('diagnostic', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    root = args.diagnostic/'positive-controls'
    ordered = read(root/'ordered-frames.json')
    results = {}
    for profile,(tag,expected) in PROFILES.items():
        r = ordered[profile]
        assert r['honest_verified'] and len(r['frames']) == (34 if tag=='j31' else 28) and len(r['refusals']) == 3
        log, = [p for p in root.glob(tag+'-*/native.log') if hashlib.sha256(p.read_bytes()).hexdigest() == r['native_log_sha256']]
        lines = log.read_text().splitlines()
        rows = []
        low = None
        for line in lines:
            if 'D101_T4_LOW_CENSUS ' in line:
                assert low is None, 'Interleaved diagnostic emissions in the one-worker fixture'
                low = line
            if PREFIX in line:
                assert low is not None
                row = block(line)
                row['suffix_census'] = low_counts(low, row)
                rows.append(row)
                low = None
            if 'D101_T4_BOUNDED_PLAN ' in line:
                assert rows and 'bounded_planner' not in rows[-1] and low is None
                rows[-1]['bounded_planner'] = bounded(line, rows[-1])
        assert low is None and all('bounded_planner' in r for r in rows)
        assert len(rows) == expected, (tag, len(rows), expected)
        if tag=='j31':
            observed = [int(m[1]) for line in lines if (m:=re.search(r'\bfirst_fold_calls=(\d+)\b',line))]
            assert observed == [expected]
        totals = {k:sum(b['counts'][k] for b in rows) for k in counts([0]*21,[0]*21)}
        distribution = {key:[sum(b[key][depth] for b in rows) for depth in range(21)]
                        for key in ('eval_by_depth','constant_by_depth')}
        results[profile]=dict(blocks=rows, totals=totals, depth_histograms=distribution,
                              max_per_block_table_bytes=max((b['counts']['t4_eq_table_bytes'] for b in rows),default=0),
                              min_per_block_factor_headroom_bytes=min((b['available_factor_bytes'] for b in rows),default=None),
                              min_free_bytes_after_original_points=min((b['free_bytes_after_original_points'] for b in rows),default=None),
                              max_per_block_metadata_bytes=max((b['projected_slot_metadata_bytes'] for b in rows),default=0),
                              bounded_blocks_selecting_groups=sum(b['bounded_planner']['selected_groups'] > 0 for b in rows),
                              bounded_gpu_products_covered=sum(b['bounded_planner']['old_low_products_covered'] for b in rows),
                              bounded_cpu_table_products=sum(b['bounded_planner']['once_cpu_table_products'] for b in rows),
                              bounded_peak_serialized_metadata_bytes=max((b['bounded_planner']['serialized_metadata_bytes'] for b in rows),default=0),
                              blocks_fitting_existing_slot=sum(b['fits_existing_slot'] for b in rows), total_clocks={k:sum(b['clocks'][k] for b in rows) for k in CLOCKS},
                              native_log_sha256=r['native_log_sha256'], binary_sha256=r['binary_sha256'])
    args.out.write_text(json.dumps(results,indent=2)+'\n')


if __name__=='__main__':
    main()
