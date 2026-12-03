#!/usr/bin/env python3
"""Optional supplement for exact low-suffix reuse and zero-residency tree counts."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from first_fold_census_overlay import overlay as baseline_census


def overlay(source: str) -> str:
    source = baseline_census(source)

    def swap(old: str, new: str) -> None:
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(f'expected one occurrence of {old!r}')
        source = source.replace(old, new)

    swap('''        let mut constant_by_depth = [0usize; 21];
        for term in terms {''', '''        let mut constant_by_depth = [0usize; 21];
        // Suffixes are ephemeral equality keys only. No coordinates,
        // commitments, or witness data are written to the log.
        let mut suffix_tiles = std::collections::HashMap::<Vec<[u64; 2]>, usize>::new();
        for term in terms {''')
    swap('''            if term.point.is_some() { eval_by_depth[d] += 1; } else { constant_by_depth[d] += 1; }''',
         '''            if let Some(point) = term.point {
                eval_by_depth[d] += 1;
                if d != 0 {
                    let key: Vec<_> = point[d - d.min(8)..].iter().map(|x| [x.c0.0, x.c1.0]).collect();
                    *suffix_tiles.entry(key).or_default() += len.div_ceil(FIRST_FOLD_TILE_COLS);
                }
            } else {
                constant_by_depth[d] += 1;
            }''')
    swap('        assert_eq!(tiles, observed_tiles as usize);', '''        assert_eq!(tiles, observed_tiles as usize);
        let mut old_low_products = 0usize;
        let mut tree_low_products = 0usize;
        let mut tree_stage_barriers = 0usize;
        let mut unique_low_entries = 0usize;
        let mut once_low_products = 0usize;
        for (suffix, &uses) in &suffix_tiles {
            let depth = suffix.len();
            let width = 1usize << depth;
            old_low_products += 7 * uses * width * depth;
            tree_low_products += 7 * uses * (width - 1);
            tree_stage_barriers += 7 * uses * depth;
            unique_low_entries += width;
            once_low_products += width - 1;
        }
        let metadata_old = 96 * tiles + 16 * point_entries + 76 * 16;
        eprintln!(concat!("D101_T4_LOW_CENSUS t4_unique_low_suffixes={} t4_unique_low_entries={}",
            " t4_once_low_cpu_products={} t4_gpu_old_low_products={} t4_gpu_tree_low_products={}",
            " t4_gpu_tree_stage_barriers={} t4_unique_low_bytes={} t4_old_logical_metadata_bytes={}",
            " t4_headroom_at_3mib_after_old_points={}"),
            suffix_tiles.len(), unique_low_entries, once_low_products, old_low_products,
            tree_low_products, tree_stage_barriers, 16 * unique_low_entries, metadata_old,
            (3usize << 20).saturating_sub(metadata_old));''')
    return source


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--expect-sha256', required=True)
    args = parser.parse_args()
    raw = args.source.read_bytes()
    before = sha256(raw).hexdigest()
    if before != args.expect_sha256:
        parser.error(f'source digest mismatch: {before}')
    changed = overlay(raw.decode()).encode()
    with args.output.open('xb') as file:
        file.write(changed)
    print(json.dumps(dict(source_sha256=before, low_census_sha256=sha256(changed).hexdigest())))


if __name__ == '__main__':
    main()
