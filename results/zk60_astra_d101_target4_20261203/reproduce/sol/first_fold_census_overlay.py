#!/usr/bin/env python3
"""Generate a diagnostic-only first-fold census and begin clock overlay."""

import argparse
import hashlib
import json
from pathlib import Path


HELPER = """    fn t4_elapsed(start: Option<Instant>) -> u128 {
        start.map_or(0, |stamp| stamp.elapsed().as_nanos())
    }

    fn t4_report<'a>(
        terms: impl ExactSizeIterator<Item = FoldTerm<'a>>,
        observed_tiles: u32,
        source_bytes: u64,
        metadata_ns: u128,
        flatten_ns: u128,
        wait_ns: u128,
        alloc_ns: u128,
        upload_ns: u128,
        other_ns: u128,
    ) {
        let mut eval_by_depth = [0usize; 21];
        let mut constant_by_depth = [0usize; 21];
        for term in terms {
            let len = term.len;
            let d = len.trailing_zeros() as usize;
            assert!(len.is_power_of_two() && d <= 20);
            if term.point.is_some() { eval_by_depth[d] += 1; } else { constant_by_depth[d] += 1; }
        }
        let mut tiles = 0usize;
        let mut eval_tiles = 0usize;
        let mut gpu_products = 0usize;
        let mut cpu_products = 0usize;
        let mut table_entries = 0usize;
        let mut table_reads = 0usize;
        let mut point_entries = 0usize;
        for (d, &num) in eval_by_depth.iter().enumerate() {
            let parts = (1usize << d).div_ceil(FIRST_FOLD_TILE_COLS);
            let l = d.min(8);
            let h = d - l;
            let u = 1usize << l;
            let v = 1usize << h;
            tiles += parts * (num + constant_by_depth[d]);
            eval_tiles += num * parts;
            gpu_products += num * 7 * (parts * u * l + v * h);
            cpu_products += num * (u + v - 2);
            table_entries += num * (u + v);
            table_reads += num * 7 * (parts * u + v);
            point_entries += num * d;
        }
        assert_eq!(tiles, observed_tiles as usize);
        eprintln!(concat!("D101_T4_FIRST_FOLD a=36 h=40 width=1048576 extent=128 rounds=7",
            " t4_tiles={} t4_expected_cached_eval_tiles={} t4_eq_old_gpu_products={}",
            " t4_eq_new_cpu_products={} t4_eq_table_bytes={} t4_eq_logical_read_bytes={}",
            " t4_eq_old_point_bytes={} t4_begin_source_bytes={}",
            " t4_begin_metadata_ns={} t4_begin_flatten_ns={} t4_begin_slot_wait_ns={}",
            " t4_begin_source_alloc_ns={} t4_begin_upload_ns={} t4_begin_other_buffers_ns={}",
            " eval_by_depth={:?} constant_by_depth={:?}"),
            tiles, 7 * eval_tiles, gpu_products, cpu_products, 16 * table_entries, 16 * table_reads,
            16 * point_entries, source_bytes, metadata_ns, flatten_ns, wait_ns, alloc_ns, upload_ns,
            other_ns, eval_by_depth, constant_by_depth);
    }

"""


def overlay(source: str) -> str:
    def swap(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(f"expected one occurrence of {old!r}")
        source = source.replace(old, new)

    swap('    fn begin_metal(\n', HELPER + '    fn begin_metal(\n')
    swap('        let (descs, points) = flatten_terms(batch.terms_iter())?;', '''        let t4_active = (a_rows, h_rows, width, extent, rounds) == (36, 40, 1 << 20, 128, 7);
        let t4_metadata = t4_active.then_some(t0);
        let t4_metadata_ns = t4_elapsed(t4_metadata);
        let t4_clock = t4_active.then(Instant::now);
        let (descs, points) = flatten_terms(batch.terms_iter())?;
        let t4_flatten_ns = t4_elapsed(t4_clock);''')
    swap('        let permit = FoldSlotGate::global().acquire();', '''        let t4_clock = t4_active.then(Instant::now);
        let permit = FoldSlotGate::global().acquire();
        let t4_wait_ns = t4_elapsed(t4_clock);
        let t4_clock = t4_active.then(Instant::now);''')
    swap('''        upload_fp(&a_buf, a_message);
        upload_fp(&h_buf, h_message);''', '''        let t4_alloc_ns = t4_elapsed(t4_clock);
        let t4_clock = t4_active.then(Instant::now);
        upload_fp(&a_buf, a_message);
        upload_fp(&h_buf, h_message);
        let t4_upload_ns = t4_elapsed(t4_clock);
        let t4_clock = t4_active.then(Instant::now);''')
    swap('        FIRST_FOLD_METAL_CALLS.fetch_add(1, Ordering::Relaxed);', '''        let t4_other_ns = t4_elapsed(t4_clock);
        if t4_active {
            t4_report(batch.terms_iter(), n_tiles, a_bytes + h_bytes, t4_metadata_ns,
                t4_flatten_ns, t4_wait_ns, t4_alloc_ns, t4_upload_ns, t4_other_ns);
        }
        FIRST_FOLD_METAL_CALLS.fetch_add(1, Ordering::Relaxed);''')
    return source


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--expect-sha256', required=True)
    args = parser.parse_args()
    raw = args.source.read_bytes()
    before = hashlib.sha256(raw).hexdigest()
    if before != args.expect_sha256:
        parser.error(f'source digest mismatch: {before}')
    changed = overlay(raw.decode()).encode()
    with args.output.open('xb') as file:
        file.write(changed)
    print(json.dumps(dict(source_sha256=before, census_sha256=hashlib.sha256(changed).hexdigest())))


if __name__ == '__main__':
    main()
