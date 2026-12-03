#!/usr/bin/env python3
"""Add actual cached-workgroup markers in a parity-only scratch build."""

import argparse
import hashlib
import json
from pathlib import Path


def overlay(source: str) -> str:
    replacements = (
        ('''            w_tid = term_eq_low(points, desc, tid, args.eq_cached);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);''',
         '''            w_tid = term_eq_low(points, desc, tid, args.eq_cached);
        }
        if (tid == 0u && args.eq_cached != 0u && desc.is_eval > 1u) {
            // Thread zero has executed the actual cached low-table read;
            // the high subinterval still uses the original evaluator.
            partials[3ul * ulong(args.n_tiles) + ulong(tg_id)] = FP2_ONE;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);''', 3),
        ('''            let partials_buf = alloc_shared(&c.device, (n_tiles as u64) * 3 * 16)?;''',
         '''            let marker_stride = if eq_eval_tiles != 0 { 4 } else { 3 };
            let partials_buf = alloc_shared(&c.device, (n_tiles as u64) * marker_stride * 16)?;''', 2),
        ('''            let round_idx = prefix.len();
            let pending = self.pending_fold.take();''',
         '''            let round_idx = prefix.len();
            if self.eq_eval_tiles != 0 {
                // The preceding command buffer has joined. This tail is
                // parity-only scratch, disjoint from all normal partials.
                let count = self.n_tiles as usize;
                unsafe {
                    self.partials_buf.contents().cast::<u8>().add(48 * count)
                        .write_bytes(0, 16 * count);
                }
            }
            let pending = self.pending_fold.take();''', 1),
        ('''            if self.eq_eval_tiles != 0 {
                T4_FIRST_FOLD_EQ_CACHED_ROUNDS.fetch_add''',
         '''            if self.eq_eval_tiles != 0 {
                let count = self.n_tiles as usize;
                let markers = unsafe {
                    std::slice::from_raw_parts(self.partials_buf.contents().cast::<GpuFp2>()
                        .add(3 * count), count)
                };
                let mut observed = 0usize;
                for marker in markers {
                    match (marker.c0, marker.c1) {
                        (0, 0) => {},
                        (1, 0) => observed += 1,
                        pair => panic!("unrecognized first-fold equality marker {pair:?}"),
                    }
                }
                assert_eq!(observed, self.eq_eval_tiles, "each cached eval tile must execute at round {round_idx}");
                eprintln!(concat!("D101_T4_EQ_ACTIVE a={} h={} width={} extent={} rounds={} round={} ",
                    "t4_eq_observed_eval_tiles={} t4_eq_expected_eval_tiles={}"), self.a_rows,
                    self.total_rows - self.a_rows, self.width, 1usize << self.rounds, self.rounds, round_idx,
                    observed, self.eq_eval_tiles);
                T4_FIRST_FOLD_EQ_CACHED_ROUNDS.fetch_add''', 1),
    )
    for old, new, count in replacements:
        if source.count(old) != count:
            raise ValueError(f'expected {count} occurrences of {old!r}')
        source = source.replace(old, new)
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
    print(json.dumps(dict(source_sha256=before, activation_sha256=hashlib.sha256(changed).hexdigest())))


if __name__ == '__main__':
    main()
