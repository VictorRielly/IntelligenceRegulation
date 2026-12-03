#!/usr/bin/env python3
"""Observe Metal resource sizes without changing allocation or dispatch sizes."""

import argparse
import hashlib
import json
from pathlib import Path


ANCHOR = '        let half0 = extent / 2;\n        let paired0 = total_rows.saturating_sub(half0) as u32;'
REPORT = '''        let metadata_lengths = [tiles_buf.length(), partials_buf.length(), points_buf.length(), row_eq_buf.length()];
        let metadata_allocated = [tiles_buf.allocated_size(), partials_buf.allocated_size(),
            points_buf.allocated_size(), row_eq_buf.allocated_size()];
        eprintln!("D101_T4_EQ_MEMORY a={} h={} width={} extent={} rounds={} cached_tiles={} buffers=tiles,partials,points,weights logical={:?} allocated={:?}",
            a_rows, h_rows, width, extent, rounds, CACHE_TILES, metadata_lengths, metadata_allocated);
'''


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--expect-sha256', required=True)
    args = parser.parse_args()
    raw = args.source.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if actual != args.expect_sha256:
        parser.error(f'source digest mismatch: {actual}')
    source = raw.decode()
    if source.count(ANCHOR) != 1 or 'D101_T4_EQ_ACTIVE' in source:
        parser.error('require one authenticated ordinary begin site without marker instrumentation')
    count = 'eq_eval_tiles' if 'let (mut descs, mut points, mut eq_eval_tiles,' in source else '0usize'
    output = source.replace(ANCHOR, REPORT.replace('CACHE_TILES', count) + ANCHOR).encode()
    with args.output.open('xb') as stream:
        stream.write(output)
    print(json.dumps(dict(source_sha256=actual, allocation_sha256=hashlib.sha256(output).hexdigest())))


if __name__ == '__main__':
    main()
