#!/usr/bin/env python3
"""Audit sentinel coverage against the exact admitted five-profile native logs."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re


PROFILES = {
    'W16R2': ('legacy', 0), '/1': ('v1', 26), '/2': ('v2', 26),
    'J': ('joint', 26), 'J31': ('j31', 32),
}
MARKER = re.compile(
    r'D101_T3A_SENTINEL PASS log=(\d+) width=(\d+) pads=(\d+) base_rows=(\d+) '
    r'extra_rows=(\d+) extra_prefix=(\d+) physical_rows=(\d+) encoded_words=(\d+) '
    r'merkle_digests=(\d+) legacy_short_rows=(\d+)$'
)


def scan(log: str, min_pairs: int) -> dict:
    counts = Counter()
    words = digests = 0
    for line in log.splitlines():
        if 'D101_T3A_SENTINEL' not in line:
            continue
        match = MARKER.search(line)
        if not match:
            raise ValueError(f'malformed sentinel record: {line}')
        log, width, pads, base, extra, prefix, physical, words_here, digests_here, short = map(int, match.groups())
        if (log != 21 or width != (1 << 20) or pads != 275
                or (base, extra, prefix, physical) not in {(36, 0, 0, 36), (40, 2, 15, 42)}
                or words_here != physical * (1 << 21)
                or digests_here != (1 << 22) - 1
                or short != physical % 16):
            raise ValueError(f'unexpected source geometry: {line}')
        counts[base] += 1
        words += words_here
        digests += digests_here
    if not (counts[36] == counts[40] and counts[36] >= min_pairs):
        raise ValueError(f'incomplete A/H coverage: {dict(counts)}, need {min_pairs} pairs')
    if not min_pairs and counts:
        raise ValueError('noncompact W16R2 unexpectedly invoked the optimized source path')
    return dict(a=counts[36], h=counts[40], encoded_words_checked=words,
                merkle_digests_checked=digests)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sentinel_arm', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    directory = args.sentinel_arm / 'positive-controls'
    inventory = json.loads((directory / 'ordered-frames.json').read_bytes())
    if set(inventory) != set(PROFILES):
        parser.error('expected all five admitted parity profiles')
    report = {}
    for profile, (selector, count) in PROFILES.items():
        accepted = inventory[profile]
        if not accepted['honest_verified']:
            parser.error(f'{profile}: the accepted run did not verify')
        digest = accepted['native_log_sha256']
        logs = [p.read_bytes() for p in directory.glob(f'{selector}-*/native.log')]
        matched = [raw for raw in logs if sha256(raw).hexdigest() == digest]
        if len(matched) != 1:
            parser.error(f'{profile}: expected one native.log matching {digest}')
        report[profile] = scan(matched[0].decode(), count)
        report[profile]['native_log_sha256'] = digest
        report[profile]['binary_sha256'] = accepted['binary_sha256']
    with args.output.open('x') as file:
        json.dump(report, file, indent=2)
        file.write('\n')
    print('verified five profile logs, including complete coverage on each compact profile')


if __name__ == '__main__':
    main()
