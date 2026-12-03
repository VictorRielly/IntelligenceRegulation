#!/usr/bin/env python3
"""Check actual workgroup activation in five admitted fixed-coin profile logs."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re


PROFILES = {'W16R2': ('legacy', 0), '/1': ('v1', 26), '/2': ('v2', 26),
            'J': ('joint', 26), 'J31': ('j31', 32)}
MARKER = re.compile(r'D101_T4_EQ_ACTIVE a=(\d+) h=(\d+) width=(\d+) extent=(\d+) '
                    r'rounds=(\d+) round=(\d+) t4_eq_observed_eval_tiles=(\d+) '
                    r't4_eq_expected_eval_tiles=(\d+)$')


def scan(log: str, blocks: int) -> dict:
    rounds = Counter()
    eval_tiles = 0
    round_indices = []
    for line in log.splitlines():
        if 'D101_T4_EQ_ACTIVE' not in line:
            continue
        match = MARKER.search(line)
        if not match:
            raise ValueError(f'malformed equality activation: {line}')
        a, h, width, extent, k, r, observed, expected = map(int, match.groups())
        if (a, h, width, extent, k) != (36, 40, 1 << 20, 128, 7):
            raise ValueError(f'unexpected source geometry: {line}')
        if not (0 <= r < k and observed == expected == 20_672):
            raise ValueError(f'bad round or missing actual hits: {line}')
        rounds[r] += 1
        eval_tiles += observed
        round_indices.append(r)
    expected_rounds = list(range(7)) * blocks
    if round_indices != expected_rounds or eval_tiles != 144_704 * blocks:
        raise ValueError(f'expected exactly {blocks} ordered 7-round cached sessions, got {dict(rounds)}')
    return dict(rounds=dict(sorted(rounds.items())), observed_eval_tiles=eval_tiles)



def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('activation_arm', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    directory = args.activation_arm / 'positive-controls'
    inventory = json.loads((directory / 'ordered-frames.json').read_bytes())
    if set(inventory) != set(PROFILES):
        parser.error('require all five admitted fixed-coin receipts')
    report = {}
    for profile, (selector, blocks) in PROFILES.items():
        row = inventory[profile]
        digest = row['native_log_sha256']
        logs = [p.read_bytes() for p in directory.glob(f'{selector}-*/native.log')]
        matched = [raw for raw in logs if sha256(raw).hexdigest() == digest]
        if not row['honest_verified'] or len(matched) != 1:
            parser.error(f'{profile}: require one intact, verified run with log hash {digest}')
        report[profile] = scan(matched[0].decode(), blocks)
        report[profile].update(native_log_sha256=digest, binary_sha256=row['binary_sha256'])
    with args.output.open('x') as output:
        json.dump(report, output, indent=2)
        output.write('\n')
    print('verified actual cache activation on four compact profiles and negative control')


if __name__ == '__main__':
    main()
