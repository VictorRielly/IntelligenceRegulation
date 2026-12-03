#!/usr/bin/env python3
"""Generate a separate diagnostic bat.rs from an exact production source pin."""

import argparse
from hashlib import sha256
from pathlib import Path


SOURCE_SHA256 = '4f54141648d170be0eecd9ad5c285373393207ca3a3f5c1f6710963739493b13'
PAIRED = '        bat_kernel::add_terms(&mut weights[..g.a.width], &terms);\n'
OTHER = '    bat_kernel::add_terms(&mut weights[..source.width], &terms);\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='pristine native/bat.rs from the named source pin')
    parser.add_argument('output', type=Path, help='distinct staged output path, initially absent')
    args = parser.parse_args()
    source = args.source.read_bytes()
    digest = sha256(source).hexdigest()
    if digest != SOURCE_SHA256:
        raise SystemExit(f'wrong pristine bat.rs SHA-256: {digest}, expected {SOURCE_SHA256}')
    text = source.decode('utf-8')
    for needle in (PAIRED, OTHER):
        if text.count(needle) != 1:
            raise SystemExit(f'unexpected BAT caller count for {needle.strip()}')
    helper = Path(__file__).with_name('baseline_census.rs.txt').read_text(encoding='utf-8')
    text = text.replace(PAIRED, '        d101_t5_baseline_census(g, self.batch.extent, &terms);\n' + PAIRED)
    text = text.replace(OTHER,
        '    eprintln!("D101_T5_BASELINE path=unpaired eligible=0 width={} activation=0", source.width);\n' + OTHER)
    payload = (text + '\n' + helper).encode('utf-8')
    with args.output.open('xb') as out:
        out.write(payload)
    print(f'D101_T5_BASELINE_SOURCE {digest} {sha256(payload).hexdigest()}')


if __name__ == '__main__':
    main()
