#!/usr/bin/env python3
"""Parity-only native activation overlay. Never use its output for timing."""

import argparse
from hashlib import sha256
from pathlib import Path


def once(src, old, new):
    if src.count(old) != 1:
        raise ValueError(f'expected one exact source anchor: {old[:180]!r}')
    return src.replace(old, new)


def kernel(src):
    src = once(src, '''    launch_tiles(weights, TILE_WORDS, |tile, dst| {
        add_grouped_tile(dst, tile * TILE_WORDS, terms, &groups, &keys);
    });
    true
}''', '''    use std::sync::atomic::{AtomicUsize, Ordering};
    let totals = [const { AtomicUsize::new(0) }; 4];
    launch_tiles(weights, TILE_WORDS, |tile, dst| {
        let counts = add_grouped_tile(dst, tile * TILE_WORDS, terms, &groups, &keys);
        for (total, n) in totals.iter().zip(counts) {
            total.fetch_add(n, Ordering::Relaxed);
        }
    });
    let [deposits, occupied, flushes, zeroes] = totals.map(|a| a.into_inner());
    assert_eq!(occupied, flushes + zeroes);
    eprintln!("D101_T5_ACTUAL keys={} deposits={} occupied={} flushes={} zero_skips={} redundant={}",
        keys.len(), deposits, occupied, flushes, zeroes, deposits - occupied);
    true
}''')
    src = once(src, '''fn add_grouped_tile(dst: &mut [Fp2], start: usize, terms: &[Term<'_>], groups: &[u8], keys: &[&[Fp2]]) {
    let end = start + dst.len();
    let mut scales = [[Fp2::ZERO; MICROTILES_PER_TILE]; MAX_GROUPS];''', '''fn add_grouped_tile(dst: &mut [Fp2], start: usize, terms: &[Term<'_>], groups: &[u8], keys: &[&[Fp2]]) -> [usize; 4] {
    let end = start + dst.len();
    let mut scales = [[Fp2::ZERO; MICROTILES_PER_TILE]; MAX_GROUPS];
    let mut touched = [[false; MICROTILES_PER_TILE]; MAX_GROUPS];
    let (mut deposits, mut occupied, mut flushes, mut zeroes) = (0, 0, 0, 0);''')
    src = once(src, '''                t.len / MICROTILE_WORDS,
                high,
                t.amount,
            );
        } else {''', '''                t.len / MICROTILE_WORDS,
                high,
                t.amount,
            );
            let from = (lo - start) / MICROTILE_WORDS;
            let to = (hi - start) / MICROTILE_WORDS;
            for slot in &mut touched[group][from..to] {
                deposits += 1;
                if !*slot {
                    occupied += 1;
                    *slot = true;
                }
            }
        } else {''')
    return once(src, '''                    keys[g],
                    scale,
                );
            }
            b += 1;
        }
        g += 1;
    }
}''', '''                    keys[g],
                    scale,
                );
                assert!(touched[g][b]);
                flushes += 1;
            } else if touched[g][b] {
                zeroes += 1;
            }
            b += 1;
        }
        g += 1;
    }
    [deposits, occupied, flushes, zeroes]
}''')


def caller(src):
    src = once(src,
        '        if !(installed && bat_kernel::try_add_grouped_terms(&mut weights[..g.a.width], &terms)) {\n',
        '        let active = installed && bat_kernel::try_add_grouped_terms(&mut weights[..g.a.width], &terms);\n'
        '        eprintln!("D101_T5_ROUTE path=paired installed={} active={}", installed as u8, active as u8);\n'
        '        if !active {\n')
    old = '    bat_kernel::add_terms(&mut weights[..source.width], &terms);\n'
    return once(src, old, '    eprintln!("D101_T5_ROUTE path=unpaired installed=0 active=0");\n' + old)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('native_dir', type=Path, help='candidate directory containing clean bat.rs and bat_kernel.rs')
    ap.add_argument('outdir', type=Path, help='separate empty diagnostic output directory')
    ap.add_argument('--bat-sha', required=True)
    ap.add_argument('--kernel-sha', required=True)
    a = ap.parse_args()
    if not a.outdir.is_dir() or any(a.outdir.iterdir()):
        raise SystemExit('diagnostic output directory must already exist and be empty')
    files = {}
    for name, transform, expected in [('bat.rs', caller, a.bat_sha),
                                      ('bat_kernel.rs', kernel, a.kernel_sha)]:
        raw = (a.native_dir / name).read_bytes()
        actual = sha256(raw).hexdigest()
        if actual != expected:
            raise SystemExit(f'{name}: expected {expected}, got {actual}')
        files[name] = transform(raw.decode()).encode()
    for name, data in files.items():
        with (a.outdir/name).open('xb') as out:
            out.write(data)
        print(name, sha256(data).hexdigest())


if __name__ == '__main__':
    main()
