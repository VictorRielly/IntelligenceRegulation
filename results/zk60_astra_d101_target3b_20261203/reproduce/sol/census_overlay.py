#!/usr/bin/env python3
"""Stage first-W2 term census for an exact-pinned scratch control or candidate."""

import argparse
import hashlib
import json
from pathlib import Path


CENSUS = """// Diagnostic-only. Compare static geometry with visits from the executing kernel.
pub(super) fn census_first_w2(width: usize, terms: &[Term<'_>], fused: bool, observed: usize) {
    let mut intersections = 0usize;
    let mut tensor_leaves = 0usize;
    let mut full_pairs = 0usize;
    for term in terms {
        let end = term.column + term.len;
        assert!(term.len > 0 && end <= width);
        let active_tile_count = (end - 1) / TILE_WORDS - term.column / TILE_WORDS + 1;
        intersections += active_tile_count;
        if term.point.is_none() || term.len == 1 {
            continue;
        }
        tensor_leaves += term.len;
        for tile in term.column / TILE_WORDS..=(end - 1) / TILE_WORDS {
            let lo = (tile * TILE_WORDS).max(term.column) - term.column;
            let hi = ((tile + 1) * TILE_WORDS).min(end) - term.column;
            full_pairs += (hi / 2).saturating_sub(lo.div_ceil(2));
        }
    }
    let leaf_visits = 2 * full_pairs;
    assert_eq!(observed, if fused { full_pairs } else { 0 }, "first-W2 fusion activation");
    eprintln!(concat!(
        "D101_T3B_FIRST_W2 width={} fused={}",
        " t3b_first_w2_terms={} t3b_first_w2_term_tile_intersections={}",
        " t3b_first_w2_tensor_leaves={} t3b_first_w2_full_sibling_pairs={}",
        " t3b_first_w2_clipped_terminal_singletons={} t3b_first_w2_observed_fused_pairs={}",
        " t3b_first_w2_removed_terminal_visits={}"
    ), width, fused, terms.len(), intersections, tensor_leaves, full_pairs,
       tensor_leaves - leaf_visits, observed, 2 * observed);
}

"""


def replace_one(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"expected one anchor {old!r}")
    return text.replace(old, new)


def overlay(bat: str, kernel: str, candidate: bool) -> tuple[str, str]:
    call = 'bat_kernel::add_terms' + ('::<true>' if candidate else '') + '(&mut weights[..g.a.width], &terms);'
    if candidate:
        changed_bat = replace_one(bat, '        ' + call, '        let observed = ' + call
                                  + '\n        bat_kernel::census_first_w2(g.a.width, &terms, true, observed);')
        kernel = observe_candidate(kernel)
    else:
        changed_bat = replace_one(bat, '        ' + call, '        ' + call
                                  + '\n        bat_kernel::census_first_w2(g.a.width, &terms, false, 0);')
    marker = 'pub(super) fn add_terms'
    changed_kernel = replace_one(kernel, marker, CENSUS + marker)
    return changed_bat, changed_kernel


def observe_candidate(kernel: str) -> str:
    # Counts come from actually executed fuse branches. A simple local
    # count flows back up the recursion and is combined once per tile.
    kernel = replace_one(kernel, '''    dst: &mut [Fp2], skip: usize, span: usize, point: &[Fp2], scale: Fp2,
) {
    if let Some((&x, rest)) = point.split_first() {''',
                         '''    dst: &mut [Fp2], skip: usize, span: usize, point: &[Fp2], scale: Fp2,
) -> usize {
    let mut observed = 0usize;
    if let Some((&x, rest)) = point.split_first() {''')
    kernel = replace_one(kernel, '                *right = right.add(right_scale);\n                return;',
                                  '                *right = right.add(right_scale);\n                return 1;')
    for call in ('add_eq_slice::<FUSE_FINAL>(left, skip, mid, rest, scale.mul(Fp2::ONE.sub(x)));',
                 'add_eq_slice::<FUSE_FINAL>(left, skip, mid, rest, scale.sub(right_scale));',
                 'add_eq_slice::<FUSE_FINAL>(right, skip + split - mid, mid, rest, right_scale);'):
        kernel = replace_one(kernel, call, 'observed += ' + call)
    kernel = replace_one(kernel, '''        dst[0] = dst[0].add(scale);
    }
}

pub(super) fn add_terms<const FUSE_FINAL: bool>(weights: &mut [Fp2], terms: &[Term<'_>]) {''',
                         '''        dst[0] = dst[0].add(scale);
    }
    observed
}

pub(super) fn add_terms<const FUSE_FINAL: bool>(weights: &mut [Fp2], terms: &[Term<'_>]) -> usize {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let observed = AtomicUsize::new(0);''')
    kernel = replace_one(kernel, '    launch_tiles(weights, TILE_WORDS, |tile, dst| {',
                                  '    launch_tiles(weights, TILE_WORDS, |tile, dst| {\n        let mut local = 0usize;')
    call = 'add_eq_slice::<FUSE_FINAL>(range, lo - t.column, t.len, point, t.amount);'
    kernel = replace_one(kernel, call, 'local += ' + call)
    return replace_one(kernel, '''            }
        }
    });
}

#[cfg(test)]
mod tests {''', '''            }
        }
        if local != 0 {
            observed.fetch_add(local, Ordering::Relaxed);
        }
    });
    observed.into_inner()
}

#[cfg(test)]
mod tests {''')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('arm', choices=('parent', 'candidate'))
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--bat-sha256', required=True)
    parser.add_argument('--kernel-sha256', required=True)
    args = parser.parse_args()
    names = ('bat.rs', 'bat_kernel.rs')
    raw = [(args.source / name).read_bytes() for name in names]
    digest = lambda data: hashlib.sha256(data).hexdigest()
    given = [digest(data) for data in raw]
    if given != [args.bat_sha256, args.kernel_sha256]:
        parser.error(f'source digest mismatch: {given}')
    changed = overlay(*(part.decode() for part in raw), args.arm == 'candidate')
    args.output.mkdir()
    for name, data in zip(names, changed, strict=True):
        (args.output / name).write_bytes(data.encode())
    print(json.dumps({name: {'original': orig, 'census': digest(data.encode())}
                      for name, orig, data in zip(names, given, changed, strict=True)}))


if __name__ == '__main__':
    main()
