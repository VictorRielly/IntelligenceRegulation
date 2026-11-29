//! D84 W2 batching kernels shared by prover and CPU verifier.

use super::{Fp, Fp2, NttTables};
use zkp_core::kernel::launch_tiles;

const TILE_WORDS: usize = 1 << 12;

pub(super) fn generator_message(
    message: &mut [Fp2],
    scratch: &mut [Fp],
    pairs: &[(usize, Fp2, Fp2)],
    ntt: &NttTables,
    coset: Fp,
) {
    let domain = scratch.len() / 2;
    // Each lane accumulates the same ordered duplicate positions as before.
    // The caller gives a fresh zeroed two-lane scratch buffer.
    launch_tiles(scratch, domain, |lane, tile| {
        for &(at, a, _) in pairs {
            let v = if lane == 0 { a.c0 } else { a.c1 };
            tile[at] = tile[at].add(v);
        }
        ntt.forward(tile);
    });
    let (re, im) = scratch.split_at(domain);
    launch_tiles(message, TILE_WORDS, |tile, dst| {
        let start = tile * TILE_WORDS;
        let mut h = coset.pow(start as u64);
        for (i, cell) in dst.iter_mut().enumerate() {
            *cell = Fp2::new(re[start + i].mul(h), im[start + i].mul(h));
            h = h.mul(coset);
        }
    });
}

pub(super) struct Term<'a> {
    pub(super) column: usize,
    pub(super) len: usize,
    pub(super) point: Option<&'a [Fp2]>,
    pub(super) amount: Fp2,
}

/// Intersect one dyadic tensor with the current output tile. Follow exactly
/// the frozen MSB-first recursion, skipping subtrees outside `[skip, end)`.
/// This initializes no per-term dense vector and never touches another tile.
fn add_eq_slice(dst: &mut [Fp2], skip: usize, span: usize, point: &[Fp2], scale: Fp2) {
    if let Some((&x, rest)) = point.split_first() {
        let mid = span / 2;
        let split = mid.saturating_sub(skip).min(dst.len());
        let (left, right) = dst.split_at_mut(split);
        if !left.is_empty() {
            add_eq_slice(left, skip, mid, rest, scale.mul(Fp2::ONE.sub(x)));
        }
        if !right.is_empty() {
            add_eq_slice(right, skip + split - mid, mid, rest, scale.mul(x));
        }
    } else {
        debug_assert_eq!((span, skip, dst.len()), (1, 0, 1));
        dst[0] = dst[0].add(scale);
    }
}

pub(super) fn add_terms(weights: &mut [Fp2], terms: &[Term<'_>]) {
    debug_assert!(terms.iter().all(|t| t.column + t.len <= weights.len()
        && t.point.is_none_or(|point| t.len == 1 << point.len())));
    launch_tiles(weights, TILE_WORDS, |tile, dst| {
        let start = tile * TILE_WORDS;
        let end = start + dst.len();
        for t in terms {
            let lo = start.max(t.column);
            let hi = end.min(t.column + t.len);
            if lo >= hi {
                continue;
            }
            let range = &mut dst[lo - start..hi - start];
            if let Some(point) = t.point {
                add_eq_slice(range, lo - t.column, t.len, point, t.amount);
            } else {
                for x in range {
                    *x = x.add(t.amount);
                }
            }
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{eq, field::Fp};

    #[test]
    fn two_lanes_and_tiled_coset_match_frozen_generator_with_duplicate_draws() {
        let domain = 1 << 13;
        let ntt = NttTables::new(13);
        let coset = Fp::new(7);
        let f = |x, y| Fp2::new(Fp::new(x), Fp::new(y));
        let pairs = [(0, f(5, 7), Fp2::ONE), (71, f(13, 19), Fp2::ZERO),
            (71, f(23, 29), f(31, 37)), (domain - 1, f(41, 43), f(47, 53))];
        let mut tiled = vec![Fp2::ZERO; TILE_WORDS + 23];
        let mut expected = tiled.clone();
        for lane in 0..2 {
            let mut row = vec![Fp::ZERO; domain];
            for &(at, a, _) in &pairs {
                row[at] = row[at].add(if lane == 0 { a.c0 } else { a.c1 });
            }
            ntt.forward(&mut row);
            let mut h = Fp::ONE;
            for (dst, v) in expected.iter_mut().zip(row) {
                if lane == 0 { dst.c0 = v.mul(h); } else { dst.c1 = v.mul(h); }
                h = h.mul(coset);
            }
        }
        generator_message(&mut tiled, &mut vec![Fp::ZERO; 2 * domain], &pairs, &ntt, coset);
        assert_eq!(tiled, expected);
    }

    #[test]
    fn w2_candidate_tiles_equal_frozen_tensor_with_overlap_and_short_tail() {
        let f = |x, y| Fp2::new(Fp::new(x), Fp::new(y));
        let point = [f(71, 3), Fp2::ZERO, f(9, 15), f(23, 29), Fp2::ONE,
            f(11, 7), f(19, 81), f(13, 17), f(7, 33), f(61, 19), f(27, 31), f(37, 41), f(43, 47)];
        let terms = [
            Term { column: 17, len: 1 << 13, point: Some(&point), amount: f(5, 7) },
            Term { column: TILE_WORDS - 9, len: 16, point: Some(&point[..4]), amount: f(31, 37) },
            Term { column: TILE_WORDS, len: 1 << 12, point: None, amount: f(53, 59) },
            Term { column: 2 * TILE_WORDS + 16, len: 1, point: Some(&[]), amount: f(61, 83) },
        ];
        let mut got: Vec<_> = (0..2 * TILE_WORDS + 33).map(|i| f(i as u64, (11 * i) as u64)).collect();
        let mut expected = got.clone();
        for t in &terms {
            for (i, x) in expected[t.column..t.column + t.len].iter_mut().enumerate() {
                let w = t.point.map_or(Fp2::ONE, |p| eq(p, i));
                *x = x.add(t.amount.mul(w));
            }
        }
        add_terms(&mut got, &terms);
        assert_eq!(got, expected);
    }
}
