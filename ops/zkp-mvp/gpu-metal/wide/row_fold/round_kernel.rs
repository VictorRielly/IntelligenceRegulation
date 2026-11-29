//! One CPU body for a tile of the sparse first B6b fold.

use super::{eq, Fp2, Weighted};

pub(super) const TERMS_PER_TILE: usize = 8;
const TABLE_LOG: usize = 8;
const TABLE_WORDS: usize = 1 << TABLE_LOG;

pub(super) fn add_partials(mut left: [Fp2; 3], right: [Fp2; 3]) -> [Fp2; 3] {
    for (sum, term) in left.iter_mut().zip(right) {
        *sum = sum.add(term);
    }
    left
}

/// Evaluate the two row restrictions with the same suffix weight table.
/// The table has at most 256 words regardless of the dyadic column width.
fn row_pair(
    term: &Weighted<'_>,
    rows: [usize; 2],
    read: &impl Fn(usize, usize) -> Fp2,
) -> [Fp2; 2] {
    let mut sum = [Fp2::ZERO; 2];
    let Some(point) = term.point else {
        for col in term.column..term.column + term.len {
            for lane in 0..2 {
                sum[lane] = sum[lane].add(read(rows[lane], col));
            }
        }
        return sum;
    };
    let (hi, lo) = point.split_at(point.len().saturating_sub(TABLE_LOG));
    let len_lo = 1 << lo.len();
    let mut weights = [Fp2::ZERO; TABLE_WORDS];
    weights[0] = Fp2::ONE;
    for (bit, &x) in lo.iter().enumerate() {
        let comp = Fp2::ONE.sub(x);
        for i in (0..1 << bit).rev() {
            let w = weights[i];
            weights[2 * i] = w.mul(comp);
            weights[2 * i + 1] = w.mul(x);
        }
    }
    for high in 0..1 << hi.len() {
        let high_weight = eq(hi, high);
        let base = term.column + high * len_lo;
        let mut partial = [Fp2::ZERO; 2];
        for (col, &weight) in weights[..len_lo].iter().enumerate() {
            for lane in 0..2 {
                partial[lane] = partial[lane].add(weight.mul(read(rows[lane], base + col)));
            }
        }
        for lane in 0..2 {
            sum[lane] = sum[lane].add(high_weight.mul(partial[lane]));
        }
    }
    sum
}

pub(super) fn round_tile(
    terms: &[Weighted<'_>],
    prefix: &[Fp2],
    half: usize,
    read: &impl Fn(usize, usize) -> Fp2,
) -> [Fp2; 3] {
    let tail = 2 * half;
    let mut sum = [Fp2::ZERO; 3];
    for term in terms {
        let low = term.row % half;
        let scale = term.coefficient.mul(eq(prefix, term.row / tail));
        let [left, right] = row_pair(term, [low, low + half], read);
        let delta = right.sub(left);
        let monomials = if term.row & half == 0 {
            [left, delta.sub(left), delta.neg()]
        } else {
            [Fp2::ZERO, left, delta]
        };
        sum = add_partials(sum, monomials.map(|m| scale.mul(m)));
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::Fp;

    fn f(a: u64, b: u64) -> Fp2 {
        Fp2::new(Fp::new(a), Fp::new(b))
    }

    #[test]
    fn tabulated_row_pair_matches_frozen_recursive_formula() {
        let read = |row: usize, col: usize| {
            let col = col as u64;
            f(11 + 7 * row as u64 + col, 23 + col * col)
        };
        let coordinates = [Fp2::ZERO, Fp2::ONE, f(29, 13), f(59, 31), f(83, 47),
            f(2, 7), f(3, 11), f(5, 13), f(7, 17), f(11, 19), f(13, 23)];
        for len in 0..=coordinates.len() {
            for point in [Some(&coordinates[..len]), None] {
                let term = Weighted { row: 3, column: 19, point, len: 1 << len, coefficient: f(3, 5) };
                let control = [1, 4].map(|row| match point {
                    Some(p) => super::super::mle_read(p, 0, &mut |i| read(row, term.column + i)),
                    None => (0..term.len).fold(Fp2::ZERO, |s, i| s.add(read(row, term.column + i))),
                });
                assert_eq!(row_pair(&term, [1, 4], &read), control, "point log {len}");
            }
        }
    }

    #[test]
    fn unequal_terms_and_short_final_tile_match_the_frozen_round() {
        let point = [f(2, 3), f(5, 7), f(11, 13), f(17, 19), f(23, 29),
            f(31, 37), f(41, 43), f(47, 53), f(59, 61)];
        let prefix = [f(71, 73)];
        let terms: Vec<_> = (0..2 * TERMS_PER_TILE + 3).map(|i| {
            let log = i % (point.len() + 1);
            Weighted { row: i % 8, column: 17 * i, point: (i % 4 != 0).then_some(&point[..log]),
                len: 1 << log, coefficient: f(i as u64 + 1, 7) }
        }).collect();
        let word = |r: usize, c: usize| f(13 + r as u64 + c as u64, 11 + (r * c) as u64);
        let half = 2;
        let mut old = [Fp2::ZERO; 3];
        for t in &terms {
            let read = |row| match t.point {
                Some(p) => super::super::mle_read(p, 0, &mut |i| word(row, t.column + i)),
                None => (0..t.len).fold(Fp2::ZERO, |s, i| s.add(word(row, t.column + i))),
            };
            let low = t.row % half;
            let left = read(low);
            let delta = read(low + half).sub(left);
            let scale = t.coefficient.mul(eq(&prefix, t.row / (2 * half)));
            let m = if t.row & half == 0 { [left, delta.sub(left), delta.neg()] }
                else { [Fp2::ZERO, left, delta] };
            for (dst, m) in old.iter_mut().zip(m) {
                *dst = dst.add(scale.mul(m));
            }
        }
        let body = |i: usize| {
            let start = i * TERMS_PER_TILE;
            let end = (start + TERMS_PER_TILE).min(terms.len());
            round_tile(&terms[start..end], &prefix, half, &word)
        };
        let tiles = terms.len().div_ceil(TERMS_PER_TILE);
        #[cfg(feature = "native")]
        let got = zkp_core::kernel::launch_reduce(tiles, body, add_partials, [Fp2::ZERO; 3]);
        #[cfg(not(feature = "native"))]
        let got = (0..tiles).map(body).fold([Fp2::ZERO; 3], add_partials);
        assert_eq!(got, old);
    }
}
