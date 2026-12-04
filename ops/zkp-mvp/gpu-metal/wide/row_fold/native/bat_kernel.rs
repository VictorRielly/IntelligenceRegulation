//! D84 W2 batching kernels shared by prover and CPU verifier.

// `bat.rs` no longer imports the encoder; take it from `native`, where it is defined.
use super::super::CpuTiledRowEncoder;
use super::{Error, Fp, Fp2, NttTables, WideRowEncoder};
use zkp_core::kernel::launch_tiles;

const TILE_WORDS: usize = 1 << 12;
const PARALLEL_BAT_LOG: u32 = 16;
const SUFFIX_LOG: usize = 8;
const MICROTILE_WORDS: usize = 1 << SUFFIX_LOG;
const MICROTILES_PER_TILE: usize = TILE_WORDS / MICROTILE_WORDS;
const MAX_GROUPS: usize = 32;
const UNGROUPED: u8 = u8::MAX;

// Test-only dispatch evidence is local to the caller thread. Neither a
// different Rust test nor one of the Rayon tile workers can increment it.
#[cfg(test)]
thread_local! {
    static PATH_CALLS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
pub(super) fn take_path_calls() -> (usize, usize) {
    PATH_CALLS.with(|counts| counts.replace((0, 0)))
}

#[cfg(test)]
fn generator_message(
    message: &mut [Fp2],
    scratch: &mut [Fp],
    pairs: &[(usize, Fp2, Fp2)],
    ntt: &NttTables,
    coset: Fp,
) -> Result<(), Error> {
    let domain = scratch.len() / 2;
    if scratch.len() != 2 * domain || !domain.is_power_of_two() {
        return Err(Error::Geometry);
    }
    generator_message_with(
        message,
        scratch,
        domain.trailing_zeros(),
        pairs,
        ntt,
        coset,
        None,
    )
}

pub(super) fn generator_message_with(
    message: &mut [Fp2],
    scratch: &mut [Fp],
    row_log: u32,
    pairs: &[(usize, Fp2, Fp2)],
    ntt: &NttTables,
    coset: Fp,
    encoder: Option<&dyn WideRowEncoder>,
) -> Result<(), Error> {
    let domain = 1usize.checked_shl(row_log).ok_or(Error::Geometry)?;
    if row_log > ntt.max_log
        || scratch.len() != 2 * domain
        || message.len() > domain
        || pairs.iter().any(|&(at, _, _)| at >= domain)
    {
        return Err(Error::Geometry);
    }
    // Use the same accumulation order for repeated positions in both lanes.
    // For large builtin CPU BATs, scatter directly into the bit-reversed
    // coefficient slots. An explicit encoder (including the prover's
    // Metal path) continues to receive the original natural input layout.
    let parallel_cpu = encoder.is_none() && row_log >= PARALLEL_BAT_LOG;
    launch_tiles(scratch, domain, |lane, tile| {
        for &(at, a, _) in pairs {
            let v = if lane == 0 { a.c0 } else { a.c1 };
            let slot = if parallel_cpu {
                at.reverse_bits() >> (usize::BITS - row_log)
            } else {
                at
            };
            tile[slot] = tile[slot].add(v);
        }
    });
    if parallel_cpu {
        ntt.forward_bit_reversed_rows_parallel(scratch, row_log);
    } else {
        encoder.unwrap_or(&CpuTiledRowEncoder)
            .forward_rows(scratch, row_log, ntt)
            .map_err(|_| Error::Backend)?;
    }
    let (re, im) = scratch.split_at(domain);
    launch_tiles(message, TILE_WORDS, |tile, dst| {
        let start = tile * TILE_WORDS;
        let mut h = coset.pow(start as u64);
        for (i, cell) in dst.iter_mut().enumerate() {
            *cell = Fp2::new(re[start + i].mul(h), im[start + i].mul(h));
            h = h.mul(coset);
        }
    });
    Ok(())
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
        if right.is_empty() {
            if !left.is_empty() {
                add_eq_slice(left, skip, mid, rest, scale.mul(Fp2::ONE.sub(x)));
            }
        } else {
            let right_scale = scale.mul(x);
            if !left.is_empty() {
                // scale * (1 - x) = scale - scale * x in the exact field.
                // Share the product only when the tile needs both children.
                add_eq_slice(left, skip, mid, rest, scale.sub(right_scale));
            }
            add_eq_slice(right, skip + split - mid, mid, rest, right_scale);
        }
    } else {
        debug_assert_eq!((span, skip, dst.len()), (1, 0, 1));
        dst[0] = dst[0].add(scale);
    }
}

pub(super) fn add_terms(weights: &mut [Fp2], terms: &[Term<'_>]) {
    #[cfg(test)]
    PATH_CALLS.with(|counts| {
        let (legacy, grouped) = counts.get();
        counts.set((legacy + 1, grouped));
    });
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

/// Combine the scales of terms sharing an exact suffix in the same physical
/// microtile. Only the paired first BAT calls this. Check all grouping support
/// before writing anything so a declining call uses the original path in full.
pub(super) fn try_add_grouped_terms(weights: &mut [Fp2], terms: &[Term<'_>]) -> bool {
    #[cfg(test)]
    PATH_CALLS.with(|counts| {
        let (legacy, grouped) = counts.get();
        counts.set((legacy, grouped + 1));
    });
    if weights.len() % TILE_WORDS != 0 {
        return false;
    }
    let mut keys: Vec<&[Fp2]> = Vec::with_capacity(MAX_GROUPS);
    let mut groups = Vec::with_capacity(terms.len());
    let mut shared = false;
    for t in terms {
        let Some(end) = t.column.checked_add(t.len) else { return false };
        if end > weights.len() {
            return false;
        }
        let group = if let Some(point) = t.point {
            if point.len() >= usize::BITS as usize || 1usize << point.len() != t.len {
                return false;
            }
            if point.len() < SUFFIX_LOG {
                UNGROUPED
            } else {
                if t.column % t.len != 0 {
                    return false;
                }
                let suffix = &point[point.len() - SUFFIX_LOG..];
                if let Some(i) = keys.iter().position(|key| *key == suffix) {
                    shared = true;
                    i as u8
                } else {
                    if keys.len() == MAX_GROUPS {
                        return false;
                    }
                    let i = keys.len();
                    keys.push(suffix);
                    i as u8
                }
            }
        } else {
            UNGROUPED
        };
        groups.push(group);
    }
    if !shared {
        return false;
    }

    launch_tiles(weights, TILE_WORDS, |tile, dst| {
        add_grouped_tile(dst, tile * TILE_WORDS, terms, &groups, &keys);
    });
    true
}

/// `dst` is a disjoint full tile. A preflighted group has one exact key per
/// group ID and spans an aligned whole number of microtiles. Use the existing
/// high prefix traversal on the scale array itself: its leaves are the high
/// weights, not yet the leaves of the original full tensor.
fn add_grouped_tile(dst: &mut [Fp2], start: usize, terms: &[Term<'_>], groups: &[u8], keys: &[&[Fp2]]) {
    let end = start + dst.len();
    let mut scales = [[Fp2::ZERO; MICROTILES_PER_TILE]; MAX_GROUPS];
    let mut i = 0;
    while i < terms.len() {
        let t = &terms[i];
        let group = groups[i];
        i += 1;
        let lo = start.max(t.column);
        let hi = end.min(t.column + t.len);
        if lo >= hi {
            continue;
        }
        if group != UNGROUPED {
            let point = t.point.expect("preflight mapped a long evaluation term");
            let high = &point[..point.len() - SUFFIX_LOG];
            let group = group as usize;
            add_eq_slice(
                &mut scales[group][(lo - start) / MICROTILE_WORDS..(hi - start) / MICROTILE_WORDS],
                (lo - t.column) / MICROTILE_WORDS,
                t.len / MICROTILE_WORDS,
                high,
                t.amount,
            );
        } else {
            let range = &mut dst[lo - start..hi - start];
            if let Some(point) = t.point {
                add_eq_slice(range, lo - t.column, t.len, point, t.amount);
            } else {
                let mut j = 0;
                while j < range.len() {
                    range[j] = range[j].add(t.amount);
                    j += 1;
                }
            }
        }
    }
    let mut g = 0;
    while g < keys.len() {
        let mut b = 0;
        while b < MICROTILES_PER_TILE {
            let scale = scales[g][b];
            if !scale.is_zero() {
                add_eq_slice(
                    &mut dst[b * MICROTILE_WORDS..(b + 1) * MICROTILE_WORDS],
                    0,
                    MICROTILE_WORDS,
                    keys[g],
                    scale,
                );
            }
            b += 1;
        }
        g += 1;
    }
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
        let pairs = [
            (0, f(5, 7), Fp2::ONE),
            (71, f(13, 19), Fp2::ZERO),
            (71, f(23, 29), f(31, 37)),
            (domain - 1, f(41, 43), f(47, 53)),
        ];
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
        generator_message(&mut tiled, &mut vec![Fp::ZERO; 2 * domain], &pairs, &ntt, coset).unwrap();
        assert_eq!(tiled, expected);
    }

    #[test]
    fn generator_message_with_propagates_backend_error_and_validates_geometry() {
        use crate::row_fold::native::WideEncodeError;
        struct FailingEncoder;
        impl WideRowEncoder for FailingEncoder {
            fn forward_rows(
                &self,
                _coeff_rows: &mut [Fp],
                _row_log: u32,
                _ntt: &NttTables,
            ) -> Result<(), WideEncodeError> {
                Err(WideEncodeError("injected failure".into()))
            }
        }
        let row_log = 6u32;
        let domain = 1usize << row_log;
        let ntt = NttTables::new(row_log);
        let f = |x, y| Fp2::new(Fp::new(x), Fp::new(y));
        let pairs = [(3, f(5, 7), Fp2::ONE), (domain - 1, f(11, 13), Fp2::ZERO)];
        let mut out = vec![Fp2::ZERO; 32];
        let mut scratch = vec![Fp::ZERO; 2 * domain];
        assert_eq!(
            generator_message_with(&mut out, &mut scratch, row_log, &pairs, &ntt, Fp::new(7), Some(&FailingEncoder)),
            Err(Error::Backend)
        );
        assert_eq!(
            generator_message_with(
                &mut out,
                &mut vec![Fp::ZERO; 2 * domain - 1],
                row_log,
                &pairs,
                &ntt,
                Fp::new(7),
                Some(&CpuTiledRowEncoder),
            ),
            Err(Error::Geometry)
        );
        assert_eq!(
            generator_message_with(
                &mut out,
                &mut vec![Fp::ZERO; 2 * domain],
                row_log + 1,
                &pairs,
                &ntt,
                Fp::new(7),
                Some(&CpuTiledRowEncoder),
            ),
            Err(Error::Geometry)
        );
        assert_eq!(
            generator_message_with(
                &mut out,
                &mut vec![Fp::ZERO; 2 * domain],
                row_log,
                &[(domain, f(1, 2), Fp2::ONE)],
                &ntt,
                Fp::new(7),
                Some(&CpuTiledRowEncoder),
            ),
            Err(Error::Geometry)
        );
    }

    #[test]
    fn generator_message_with_custom_encoder_matches_tiled_cpu() {
        use crate::row_fold::native::{CpuWideRowEncoder, WideEncodeError};
        use std::sync::atomic::{AtomicUsize, Ordering};
        struct CountingEncoder(AtomicUsize);
        impl WideRowEncoder for CountingEncoder {
            fn forward_rows(
                &self,
                coeff_rows: &mut [Fp],
                row_log: u32,
                ntt: &NttTables,
            ) -> Result<(), WideEncodeError> {
                self.0.fetch_add(1, Ordering::Relaxed);
                CpuWideRowEncoder.forward_rows(coeff_rows, row_log, ntt)
            }
        }
        let row_log = PARALLEL_BAT_LOG;
        let domain = 1usize << row_log;
        let ntt = NttTables::new(row_log);
        let coset = Fp::new(7);
        let f = |x, y| Fp2::new(Fp::new(x), Fp::new(y));
        let pairs = [
            (0, f(5, 7), Fp2::ONE),
            (71, f(13, 19), Fp2::ZERO),
            (71, f(23, 29), f(31, 37)),
            (domain - 1, f(41, 43), f(47, 53)),
        ];
        let mut expected = vec![Fp2::ZERO; TILE_WORDS + 23];
        let mut got = expected.clone();
        generator_message(&mut expected, &mut vec![Fp::ZERO; 2 * domain], &pairs, &ntt, coset).unwrap();
        let enc = CountingEncoder(AtomicUsize::new(0));
        generator_message_with(
            &mut got,
            &mut vec![Fp::ZERO; 2 * domain],
            row_log,
            &pairs,
            &ntt,
            coset,
            Some(&enc),
        )
        .unwrap();
        assert_eq!(enc.0.load(Ordering::Relaxed), 1);
        assert_eq!(got, expected);
    }

    // The previous clipped recursion is deliberately kept independent of
    // add_eq_slice. It computes the two child weights with separate products.
    fn frozen_add_eq_slice(dst: &mut [Fp2], skip: usize, span: usize, point: &[Fp2], scale: Fp2) {
        if let Some((&x, rest)) = point.split_first() {
            let mid = span / 2;
            let split = mid.saturating_sub(skip).min(dst.len());
            let (left, right) = dst.split_at_mut(split);
            if !left.is_empty() {
                frozen_add_eq_slice(left, skip, mid, rest, scale.mul(Fp2::ONE.sub(x)));
            }
            if !right.is_empty() {
                frozen_add_eq_slice(right, skip + split - mid, mid, rest, scale.mul(x));
            }
        } else {
            assert_eq!((span, skip, dst.len()), (1, 0, 1));
            dst[0] = dst[0].add(scale);
        }
    }

    #[test]
    fn shared_child_product_matches_the_previous_clipped_recursion() {
        const P: u64 = crate::field::P;
        let f = |x, y| Fp2::new(Fp::new(x), Fp::new(y));
        let point = [
            f(P - 1, P - 2), Fp2::ZERO, f(11, 923), Fp2::ONE,
            f(P - 23, 702), f(35, P - 35),
        ];
        for log in 0..=point.len() {
            let n = 1 << log;
            for scale in [Fp2::ZERO, Fp2::ONE, f(123_456_789, P - 14)] {
                for first in 0..n {
                    for end in first + 1..=n {
                        let mut got: Vec<_> = (first..end)
                            .map(|i| f(P - 1 - i as u64, 7 * i as u64))
                            .collect();
                        let mut expected = got.clone();
                        frozen_add_eq_slice(&mut expected, first, n, &point[..log], scale);
                        add_eq_slice(&mut got, first, n, &point[..log], scale);
                        assert_eq!(got, expected, "log {log}, range {first}..{end}, scale {scale:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn w2_candidate_tiles_equal_frozen_tensor_with_overlap_and_short_tail() {
        let f = |x, y| Fp2::new(Fp::new(x), Fp::new(y));
        let point = [f(71, 3), Fp2::ZERO, f(9, 15), f(23, 29), Fp2::ONE,
            f(11, 7), f(19, 81), f(13, 17), f(7, 33), f(61, 19), f(27, 31), f(37, 41), f(43, 47)];
        let terms = [
            Term { column: 17, len: 1 << 13, point: Some(&point), amount: f(5, 7) },
            Term { column: 17, len: 1 << 13, point: Some(&point), amount: f(41, 43) },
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

    #[test]
    fn t5_grouped_suffix_matches_reference_across_tiles_and_cancellation() {
        const P: u64 = crate::field::P;
        let f = |x, y| Fp2::new(Fp::new(x), Fp::new(y));
        let s = [f(P-1, 91), f(5, 17), Fp2::ONE, f(11, P-5),
                 f(13, 37), f(19, 29), Fp2::ZERO, f(31, 7)];
        let mut s_other = s;
        s_other[0].c1 = Fp::new(92); // even a difference in one second limb must not group
        let mut long = vec![f(3, P-2), f(34, 101), f(43, 13), f(53, 59), f(61, 67)];
        long.extend_from_slice(&s);
        let mut medium = vec![f(P-8, 13), f(5, 23), f(7, 43), f(11, 47)];
        medium.extend_from_slice(&s);
        let scale = f(P-17, 67);
        let terms = [
            Term { column: 0, len: 2*TILE_WORDS, point: Some(&long), amount: f(2, P-2) },
            Term { column: TILE_WORDS, len: TILE_WORDS, point: Some(&medium), amount: f(41, 19) },
            Term { column: 256, len: 256, point: Some(&s_other), amount: f(5, 71) },
            Term { column: 256, len: 256, point: Some(&s), amount: f(37, 73) },
            Term { column: 2*TILE_WORDS, len: 256, point: Some(&s), amount: scale },
            Term { column: 2*TILE_WORDS, len: 256, point: Some(&s), amount: Fp2::ZERO.sub(scale) },
            Term { column: TILE_WORDS - 17, len: 128, point: Some(&s[..7]), amount: f(17, P-83) },
            Term { column: TILE_WORDS - 35, len: 107, point: None, amount: f(P-8, 47) },
            Term { column: 2*TILE_WORDS + 7, len: 1, point: Some(&[]), amount: f(5, 11) },
        ];
        let initial: Vec<_> = (0..3*TILE_WORDS).map(|i| f(P-1-i as u64, 11*i as u64)).collect();
        let mut expected = initial.clone();
        for t in &terms {
            for (i, cell) in expected[t.column..t.column+t.len].iter_mut().enumerate() {
                let weight = t.point.map_or(Fp2::ONE, |p| eq(p, i));
                *cell = cell.add(t.amount.mul(weight));
            }
        }
        for workers in [1, 3, 8] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            pool.install(|| {
                let mut legacy = initial.clone();
                add_terms(&mut legacy, &terms);
                assert_eq!(legacy, expected, "old path with {workers} workers");
                let mut got = initial.clone();
                assert!(try_add_grouped_terms(&mut got, &terms));
                assert_eq!(got, expected, "grouped path with {workers} workers");
            });
        }
    }

    #[test]
    fn t5_preflight_declines_without_writing_and_preserves_legacy_fallback() {
        let s = [Fp2::ONE; SUFFIX_LOG];
        let a = Fp2::new(Fp::new(13), Fp::new(17));
        let initial = vec![a; TILE_WORDS];
        let misaligned = [
            Term { column: 0, len: MICROTILE_WORDS, point: Some(&s), amount: a },
            Term { column: 1, len: MICROTILE_WORDS, point: Some(&s), amount: a },
        ];
        let mut got = initial.clone();
        assert!(!try_add_grouped_terms(&mut got, &misaligned));
        assert_eq!(got, initial);
        add_terms(&mut got, &misaligned);
        let mut expected = initial.clone();
        expected[MICROTILE_WORDS - 1] = expected[MICROTILE_WORDS - 1].add(a);
        expected[MICROTILE_WORDS] = expected[MICROTILE_WORDS].add(a);
        assert_eq!(got, expected);

        let mut keys = vec![s; MAX_GROUPS + 1];
        for (i, point) in keys.iter_mut().enumerate() {
            point[0].c1 = Fp::new(i as u64);
        }
        let too_many: Vec<_> = std::iter::once(&keys[0]).chain(keys.iter()).map(|key| Term {
            column: 0, len: MICROTILE_WORDS, point: Some(key), amount: a,
        }).collect();
        let mut got = initial.clone();
        assert!(!try_add_grouped_terms(&mut got, &too_many));
        assert_eq!(got, initial);

        let repeated = [
            Term { column: 0, len: MICROTILE_WORDS, point: Some(&s), amount: a },
            Term { column: 0, len: MICROTILE_WORDS, point: Some(&s), amount: a },
        ];
        assert!(!try_add_grouped_terms(&mut got[..TILE_WORDS-1], &repeated));
        assert_eq!(got, initial);
    }

    #[test]
    fn t5_bad_bounds_and_dyadic_terms_decline_before_any_weight_write() {
        let s = [Fp2::ZERO; SUFFIX_LOG];
        let wide = [Fp2::ONE; SUFFIX_LOG + 1];
        let a = Fp2::new(Fp::new(19), Fp::new(31));
        let initial = vec![a; TILE_WORDS];
        let cases = [
            ("past last weight", Term { column: TILE_WORDS, len: MICROTILE_WORDS, point: Some(&s), amount: a }),
            ("point dimension disagrees with interval", Term { column: 0, len: 2*MICROTILE_WORDS, point: Some(&s), amount: a }),
            ("256-aligned but not aligned to its own len", Term { column: MICROTILE_WORDS, len: 2*MICROTILE_WORDS, point: Some(&wide), amount: a }),
        ];
        for (case, bad) in cases {
            // The prefix is otherwise admissible, so this cannot pass by
            // accidentally exercising the independent no-shared-key refusal.
            let terms = [
                Term { column: 0, len: MICROTILE_WORDS, point: Some(&s), amount: a },
                Term { column: 0, len: MICROTILE_WORDS, point: Some(&s), amount: a },
                bad,
            ];
            let mut got = initial.clone();
            assert!(!try_add_grouped_terms(&mut got, &terms), "{case}");
            assert_eq!(got, initial, "{case} must decline atomically");
        }
    }

}
