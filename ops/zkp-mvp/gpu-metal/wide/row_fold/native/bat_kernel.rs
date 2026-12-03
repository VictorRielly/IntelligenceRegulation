//! D84 W2 batching kernels shared by prover and CPU verifier.

// `bat.rs` no longer imports the encoder; take it from `native`, where it is defined.
use super::super::CpuTiledRowEncoder;
use super::{Error, Fp, Fp2, NttTables, WideRowEncoder};
use zkp_core::kernel::launch_tiles;

const TILE_WORDS: usize = 1 << 12;
const PARALLEL_BAT_LOG: u32 = 16;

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
}
