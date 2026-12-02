//! Radix-2 NTT over F_p (iterative Cooley-Tukey, in place, bit-reversed
//! input ordering handled internally) and the Reed-Solomon row encoder
//! used by the Ligero-class commitment: a row of `n` coefficients is
//! evaluated at the `n * inv_rate` roots of unity (zero-padded NTT).

use crate::field::Fp;
use rayon::prelude::*;

/// Precomputed twiddles for NTTs of size <= 2^max_log.
pub struct NttTables {
    pub max_log: u32,
    /// roots[k] = omega_{2^k}, k = 0..=max_log
    pub roots: Vec<Fp>,
    pub inv_roots: Vec<Fp>,
    /// Per level twiddles for the largest size, laid out for the size-2^max_log transform;
    /// smaller transforms use strides.
    twiddles: Vec<Fp>,
    inv_twiddles: Vec<Fp>,
}

impl NttTables {
    pub fn new(max_log: u32) -> NttTables {
        let mut roots = Vec::with_capacity(max_log as usize + 1);
        let mut inv_roots = Vec::with_capacity(max_log as usize + 1);
        for k in 0..=max_log {
            let r = Fp::two_adic_root(k);
            roots.push(r);
            inv_roots.push(r.inv());
        }
        let n = 1usize << max_log;
        let half = n / 2;
        let w = roots[max_log as usize];
        let wi = inv_roots[max_log as usize];
        let mut twiddles = Vec::with_capacity(half.max(1));
        let mut inv_twiddles = Vec::with_capacity(half.max(1));
        let mut cur = Fp::ONE;
        let mut curi = Fp::ONE;
        for _ in 0..half.max(1) {
            twiddles.push(cur);
            inv_twiddles.push(curi);
            cur = cur.mul(w);
            curi = curi.mul(wi);
        }
        NttTables { max_log, roots, inv_roots, twiddles, inv_twiddles }
    }

    /// [UPERF3-XX] The per-level twiddle tables (forward, inverse) of the
    /// size-2^max_log transform, as `transform` indexes them
    /// (tw[k * (max_n / len)]); the device NTT uploads these once.
    pub fn twiddle_tables(&self) -> (&[Fp], &[Fp]) {
        (&self.twiddles, &self.inv_twiddles)
    }

    /// In-place forward NTT of `a` (length 2^log_n): coefficients -> evaluations
    /// at omega^i, i = 0..n (natural order).
    pub fn forward(&self, a: &mut [Fp]) {
        self.transform(a, false);
    }

    /// In-place inverse NTT: evaluations -> coefficients.
    pub fn inverse(&self, a: &mut [Fp]) {
        self.transform(a, true);
        let n = a.len() as u64;
        let ninv = Fp::new(n).inv();
        for v in a.iter_mut() {
            *v = v.mul(ninv);
        }
    }

    fn transform(&self, a: &mut [Fp], inverse: bool) {
        let n = a.len();
        assert!(n.is_power_of_two());
        let log_n = n.trailing_zeros();
        assert!(log_n <= self.max_log, "ntt size 2^{log_n} exceeds tables (2^{})", self.max_log);
        if n == 1 { return; }
        // bit reversal
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 {
                j ^= bit;
                bit >>= 1;
            }
            j |= bit;
            if i < j {
                a.swap(i, j);
            }
        }
        let tw = if inverse { &self.inv_twiddles } else { &self.twiddles };
        let max_n = 1usize << self.max_log;
        let mut len = 2usize;
        while len <= n {
            let half = len / 2;
            let stride = max_n / len; // twiddle stride in the max-size table
            let mut i = 0;
            while i < n {
                let (lo, hi) = a[i..i + len].split_at_mut(half);
                for k in 0..half {
                    let w = tw[k * stride];
                    let u = lo[k];
                    let v = hi[k].mul(w);
                    lo[k] = u.add(v);
                    hi[k] = u.sub(v);
                }
                i += len;
            }
            len <<= 1;
        }
    }

    /// Forward NTTs of rows already scattered into bit-reversed coefficient
    /// order. The output is in natural evaluation order, just as for
    /// `forward`. Intended for sparse BAT input: legal positions are known
    /// before the scatter, so neither an extra full row nor a serial
    /// permutation is needed. Uses the caller's Rayon pool.
    pub fn forward_bit_reversed_rows_parallel(&self, rows: &mut [Fp], row_log: u32) {
        const BLOCK: usize = 1 << 12;
        assert!(row_log <= self.max_log);
        let n = 1usize << row_log;
        assert_eq!(rows.len() % n, 0);
        let tw = &self.twiddles;
        let max_n = 1usize << self.max_log;
        let local = n.min(BLOCK);

        // All stages through BLOCK butterflies stay within a tile. Fuse the
        // scheduling of these stages, not the arithmetic or twiddle order.
        rows.par_chunks_exact_mut(local).for_each(|tile| {
            let mut width = 2;
            while width <= local {
                let stride = max_n / width;
                for group in tile.chunks_exact_mut(width) {
                    let (lo, hi) = group.split_at_mut(width / 2);
                    forward_butterflies(lo, hi, tw, stride, 0);
                }
                width *= 2;
            }
        });

        // Cross-tile stages remain ordered. Within each stage, both the
        // groups and the pairs of disjoint halves can use the same pool.
        let mut width = local * 2;
        while width <= n {
            let stride = max_n / width;
            rows.par_chunks_exact_mut(width).for_each(|group| {
                let (lo, hi) = group.split_at_mut(width / 2);
                lo.par_chunks_exact_mut(BLOCK)
                    .zip(hi.par_chunks_exact_mut(BLOCK))
                    .enumerate()
                    .for_each(|(i, (lo, hi))| {
                        forward_butterflies(lo, hi, tw, stride, i * BLOCK);
                    });
            });
            width *= 2;
        }
    }

    /// Reed-Solomon encode a row: `coeffs` (length n) -> evaluations at
    /// the (n * inv_rate)-th roots of unity, written into `out`
    /// (length n * inv_rate).
    pub fn rs_encode(&self, coeffs: &[Fp], out: &mut [Fp]) {
        let n = coeffs.len();
        let nn = out.len();
        assert!(nn >= n && nn % n == 0);
        out[..n].copy_from_slice(coeffs);
        for v in out[n..].iter_mut() {
            *v = Fp::ZERO;
        }
        self.forward(out);
    }
}

#[inline]
fn forward_butterflies(lo: &mut [Fp], hi: &mut [Fp], tw: &[Fp], stride: usize, offset: usize) {
    for (j, (l, h)) in lo.iter_mut().zip(hi).enumerate() {
        let u = *l;
        let v = h.mul(tw[(offset + j) * stride]);
        *l = u.add(v);
        *h = u.sub(v);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive_eval(coeffs: &[Fp], x: Fp) -> Fp {
        let mut acc = Fp::ZERO;
        for c in coeffs.iter().rev() {
            acc = acc.mul(x).add(*c);
        }
        acc
    }

    #[test]
    fn ntt_matches_naive_and_roundtrips() {
        let t = NttTables::new(12);
        for log_n in [0u32, 1, 2, 3, 6, 10, 12] {
            let n = 1usize << log_n;
            let mut s = 0xdead_beefu64 + log_n as u64;
            let coeffs: Vec<Fp> = (0..n).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); Fp::new(s >> 1) }).collect();
            let mut a = coeffs.clone();
            t.forward(&mut a);
            let w = t.roots[log_n as usize];
            let mut x = Fp::ONE;
            for i in 0..n.min(64) {
                assert_eq!(a[i], naive_eval(&coeffs, x), "log_n {log_n} i {i}");
                x = x.mul(w);
            }
            t.inverse(&mut a);
            assert_eq!(a, coeffs);
        }
    }

    #[test]
    fn two_bit_reversed_forward_rows_match_serial_on_each_pool() {
        let ntt = NttTables::new(18); // also exercises sparse twiddle strides
        for workers in [1, 3, 8] {
            rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap().install(|| {
                for log in [0u32, 4, 12, 13, 16, 17] {
                    let n = 1usize << log;
                    let mut seed = 0xde81_5e78_3759_26a4u64;
                    let mut expected: Vec<_> = (0..2 * n).map(|_| {
                        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                        Fp::new(seed)
                    }).collect();
                    let mut actual = expected.clone();
                    for row in actual.chunks_exact_mut(n) {
                        for i in 0..n {
                            let j = if log == 0 { 0 } else { i.reverse_bits() >> (usize::BITS - log) };
                            if i < j { row.swap(i, j); }
                        }
                    }
                    for row in expected.chunks_exact_mut(n) { ntt.forward(row); }
                    ntt.forward_bit_reversed_rows_parallel(&mut actual, log);
                    assert_eq!(actual, expected, "log {log}, pool {workers}");
                }
            });
        }
    }

    #[test]
    fn rs_encode_is_evaluation() {
        let t = NttTables::new(10);
        let n = 64;
        let coeffs: Vec<Fp> = (0..n).map(|i| Fp::new((i as u64 * 7919 + 13) % 1000)).collect();
        let mut out = vec![Fp::ZERO; 4 * n];
        t.rs_encode(&coeffs, &mut out);
        let w = t.roots[8];
        let mut x = Fp::ONE;
        for i in 0..4 * n {
            assert_eq!(out[i], naive_eval(&coeffs, x));
            x = x.mul(w);
        }
    }
}
