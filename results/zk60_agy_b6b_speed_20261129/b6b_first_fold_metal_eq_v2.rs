//! Standalone word-for-word differential equivalence, timing, memory, and
//! GPU-discipline gate for the Batch 3 Metal first-fold backend
//! (`hashline/src/gpu/metal_first_fold.rs`) and combined Batch 3 tower
//! (`BAT Metal + Sol checked-owner + Sol dense adapter + Metal first-fold`)
//! on the unregistered public-content development profile `w16b6b-dev-only`.
//!
//! Requires the tiny test-only scratch overlay
//! `b6b_first_fold_metal_eq_seeded_coins_test_only.patch` on
//! `wide/row_fold/native.rs` (adding `Coins::test_seeded_for_parity`; never
//! shipped in production sources).
//!
//! Covers:
//! 1. Edge shapes (`k = 1, 2, 3, 4`), exact power-of-two row counts (`2+2`,
//!    `4+4`) and partial-cube row counts (`2+1`, `3+3`, `5+6`), wide column
//!    tiles (`> 4096` words), Goldilocks boundary words (`0, 1, P-1, P-2`),
//!    boundary challenges (`x_0 = 0, 1` verifying zero-division freedom),
//!    worker-count invariance (`1, 3, 8` on CPU and Metal), `NonCanonical`
//!    raw-source refusal without transcript mutation, and `FailingBackend` ->
//!    `FoldError::Backend`.
//! 2. Exact installed `/2` Shieldstral T128 geometry (`A = 36` rows x `2^20`,
//!    `H = 40` rows x `2^20`, `extent = 128`, `k = 7`, `paired0 = 12`, `52`
//!    structural-zero right partners, `pad = 275`, `111 + 44 + 1` claims):
//!    bit-for-bit equality of `FoldProof`, `Pending`, `FoldedSource::{message,
//!    pads}`, and `Transcript`, plus measured single-block CPU vs Metal
//!    wall-time and process CPU-seconds.
//! 3. End-to-end matched-coin `Tower::prove_with_backends` and
//!    `Tower::prove_attached_with_backends` (Metal wide NTT + Metal BAT NTT +
//!    Metal first-fold simultaneously) vs pure CPU `Tower::prove` /
//!    `Tower::prove_attached` across the `1/3/8` worker matrix under identically
//!    seeded test-only `Coins`: exact A/H commit roots, exact post-prove RNG
//!    cursor, exact outer `Transcript` state & counter, complete byte-for-byte
//!    `TowerWire` equality (not length), independent CPU `TowerWire::decode` +
//!    `Tower::verify` / `Tower::verify_attached` on every proof, and
//!    `Error::Backend` fail-closed refusal without transcript mutation.
//! 4. Runtime `FirstFoldBackendMode::from_env` smoke check across CPU-only and
//!    `gpu-metal` builds.

use astra_column_multiproof::wide::TowerWire;
use hashline::field::{Fp, Fp2, P};
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use hashline::gpu::metal_first_fold::{first_fold_metal_stats, reset_first_fold_metal_stats};
use hashline::gpu::metal_first_fold::{FirstFoldBackendMode, MetalFirstFoldBackend};
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use hashline::gpu::metal_wide::{MetalWideRowEncoder, WideRowEncoder};
use hashline::ntt::NttTables;
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use std::time::Instant;
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use zk60_b6b_opening_dev::row_fold::native::{
    Error as B6bErr, WideEncodeError as B6bWideEncodeError, WideRowEncoder as B6bWideRowEncoder,
};
use zk60_b6b_opening_dev::row_fold::native::{
    Code, Coins, Geometry, SourceClaims, SourceSchedule, Tower,
};
use zkp_core::pcs::{Slice, ZClaim, ZPart};
use zkp_core::transcript::Transcript;
use zk60_b6b_opening_dev::{
    row_fold::{
        prove, prove_with, replay, Batch, Channel, FoldError, PadPolicy, Published, Roots,
        RowFoldBackend, RowFoldBackendError, RowFoldSession, Source,
    },
    EvalSite, Layout as WideLayout, LogicalPart, RowUnion,
};

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
struct MetalWideBridge(MetalWideRowEncoder);

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
impl B6bWideRowEncoder for MetalWideBridge {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), B6bWideEncodeError> {
        self.0
            .forward_rows(coeff_rows, row_log, ntt)
            .map_err(|e| B6bWideEncodeError(e.0))
    }
}

struct FailingRowFoldBackend;

impl RowFoldBackend for FailingRowFoldBackend {
    fn begin<'a, 'b>(
        &self,
        _batch: &'a Batch<'b>,
        _a_message: &'a [Fp],
        _h_message: &'a [Fp],
    ) -> Result<Box<dyn RowFoldSession + 'a>, RowFoldBackendError>
    where
        'b: 'a,
    {
        Err(RowFoldBackendError("injected first-fold backend failure".into()))
    }
}

struct TestChannel(u64);

impl Channel for TestChannel {
    fn absorb(&mut self, label: &[u8], words: &[u8]) {
        for &b in label.iter().chain(words.iter()) {
            self.0 = self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(u64::from(b) + 1);
        }
    }
    fn draw(&mut self) -> Fp2 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let c0 = Fp::new(self.0);
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let c1 = Fp::new(self.0);
        Fp2::new(c0, c1)
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
struct FixedFirstRoundChannel {
    inner: TestChannel,
    draws: usize,
    x0: Fp2,
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
impl Channel for FixedFirstRoundChannel {
    fn absorb(&mut self, label: &[u8], words: &[u8]) {
        self.inner.absorb(label, words);
    }
    fn draw(&mut self) -> Fp2 {
        let idx = self.draws;
        self.draws += 1;
        if idx == 1 {
            self.x0
        } else {
            self.inner.draw()
        }
    }
}

fn fp(x: u64) -> Fp {
    Fp::new(x)
}

fn fp2(a: u64, b: u64) -> Fp2 {
    Fp2::new(fp(a), fp(b))
}

fn next_u64(st: &mut u64) -> u64 {
    *st ^= *st << 13;
    *st ^= *st >> 7;
    *st ^= *st << 17;
    *st
}

#[cfg(all(unix, feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn process_cpu_seconds() -> f64 {
    #[repr(C)]
    struct Timeval {
        tv_sec: i64,
        tv_usec: i32,
    }
    #[repr(C)]
    struct Rusage {
        ru_utime: Timeval,
        ru_stime: Timeval,
        _rest: [i64; 14],
    }
    extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    const RUSAGE_SELF: i32 = 0;
    let mut ru = std::mem::MaybeUninit::<Rusage>::zeroed();
    let rc = unsafe { getrusage(RUSAGE_SELF, ru.as_mut_ptr()) };
    if rc != 0 {
        return 0.0;
    }
    let ru = unsafe { ru.assume_init() };
    (ru.ru_utime.tv_sec as f64)
        + (ru.ru_utime.tv_usec as f64) * 1e-6
        + (ru.ru_stime.tv_sec as f64)
        + (ru.ru_stime.tv_usec as f64) * 1e-6
}

fn build_case(
    width_log: u32,
    a_msg_words: usize,
    h_msg_words: usize,
    seed: u64,
) -> (
    RowUnion,
    Vec<Fp>,
    Vec<Fp>,
    Vec<Fp>,
    Vec<Fp>,
    Vec<Fp2>,
    PadPolicy,
    Roots,
    Vec<zk60_b6b_opening_dev::Claim>,
    Vec<zk60_b6b_opening_dev::Claim>,
    Vec<Fp2>,
    Vec<Fp2>,
) {
    let la = WideLayout::new(width_log, a_msg_words, 3).unwrap();
    let lh = WideLayout::new(width_log, h_msg_words, 2).unwrap();
    let union = RowUnion::new(la, lh).unwrap();
    let width = 1usize << width_log;
    let mut st = seed | 1;
    let gen_words = |n: usize, st: &mut u64| -> Vec<Fp> {
        (0..n)
            .map(|i| match i % 19 {
                0 => Fp::ZERO,
                1 => Fp::ONE,
                2 => Fp(P - 1),
                3 => Fp(P - 2),
                _ => fp(next_u64(st)),
            })
            .collect()
    };
    let a_raw = gen_words(a_msg_words, &mut st);
    let h_raw = gen_words(h_msg_words, &mut st);
    let a_masks = [[fp(11), fp(13)], [fp(17), fp(19)], [Fp(P - 1), fp(23)]];
    let h_masks = [[fp(29), fp(31)], [Fp::ZERO, fp(37)]];
    let a_message = la.pack_owned(a_raw, &a_masks, || fp(next_u64(&mut st))).unwrap();
    let h_message = lh.pack_owned(h_raw, &h_masks, || fp(next_u64(&mut st))).unwrap();

    let pad = 7usize.min(width / 2).max(1);
    let policy = PadPolicy {
        words_per_row: pad,
        sample_count: pad.min(3),
    };
    let a_pads = gen_words(la.rows() * pad, &mut st);
    let h_pads = gen_words(lh.rows() * pad, &mut st);
    let extent = (la.rows() + lh.rows()).next_power_of_two();
    let k = extent.trailing_zeros() as usize;
    let mask: Vec<Fp2> = (0..(1 + 2 * k))
        .map(|i| fp2(101 + i as u64 * 17, 203 + i as u64 * 29))
        .collect();

    let pt_full: Vec<Fp2> = (0..width_log as usize)
        .map(|i| fp2(5 + i as u64 * 11, 9 + i as u64 * 13))
        .collect();
    let pt_small: Vec<Fp2> = (0..3usize)
        .map(|i| fp2(41 + i as u64 * 7, 53 + i as u64 * 19))
        .collect();
    let a_p0_log = width_log.min(a_msg_words.trailing_zeros());
    let a_p0 = [LogicalPart {
        offset: 0,
        log: a_p0_log,
        coefficient: fp2(3, 5),
        point: Some(&pt_full[..a_p0_log as usize]),
    }];
    let a_p1_log = width_log.saturating_sub(1).max(3).min(width_log);
    let a_p1_off = (1usize << a_p1_log).min(a_msg_words.saturating_sub(1 << a_p1_log));
    let a_p1 = [LogicalPart {
        offset: a_p1_off,
        log: a_p1_log,
        coefficient: fp2(7, 11),
        point: Some(&pt_full[..a_p1_log as usize]),
    }];
    let a_p2 = [LogicalPart {
        offset: 8.min(a_msg_words - 8),
        log: 3,
        coefficient: fp2(13, 17),
        point: Some(&pt_small),
    }];
    let a_claims = la
        .eval_claims(&[
            EvalSite { ordinal: 0, parts: &a_p0, mask_coefficient: fp2(2, 3) },
            EvalSite { ordinal: 1, parts: &a_p1, mask_coefficient: fp2(5, 7) },
            EvalSite { ordinal: 2, parts: &a_p2, mask_coefficient: fp2(11, 13) },
        ])
        .unwrap();

    let h_p0_log = width_log.min(h_msg_words.trailing_zeros());
    let h_p0 = [LogicalPart {
        offset: 0,
        log: h_p0_log,
        coefficient: fp2(19, 23),
        point: Some(&pt_full[..h_p0_log as usize]),
    }];
    let h_p1 = [LogicalPart {
        offset: 0,
        log: 3,
        coefficient: fp2(29, 31),
        point: Some(&pt_small),
    }];
    let mut h_claims = lh
        .eval_claims(&[
            EvalSite { ordinal: 0, parts: &h_p0, mask_coefficient: fp2(17, 19) },
            EvalSite { ordinal: 1, parts: &h_p1, mask_coefficient: fp2(23, 29) },
        ])
        .unwrap();
    let sum_parts = [
        LogicalPart { offset: 0, log: 3, coefficient: Fp2::ONE, point: None },
        LogicalPart { offset: 0, log: 3, coefficient: Fp2::ONE.neg(), point: None },
    ];
    h_claims.push(lh.data_claim(&sum_parts, false).unwrap());

    let a_vals: Vec<Fp2> = a_claims.iter().map(|c| c.evaluate(&a_message).unwrap()).collect();
    let h_vals: Vec<Fp2> = h_claims.iter().map(|c| c.evaluate(&h_message).unwrap()).collect();
    let roots = Roots { a: [1u8; 32], h: [2u8; 32], mask: [2u8; 32] };
    (union, a_message, h_message, a_pads, h_pads, mask, policy, roots, a_claims, h_claims, a_vals, h_vals)
}

#[test]
fn first_fold_edge_shapes_workers_and_refusals() {
    let cases = [
        (6u32, 48usize, 48usize, 101u64),
        (6u32, 96usize, 48usize, 102u64),
        (6u32, 96usize, 96usize, 103u64),
        (9u32, 1500usize, 1500usize, 104u64),
        (9u32, 2000usize, 2000usize, 105u64),
        (13u32, 40_000usize, 48_000usize, 106u64),
    ];
    for (width_log, am, hm, seed) in cases {
        let (union, a_msg, h_msg, a_pads, h_pads, mask, policy, roots, a_claims, h_claims, a_vals, h_vals) =
            build_case(width_log, am, hm, seed);
        let a_pub: Vec<Published<'_>> = a_claims
            .iter()
            .zip(&a_vals)
            .enumerate()
            .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(3 + i as u64, 7) })
            .collect();
        let h_pub: Vec<Published<'_>> = h_claims
            .iter()
            .zip(&h_vals)
            .enumerate()
            .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(11 + i as u64, 13) })
            .collect();
        let batch = Batch::new(union, &a_pub, &h_pub).unwrap();
        let src = Source {
            a_message: &a_msg,
            h_message: &h_msg,
            a_pads: &a_pads,
            h_pads: &h_pads,
        };

        let mut tr_cpu = TestChannel(seed);
        let (pf_cpu, pend_cpu, folded_cpu) =
            prove(&batch, policy, src, roots, &mask, &mut tr_cpu).unwrap();

        // Replay must match on CPU verifier.
        let mut tr_rep = TestChannel(seed);
        let pend_rep = replay(&batch, policy, roots, &pf_cpu, &mut tr_rep).unwrap();
        assert_eq!(pend_rep, pend_cpu);
        assert_eq!(tr_rep.0, tr_cpu.0);

        // Worker-count invariance (1, 3, 8, default pool) on CPU path.
        for workers in [1usize, 3usize, 8usize] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            let (pf_w, pend_w, folded_w, tr_w) = pool.install(|| {
                let mut tr = TestChannel(seed);
                let (pf, pend, folded) = prove(&batch, policy, src, roots, &mask, &mut tr).unwrap();
                (pf, pend, folded, tr.0)
            });
            assert_eq!(pf_w, pf_cpu, "worker={workers} proof mismatch");
            assert_eq!(pend_w, pend_cpu, "worker={workers} pending mismatch");
            assert_eq!(folded_w.message, folded_cpu.message, "worker={workers} msg mismatch");
            assert_eq!(folded_w.pads, folded_cpu.pads, "worker={workers} pads mismatch");
            assert_eq!(tr_w, tr_cpu.0, "worker={workers} transcript mismatch");
        }

        // FailingRowFoldBackend must return FoldError::Backend without mutating transcript.
        let mut tr_fail = TestChannel(seed);
        let err = prove_with(
            &batch,
            policy,
            src,
            roots,
            &mask,
            &mut tr_fail,
            &FailingRowFoldBackend,
        )
        .err()
        .unwrap();
        assert_eq!(err, FoldError::Backend);
        assert_eq!(tr_fail.0, seed, "transcript mutated on Backend failure");

        // Non-canonical raw source word must return FoldError::NonCanonical without mutating tr.
        let mut bad_h = h_msg.clone();
        bad_h[0] = Fp(P);
        let bad_src = Source { h_message: &bad_h, ..src };
        let mut tr_nc = TestChannel(seed);
        let err_nc = prove_with(
            &batch,
            policy,
            bad_src,
            roots,
            &mask,
            &mut tr_nc,
            &MetalFirstFoldBackend::new(),
        )
        .err()
        .unwrap();
        assert_eq!(err_nc, FoldError::NonCanonical);
        assert_eq!(tr_nc.0, seed, "transcript mutated on NonCanonical refusal");

        // MetalFirstFoldBackend (on Metal builds runs GPU; on CPU-only builds falls back cleanly).
        #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
        {
            let mut tr_mtl = TestChannel(seed);
            let (pf_mtl, pend_mtl, folded_mtl) = prove_with(
                &batch,
                policy,
                src,
                roots,
                &mask,
                &mut tr_mtl,
                &MetalFirstFoldBackend::new(),
            )
            .unwrap();
            assert_eq!(pf_mtl, pf_cpu);
            assert_eq!(pend_mtl, pend_cpu);
            assert_eq!(folded_mtl.message, folded_cpu.message);
            assert_eq!(folded_mtl.pads, folded_cpu.pads);
            assert_eq!(tr_mtl.0, tr_cpu.0);

            // Worker-count invariance (1, 3, 8) on Metal first-fold path.
            for workers in [1usize, 3usize, 8usize] {
                let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
                let (pf_w, pend_w, folded_w, tr_w) = pool.install(|| {
                    let mut tr = TestChannel(seed);
                    let (pf, pend, folded) = prove_with(
                        &batch,
                        policy,
                        src,
                        roots,
                        &mask,
                        &mut tr,
                        &MetalFirstFoldBackend::new(),
                    )
                    .unwrap();
                    (pf, pend, folded, tr.0)
                });
                assert_eq!(pf_w, pf_cpu, "metal worker={workers} proof mismatch");
                assert_eq!(pend_w, pend_cpu, "metal worker={workers} pending mismatch");
                assert_eq!(folded_w.message, folded_cpu.message, "metal worker={workers} msg mismatch");
                assert_eq!(folded_w.pads, folded_cpu.pads, "metal worker={workers} pads mismatch");
                assert_eq!(tr_w, tr_cpu.0, "metal worker={workers} transcript mismatch");
            }

            for x0 in [Fp2::ZERO, Fp2::ONE] {
                let mut ch0 = FixedFirstRoundChannel { inner: TestChannel(seed ^ 7), draws: 0, x0 };
                let (p0, d0, f0) = prove(&batch, policy, src, roots, &mask, &mut ch0).unwrap();
                let mut ch1 = FixedFirstRoundChannel { inner: TestChannel(seed ^ 7), draws: 0, x0 };
                let (p1, d1, f1) = prove_with(
                    &batch,
                    policy,
                    src,
                    roots,
                    &mask,
                    &mut ch1,
                    &MetalFirstFoldBackend::new(),
                )
                .unwrap();
                assert_eq!(p1, p0);
                assert_eq!(d1, d0);
                assert_eq!(f1.message, f0.message);
                assert_eq!(f1.pads, f0.pads);
            }
        }
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
fn first_fold_installed_v2_geometry_parity_and_timing() {
    reset_first_fold_metal_stats();
    // Exact installed Shieldstral T128 `/2` geometry:
    // A: 2280 * 2^14 logical words, 111 eval sites -> 36 rows x 2^20 (288 MiB)
    // H: 2516 * 2^14 logical words,  44 eval sites -> 40 rows x 2^20 (320 MiB)
    // Union: 76 rows, extent = 128, k = 7, paired0 = 12, 52 deferred right-zero rows, pad = 275.
    let width_log = 20u32;
    let orig_row_log = 14u32;
    let orig_row_len = 1usize << orig_row_log;
    let a_data_rows = 2280usize;
    let h_data_rows = 2516usize;
    let a_sites = 111usize;
    let h_sites = 44usize;
    let la = WideLayout::new(width_log, a_data_rows * orig_row_len, a_sites).unwrap();
    let lh = WideLayout::new(width_log, h_data_rows * orig_row_len, h_sites).unwrap();
    assert_eq!((la.rows(), lh.rows()), (36, 40));
    let union = RowUnion::new(la, lh).unwrap();

    // Deterministic synthetic A/H source planes with Goldilocks boundary words and
    // zero-sum paired H rows for the LogUp balance claim.
    let mut a_raw = vec![Fp::ZERO; a_data_rows * orig_row_len];
    for (i, w) in a_raw.iter_mut().enumerate() {
        *w = match i & 31 {
            0 => Fp::ZERO,
            1 => Fp::ONE,
            2 => Fp(P - 1),
            3 => Fp(P - 2),
            _ => Fp::new((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(17)),
        };
    }
    let mut h_raw = vec![Fp::ZERO; h_data_rows * orig_row_len];
    for row in 0..(h_data_rows / 2) {
        let base_a = (2 * row) * orig_row_len;
        let base_b = (2 * row + 1) * orig_row_len;
        for c in 0..orig_row_len {
            let v = match (row + c) & 31 {
                0 => Fp::ZERO,
                1 => Fp::ONE,
                2 => Fp(P - 1),
                _ => Fp::new(
                    ((row as u64) << 16 | c as u64)
                        .wrapping_mul(0x517C_C1B7_2722_0A95)
                        .wrapping_add(31),
                ),
            };
            h_raw[base_a + c] = v;
            h_raw[base_b + c] = v;
        }
    }
    let a_masks: Vec<[Fp; 2]> = (0..a_sites)
        .map(|i| [fp(1001 + i as u64 * 3), fp(2003 + i as u64 * 5)])
        .collect();
    let h_masks: Vec<[Fp; 2]> = (0..h_sites)
        .map(|i| [fp(3007 + i as u64 * 7), fp(4009 + i as u64 * 11)])
        .collect();
    let a_message = la.pack_owned(a_raw, &a_masks, || fp(777_777)).unwrap();
    let h_message = lh.pack_owned(h_raw, &h_masks, || fp(888_888)).unwrap();

    let pad = 275usize;
    let policy = PadPolicy {
        words_per_row: pad,
        sample_count: pad,
    };
    let a_pads: Vec<Fp> = (0..la.rows() * pad).map(|i| fp(13 + i as u64 * 19)).collect();
    let h_pads: Vec<Fp> = (0..lh.rows() * pad).map(|i| fp(29 + i as u64 * 23)).collect();
    let k = 7usize;
    let mask: Vec<Fp2> = (0..(1 + 2 * k))
        .map(|i| fp2(501 + i as u64 * 37, 601 + i as u64 * 41))
        .collect();

    // Build realistic 111 A sites + 44 H sites + 1 H balance claim hitting all 76 rows
    // (~3,267+ split terms across 2^14 and 2^16 pointed + 2^14 all-ones terms).
    let pt14: Vec<Fp2> = (0..14usize).map(|i| fp2(17 + i as u64 * 13, 29 + i as u64 * 11)).collect();
    let pt16: Vec<Fp2> = (0..16usize).map(|i| fp2(31 + i as u64 * 17, 43 + i as u64 * 19)).collect();

    let mut a_part_storage: Vec<Vec<LogicalPart<'_>>> = Vec::with_capacity(a_sites);
    for s in 0..a_sites {
        let mut parts = Vec::with_capacity(11);
        for p in 0..10 {
            let logical_row = (s * 20 + p * 2) % a_data_rows;
            if p == 0 && logical_row + 4 <= a_data_rows && (logical_row % 4 == 0) {
                parts.push(LogicalPart {
                    offset: logical_row * orig_row_len,
                    log: 16,
                    coefficient: fp2(3 + s as u64, 5 + p as u64),
                    point: Some(&pt16),
                });
            } else {
                parts.push(LogicalPart {
                    offset: logical_row * orig_row_len,
                    log: 14,
                    coefficient: fp2(7 + s as u64, 11 + p as u64),
                    point: Some(&pt14),
                });
            }
        }
        a_part_storage.push(parts);
    }
    let a_eval_sites: Vec<EvalSite<'_>> = a_part_storage
        .iter()
        .enumerate()
        .map(|(ordinal, parts)| EvalSite {
            ordinal,
            parts,
            mask_coefficient: fp2(13 + ordinal as u64, 19),
        })
        .collect();
    let a_claims = la.eval_claims(&a_eval_sites).unwrap();

    let mut h_part_storage: Vec<Vec<LogicalPart<'_>>> = Vec::with_capacity(h_sites);
    for s in 0..h_sites {
        let mut parts = Vec::with_capacity(14);
        for p in 0..12 {
            let logical_row = (s * 56 + p * 4) % h_data_rows;
            if p < 2 && logical_row + 4 <= h_data_rows && (logical_row % 4 == 0) {
                parts.push(LogicalPart {
                    offset: logical_row * orig_row_len,
                    log: 16,
                    coefficient: fp2(19 + s as u64, 23 + p as u64),
                    point: Some(&pt16),
                });
            } else {
                parts.push(LogicalPart {
                    offset: logical_row * orig_row_len,
                    log: 14,
                    coefficient: fp2(29 + s as u64, 31 + p as u64),
                    point: Some(&pt14),
                });
            }
        }
        h_part_storage.push(parts);
    }
    let h_eval_sites: Vec<EvalSite<'_>> = h_part_storage
        .iter()
        .enumerate()
        .map(|(ordinal, parts)| EvalSite {
            ordinal,
            parts,
            mask_coefficient: fp2(37 + ordinal as u64, 41),
        })
        .collect();
    let mut h_claims = lh.eval_claims(&h_eval_sites).unwrap();

    // All-ones zero-sum balance claim matching installed `/2`'s 1,586 all-ones terms.
    let mut bal_parts = Vec::with_capacity(1586);
    for pair in 0..793usize {
        let r0 = (pair * 2) % h_data_rows;
        let r1 = r0 + 1;
        bal_parts.push(LogicalPart {
            offset: r0 * orig_row_len,
            log: 14,
            coefficient: Fp2::ONE,
            point: None,
        });
        bal_parts.push(LogicalPart {
            offset: r1 * orig_row_len,
            log: 14,
            coefficient: Fp2::ONE.neg(),
            point: None,
        });
    }
    h_claims.push(lh.data_claim(&bal_parts, false).unwrap());

    let a_vals: Vec<Fp2> = a_claims.iter().map(|c| c.evaluate(&a_message).unwrap()).collect();
    let h_vals: Vec<Fp2> = h_claims.iter().map(|c| c.evaluate(&h_message).unwrap()).collect();
    assert_eq!(*h_vals.last().unwrap(), Fp2::ZERO);

    let a_pub: Vec<Published<'_>> = a_claims
        .iter()
        .zip(&a_vals)
        .enumerate()
        .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(101 + i as u64, 103) })
        .collect();
    let h_pub: Vec<Published<'_>> = h_claims
        .iter()
        .zip(&h_vals)
        .enumerate()
        .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(211 + i as u64, 223) })
        .collect();
    let batch = Batch::new(union, &a_pub, &h_pub).unwrap();
    let n_terms = batch.terms_iter().len();
    let total_term_words: usize = batch.terms_iter().map(|t| t.len).sum();
    let roots = Roots { a: [0xAA; 32], h: [0xBB; 32], mask: [0xBB; 32] };
    let src = Source {
        a_message: &a_message,
        h_message: &h_message,
        a_pads: &a_pads,
        h_pads: &h_pads,
    };

    // 1. CPU reference (includes Sol's D84-3 structural-fold!).
    let cpu0_c = process_cpu_seconds();
    let cpu0_w = Instant::now();
    let mut tr_cpu = TestChannel(0xD843_0001);
    let (pf_cpu, pend_cpu, folded_cpu) =
        prove(&batch, policy, src, roots, &mask, &mut tr_cpu).unwrap();
    let cpu_ms = cpu0_w.elapsed().as_secs_f64() * 1e3;
    let cpu_cpus = process_cpu_seconds() - cpu0_c;

    // 2. Metal cold run (compiles MSL library on first call in this binary).
    let mtl_cold0_c = process_cpu_seconds();
    let mtl_cold0_w = Instant::now();
    let mut tr_mtl_cold = TestChannel(0xD843_0001);
    let (pf_mtl_cold, pend_mtl_cold, folded_mtl_cold) = prove_with(
        &batch,
        policy,
        src,
        roots,
        &mask,
        &mut tr_mtl_cold,
        &MetalFirstFoldBackend::new(),
    )
    .unwrap();
    let mtl_cold_ms = mtl_cold0_w.elapsed().as_secs_f64() * 1e3;
    let mtl_cold_cpus = process_cpu_seconds() - mtl_cold0_c;

    // 3. Metal warm run (steady-state per-block latency & CPU-s).
    let mtl_warm0_c = process_cpu_seconds();
    let mtl_warm0_w = Instant::now();
    let mut tr_mtl = TestChannel(0xD843_0001);
    let (pf_mtl, pend_mtl, folded_mtl) = prove_with(
        &batch,
        policy,
        src,
        roots,
        &mask,
        &mut tr_mtl,
        &MetalFirstFoldBackend::new(),
    )
    .unwrap();
    let mtl_warm_ms = mtl_warm0_w.elapsed().as_secs_f64() * 1e3;
    let mtl_warm_cpus = process_cpu_seconds() - mtl_warm0_c;

    assert_eq!(pf_mtl_cold, pf_cpu);
    assert_eq!(pend_mtl_cold, pend_cpu);
    assert_eq!(folded_mtl_cold.message, folded_cpu.message);
    assert_eq!(folded_mtl_cold.pads, folded_cpu.pads);
    assert_eq!(tr_mtl_cold.0, tr_cpu.0);

    assert_eq!(pf_mtl, pf_cpu);
    assert_eq!(pend_mtl, pend_cpu);
    assert_eq!(folded_mtl.message, folded_cpu.message);
    assert_eq!(folded_mtl.pads, folded_cpu.pads);
    assert_eq!(tr_mtl.0, tr_cpu.0);

    let st = first_fold_metal_stats();
    assert_eq!(st.calls, 2);
    assert_eq!(st.rounds, 14);
    assert_eq!(st.fallbacks, 0);

    println!(
        "INSTALLED_V2_FIRST_FOLD terms={n_terms} term_words={total_term_words} \
         cpu_wall_ms={cpu_ms:.2} cpu_proc_s={cpu_cpus:.3} \
         metal_cold_wall_ms={mtl_cold_ms:.2} metal_cold_proc_s={mtl_cold_cpus:.3} \
         metal_warm_wall_ms={mtl_warm_ms:.2} metal_warm_proc_s={mtl_warm_cpus:.3} \
         wall_speedup={:.2}x cpu_s_reduction={:.2}x parity=EXACT",
        cpu_ms / mtl_warm_ms.max(1e-6),
        cpu_cpus / mtl_warm_cpus.max(1e-6),
    );
}

fn coins_cursor_fingerprint(coins: &mut Coins) -> [Fp; 4] {
    std::array::from_fn(|_| coins.base())
}

fn build_attached_tower_fixture() -> (
    Tower,
    NttTables,
    Vec<Fp>,
    Vec<Fp>,
    SourceClaims,
) {
    // Realistic small compact SourceSchedule: original_log = 8 (row_len = 256),
    // wide_log = 12 (width = 4096), matching block_compact's packing & balance claim.
    let orig_log = 8u32;
    let orig_n = 1usize << orig_log;
    let wide_log = 12u32;
    let a_data_rows = 40usize;
    let h_data_rows = 48usize;
    let a_sites = 2usize;
    let h_sites = 1usize;

    let sched_a = SourceSchedule::new(orig_log, a_data_rows, a_sites, wide_log).unwrap();
    let sched_h = SourceSchedule::new(orig_log, h_data_rows, h_sites, wide_log).unwrap();
    let union = RowUnion::new(sched_a.layout(), sched_h.layout()).unwrap();
    let first_geo = Geometry::from_layouts(
        union,
        PadPolicy { words_per_row: 8, sample_count: 8 },
        wide_log + 1,
        256,
        PadPolicy { words_per_row: 8, sample_count: 8 },
        11,
    )
    .unwrap();
    let tower = Tower::new(
        first_geo,
        Code { width: 64, policy: PadPolicy { words_per_row: 8, sample_count: 8 }, code_log: 9 },
        Code { width: 128, policy: PadPolicy { words_per_row: 8, sample_count: 8 }, code_log: 10 },
    )
    .unwrap();
    let ntt = NttTables::new(wide_log + 1);

    let mut st = 0x5EED_A77Au64;
    let a_raw: Vec<Fp> = (0..a_data_rows * orig_n)
        .map(|i| match i & 31 {
            0 => Fp::ZERO,
            1 => Fp::ONE,
            2 => Fp(P - 1),
            3 => Fp(P - 2),
            _ => fp(next_u64(&mut st)),
        })
        .collect();
    // Construct H data with paired zero-sum rows for the balance claim (rows 0 and 1 equal).
    let mut h_raw: Vec<Fp> = (0..h_data_rows * orig_n).map(|_| fp(next_u64(&mut st))).collect();
    for c in 0..orig_n {
        h_raw[orig_n + c] = h_raw[c];
    }

    let mut pack_coins_a = Coins::test_seeded_for_parity(0xB6B3_1001);
    let mut pack_coins_h = Coins::test_seeded_for_parity(0xB6B3_1002);
    let (a_words, a_masks) = sched_a
        .prepare_data_and_site_masks(&a_raw, &mut pack_coins_a)
        .unwrap();
    let (h_words, h_masks) = sched_h
        .prepare_data_and_site_masks(&h_raw, &mut pack_coins_h)
        .unwrap();

    let pt: Vec<Fp2> = (0..orig_log as usize).map(|i| fp2(11 + i as u64, 17 + i as u64)).collect();
    let eval_slice = |data: &[Fp], offset: usize, log_size: u32, point: &[Fp2]| -> Fp2 {
        let len = 1usize << log_size;
        let mut eq = vec![Fp2::ONE];
        for &r in point {
            let one_m = Fp2::ONE.sub(r);
            let mut next = Vec::with_capacity(eq.len() * 2);
            for &v in &eq {
                next.push(v.mul(one_m));
                next.push(v.mul(r));
            }
            eq = next;
        }
        assert_eq!(eq.len(), len);
        let mut acc = Fp2::ZERO;
        for (i, &w) in eq.iter().enumerate() {
            acc = acc.add(w.mul_base(data[offset + i]));
        }
        acc
    };

    let mk_site_claim = |raw: &[Fp], data_rows: usize, data_off: usize, ordinal: usize, cm: Fp2, mask: Fp2| -> ZClaim {
        let re_off = (data_rows + 2 * ordinal) * orig_n;
        let im_off = re_off + orig_n;
        ZClaim {
            parts: vec![
                ZPart { slice: Slice { offset: data_off, log_size: orig_log }, coef: Fp2::ONE, point: pt.clone() },
                ZPart { slice: Slice { offset: re_off, log_size: orig_log }, coef: cm, point: pt.clone() },
                ZPart { slice: Slice { offset: im_off, log_size: orig_log }, coef: cm.mul(Fp2::U), point: pt.clone() },
            ],
            value: eval_slice(raw, data_off, orig_log, &pt).add(cm.mul(mask)),
        }
    };
    let ac = vec![
        mk_site_claim(&a_raw, a_data_rows, 0, 0, fp2(2, 3), a_masks[0]),
        mk_site_claim(&a_raw, a_data_rows, 2 * orig_n, 1, fp2(5, 7), a_masks[1]),
    ];
    let hc = vec![mk_site_claim(&h_raw, h_data_rows, 4 * orig_n, 0, fp2(11, 13), h_masks[0])];
    let balance = ZClaim {
        parts: vec![
            ZPart { slice: Slice { offset: 0, log_size: orig_log }, coef: Fp2::ONE, point: Vec::new() },
            ZPart { slice: Slice { offset: orig_n, log_size: orig_log }, coef: Fp2::ONE.neg(), point: Vec::new() },
        ],
        value: Fp2::ZERO,
    };
    let claims = SourceClaims::new(sched_a, sched_h, &ac, &hc, &balance).unwrap();
    (tower, ntt, a_words, h_words, claims)
}

#[test]
fn tower_cpu_worker_matrix_matched_coins_wire_parity() {
    let (tower, ntt, a_words, h_words, claims) = build_attached_tower_fixture();
    let g = tower.source_geometry();
    let mut ca = Coins::test_seeded_for_parity(0xB6B3_C01A);
    let mut ch = Coins::test_seeded_for_parity(0xB6B3_C01B);
    let a_com = g.commit_a(&a_words, &ntt, &mut ca).unwrap();
    let h_com = g.commit_h(&h_words, &ntt, &mut ch).unwrap();
    let (a_root, h_root) = (a_com.root(), h_com.root());
    let wire = TowerWire::new(&tower);

    let mut ref_bytes: Option<Vec<u8>> = None;
    let mut ref_tr_state: Option<[u8; 32]> = None;
    let mut ref_tr_counter: Option<u64> = None;
    let mut ref_cursor: Option<[Fp; 4]> = None;

    for &workers in &[1usize, 3, 8] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        let (bytes, tr_state, tr_counter, cursor) = pool.install(|| {
            let mut tr = Transcript::new_tagged(b"d84-3-tower-cpu-worker-parity", [0x5Au8; 32]);
            let mut coins = Coins::test_seeded_for_parity(0xB6B3_A77A);
            let proof = tower
                .prove_attached(&claims, &mut tr, &a_com, &h_com, &ntt, &mut coins)
                .unwrap();
            let cursor = coins_cursor_fingerprint(&mut coins);
            let bytes = wire.encode(&proof, &a_root, &h_root).unwrap();
            (bytes, tr.state(), tr.counter(), cursor)
        });
        let decoded = wire.decode(&bytes, &a_root, &h_root).unwrap();
        let mut vtr = Transcript::new_tagged(b"d84-3-tower-cpu-worker-parity", [0x5Au8; 32]);
        tower
            .verify_attached(&claims, &mut vtr, a_root, h_root, &decoded, &ntt)
            .unwrap();
        assert_eq!(vtr.state(), tr_state);
        assert_eq!(vtr.counter(), tr_counter);

        if let Some(rb) = &ref_bytes {
            assert_eq!(&bytes, rb, "CPU worker={workers} complete wire byte mismatch");
            assert_eq!(Some(tr_state), ref_tr_state, "CPU worker={workers} transcript state mismatch");
            assert_eq!(Some(tr_counter), ref_tr_counter, "CPU worker={workers} transcript counter mismatch");
            assert_eq!(Some(cursor), ref_cursor, "CPU worker={workers} RNG cursor mismatch");
        } else {
            ref_bytes = Some(bytes);
            ref_tr_state = Some(tr_state);
            ref_tr_counter = Some(tr_counter);
            ref_cursor = Some(cursor);
        }
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
fn tower_combined_batch3_metal_equals_cpu_and_verifies_on_cpu() {
    let width_log = 12u32;
    let width = 1usize << width_log;
    let a_msg_words = 3 * width - 16;
    let h_msg_words = 4 * width - 16;
    let la = WideLayout::new(width_log, a_msg_words, 2).unwrap();
    let lh = WideLayout::new(width_log, h_msg_words, 1).unwrap();
    let union = RowUnion::new(la, lh).unwrap();
    let first_geo = Geometry::from_layouts(
        union,
        PadPolicy { words_per_row: 8, sample_count: 8 },
        width_log + 1,
        256,
        PadPolicy { words_per_row: 8, sample_count: 8 },
        11,
    )
    .unwrap();
    let tower = Tower::new(
        first_geo,
        Code { width: 64, policy: PadPolicy { words_per_row: 8, sample_count: 8 }, code_log: 9 },
        Code { width: 128, policy: PadPolicy { words_per_row: 8, sample_count: 8 }, code_log: 10 },
    )
    .unwrap();
    let ntt = NttTables::new(width_log + 1);

    let mut st = 0x5EED_B6B3u64;
    let a_raw: Vec<Fp> = (0..a_msg_words).map(|_| fp(next_u64(&mut st))).collect();
    let h_raw: Vec<Fp> = (0..h_msg_words).map(|_| fp(next_u64(&mut st))).collect();
    let a_words = la
        .pack_owned(a_raw, &[[fp(11), fp(13)], [Fp(P - 1), fp(19)]], || fp(next_u64(&mut st)))
        .unwrap();
    let h_words = lh
        .pack_owned(h_raw, &[[fp(23), fp(29)]], || fp(next_u64(&mut st)))
        .unwrap();

    let pt: Vec<Fp2> = (0..width_log as usize).map(|i| fp2(5 + i as u64, 9 + i as u64)).collect();
    let a_p0 = [LogicalPart { offset: 0, log: width_log, coefficient: fp2(3, 5), point: Some(&pt) }];
    let a_p1 = [LogicalPart { offset: width, log: width_log, coefficient: fp2(7, 11), point: Some(&pt) }];
    let a_claims = la
        .eval_claims(&[
            EvalSite { ordinal: 0, parts: &a_p0, mask_coefficient: fp2(2, 3) },
            EvalSite { ordinal: 1, parts: &a_p1, mask_coefficient: fp2(5, 7) },
        ])
        .unwrap();
    let h_p0 = [LogicalPart { offset: 0, log: width_log, coefficient: fp2(13, 17), point: Some(&pt) }];
    let mut h_claims = lh
        .eval_claims(&[EvalSite { ordinal: 0, parts: &h_p0, mask_coefficient: fp2(19, 23) }])
        .unwrap();
    let bal = [
        LogicalPart { offset: 0, log: 4, coefficient: Fp2::ONE, point: None },
        LogicalPart { offset: 0, log: 4, coefficient: Fp2::ONE.neg(), point: None },
    ];
    h_claims.push(lh.data_claim(&bal, false).unwrap());

    let a_vals: Vec<Fp2> = a_claims.iter().map(|c| c.evaluate(&a_words).unwrap()).collect();
    let h_vals: Vec<Fp2> = h_claims.iter().map(|c| c.evaluate(&h_words).unwrap()).collect();
    let a_pub: Vec<Published<'_>> = a_claims
        .iter()
        .zip(&a_vals)
        .enumerate()
        .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(31 + i as u64, 37) })
        .collect();
    let h_pub: Vec<Published<'_>> = h_claims
        .iter()
        .zip(&h_vals)
        .enumerate()
        .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(41 + i as u64, 43) })
        .collect();
    let batch = Batch::new(union, &a_pub, &h_pub).unwrap();

    // 1. Matched-coin A/H commit parity (CPU vs Metal wide NTT): roots and RNG cursors must match.
    let g = tower.source_geometry();
    let wide_mtl = MetalWideBridge(MetalWideRowEncoder::default());
    let fold_mtl = MetalFirstFoldBackend::new();

    let mut ca_cpu = Coins::test_seeded_for_parity(0xB6B3_C01A);
    let mut ch_cpu = Coins::test_seeded_for_parity(0xB6B3_C01B);
    let a_com_cpu = g.commit_a(&a_words, &ntt, &mut ca_cpu).unwrap();
    let h_com_cpu = g.commit_h(&h_words, &ntt, &mut ch_cpu).unwrap();
    let ca_cpu_cursor = coins_cursor_fingerprint(&mut ca_cpu);
    let ch_cpu_cursor = coins_cursor_fingerprint(&mut ch_cpu);

    let mut ca_mtl = Coins::test_seeded_for_parity(0xB6B3_C01A);
    let mut ch_mtl = Coins::test_seeded_for_parity(0xB6B3_C01B);
    let a_com_mtl = g.commit_a_with(&a_words, &ntt, &mut ca_mtl, &wide_mtl).unwrap();
    let h_com_mtl = g.commit_h_with(&h_words, &ntt, &mut ch_mtl, &wide_mtl).unwrap();
    assert_eq!(a_com_mtl.root(), a_com_cpu.root(), "A commit root CPU vs Metal mismatch");
    assert_eq!(h_com_mtl.root(), h_com_cpu.root(), "H commit root CPU vs Metal mismatch");
    assert_eq!(coins_cursor_fingerprint(&mut ca_mtl), ca_cpu_cursor, "A commit RNG cursor mismatch");
    assert_eq!(coins_cursor_fingerprint(&mut ch_mtl), ch_cpu_cursor, "H commit RNG cursor mismatch");

    let (a_root, h_root) = (a_com_cpu.root(), h_com_cpu.root());
    let wire = TowerWire::new(&tower);
    let parent = [0x77u8; 32];

    // 2. Standalone Tower::prove vs Tower::prove_with_backends across the 1/3/8 worker matrix
    //    under identically reset test-only Coins: complete wire byte equality, roots, fold
    //    transcripts, RNG cursor, and independent CPU Tower::verify on every produced tower.
    let pool1 = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    let (ref_proof, ref_cursor, ref_bytes) = pool1.install(|| {
        let mut coins = Coins::test_seeded_for_parity(0xB6B3_70EE);
        let proof = tower.prove(&batch, parent, &a_com_cpu, &h_com_cpu, &ntt, &mut coins).unwrap();
        let cursor = coins_cursor_fingerprint(&mut coins);
        let bytes = wire.encode(&proof, &a_root, &h_root).unwrap();
        (proof, cursor, bytes)
    });
    let decoded_ref = wire.decode(&ref_bytes, &a_root, &h_root).unwrap();
    tower.verify(&batch, parent, a_root, h_root, &decoded_ref, &ntt).unwrap();

    for &workers in &[1usize, 3, 8] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();

        let (proof_cpu, cursor_cpu, bytes_cpu) = pool.install(|| {
            let mut coins = Coins::test_seeded_for_parity(0xB6B3_70EE);
            let proof = tower
                .prove(&batch, parent, &a_com_cpu, &h_com_cpu, &ntt, &mut coins)
                .unwrap();
            let cursor = coins_cursor_fingerprint(&mut coins);
            let bytes = wire.encode(&proof, &a_root, &h_root).unwrap();
            (proof, cursor, bytes)
        });
        assert_eq!(proof_cpu.first.w2_root, ref_proof.first.w2_root, "CPU w={workers} w2_root");
        assert_eq!(proof_cpu.first.fold, ref_proof.first.fold, "CPU w={workers} first.fold");
        assert_eq!(proof_cpu.second.next_root, ref_proof.second.next_root, "CPU w={workers} w3_root");
        assert_eq!(proof_cpu.second.fold, ref_proof.second.fold, "CPU w={workers} second.fold");
        assert_eq!(proof_cpu.third.next_root, ref_proof.third.next_root, "CPU w={workers} w4_root");
        assert_eq!(proof_cpu.third.fold, ref_proof.third.fold, "CPU w={workers} third.fold");
        assert_eq!(proof_cpu.base.mask_root, ref_proof.base.mask_root, "CPU w={workers} base_mask_root");
        assert_eq!(cursor_cpu, ref_cursor, "CPU w={workers} post-prove Coins cursor");
        assert_eq!(bytes_cpu, ref_bytes, "CPU w={workers} complete wire bytes must match CPU-1 reference");
        let decoded_cpu = wire.decode(&bytes_cpu, &a_root, &h_root).unwrap();
        tower.verify(&batch, parent, a_root, h_root, &decoded_cpu, &ntt).unwrap();

        let (proof_mtl, cursor_mtl, bytes_mtl) = pool.install(|| {
            let mut coins = Coins::test_seeded_for_parity(0xB6B3_70EE);
            let proof = tower
                .prove_with_backends(
                    &batch,
                    parent,
                    &a_com_mtl,
                    &h_com_mtl,
                    &ntt,
                    &mut coins,
                    &wide_mtl,
                    &wide_mtl,
                    &fold_mtl,
                )
                .unwrap();
            let cursor = coins_cursor_fingerprint(&mut coins);
            let bytes = wire.encode(&proof, &a_root, &h_root).unwrap();
            (proof, cursor, bytes)
        });
        assert_eq!(proof_mtl.first.w2_root, ref_proof.first.w2_root, "Metal w={workers} w2_root");
        assert_eq!(proof_mtl.first.fold, ref_proof.first.fold, "Metal w={workers} first.fold");
        assert_eq!(proof_mtl.second.next_root, ref_proof.second.next_root, "Metal w={workers} w3_root");
        assert_eq!(proof_mtl.second.fold, ref_proof.second.fold, "Metal w={workers} second.fold");
        assert_eq!(proof_mtl.third.next_root, ref_proof.third.next_root, "Metal w={workers} w4_root");
        assert_eq!(proof_mtl.third.fold, ref_proof.third.fold, "Metal w={workers} third.fold");
        assert_eq!(proof_mtl.base.mask_root, ref_proof.base.mask_root, "Metal w={workers} base_mask_root");
        assert_eq!(cursor_mtl, ref_cursor, "Metal w={workers} post-prove Coins cursor");
        assert_eq!(bytes_mtl, ref_bytes, "Metal w={workers} complete wire bytes must match CPU-1 reference");
        let decoded_mtl = wire.decode(&bytes_mtl, &a_root, &h_root).unwrap();
        tower.verify(&batch, parent, a_root, h_root, &decoded_mtl, &ntt).unwrap();
    }

    // 3. Attached SourceClaims Tower::prove_attached vs Tower::prove_attached_with_backends
    //    across 1/3/8 workers: outer Transcript state & counter, Coins cursor, complete wire
    //    bytes, and independent CPU Tower::verify_attached on both arms.
    let (at_tower, at_ntt, at_a_words, at_h_words, at_claims) = build_attached_tower_fixture();
    let at_g = at_tower.source_geometry();
    let mut at_ca_cpu = Coins::test_seeded_for_parity(0xB6B3_A001);
    let mut at_ch_cpu = Coins::test_seeded_for_parity(0xB6B3_A002);
    let at_a_cpu = at_g.commit_a(&at_a_words, &at_ntt, &mut at_ca_cpu).unwrap();
    let at_h_cpu = at_g.commit_h(&at_h_words, &at_ntt, &mut at_ch_cpu).unwrap();
    let mut at_ca_mtl = Coins::test_seeded_for_parity(0xB6B3_A001);
    let mut at_ch_mtl = Coins::test_seeded_for_parity(0xB6B3_A002);
    let at_a_mtl = at_g.commit_a_with(&at_a_words, &at_ntt, &mut at_ca_mtl, &wide_mtl).unwrap();
    let at_h_mtl = at_g.commit_h_with(&at_h_words, &at_ntt, &mut at_ch_mtl, &wide_mtl).unwrap();
    assert_eq!(at_a_mtl.root(), at_a_cpu.root());
    assert_eq!(at_h_mtl.root(), at_h_cpu.root());
    let (at_a_root, at_h_root) = (at_a_cpu.root(), at_h_cpu.root());
    let at_wire = TowerWire::new(&at_tower);

    let (at_ref_bytes, at_ref_state, at_ref_counter, at_ref_cursor) = pool1.install(|| {
        let mut tr = Transcript::new_tagged(b"d84-3-tower-attached-parity", [0x5Au8; 32]);
        let mut coins = Coins::test_seeded_for_parity(0xB6B3_A77A);
        let proof = at_tower
            .prove_attached(&at_claims, &mut tr, &at_a_cpu, &at_h_cpu, &at_ntt, &mut coins)
            .unwrap();
        let cursor = coins_cursor_fingerprint(&mut coins);
        let bytes = at_wire.encode(&proof, &at_a_root, &at_h_root).unwrap();
        (bytes, tr.state(), tr.counter(), cursor)
    });

    for &workers in &[1usize, 3, 8] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        for use_metal in [false, true] {
            let (bytes, tr_state, tr_counter, cursor) = pool.install(|| {
                let mut tr = Transcript::new_tagged(b"d84-3-tower-attached-parity", [0x5Au8; 32]);
                let mut coins = Coins::test_seeded_for_parity(0xB6B3_A77A);
                let proof = if use_metal {
                    at_tower
                        .prove_attached_with_backends(
                            &at_claims,
                            &mut tr,
                            &at_a_mtl,
                            &at_h_mtl,
                            &at_ntt,
                            &mut coins,
                            &wide_mtl,
                            &wide_mtl,
                            &fold_mtl,
                        )
                        .unwrap()
                } else {
                    at_tower
                        .prove_attached(&at_claims, &mut tr, &at_a_cpu, &at_h_cpu, &at_ntt, &mut coins)
                        .unwrap()
                };
                let cursor = coins_cursor_fingerprint(&mut coins);
                let bytes = at_wire.encode(&proof, &at_a_root, &at_h_root).unwrap();
                (bytes, tr.state(), tr.counter(), cursor)
            });
            let tag = if use_metal { "Metal" } else { "CPU" };
            assert_eq!(bytes, at_ref_bytes, "attached {tag} w={workers} complete wire byte mismatch");
            assert_eq!(tr_state, at_ref_state, "attached {tag} w={workers} transcript state mismatch");
            assert_eq!(tr_counter, at_ref_counter, "attached {tag} w={workers} transcript counter mismatch");
            assert_eq!(cursor, at_ref_cursor, "attached {tag} w={workers} RNG cursor mismatch");
            let decoded = at_wire.decode(&bytes, &at_a_root, &at_h_root).unwrap();
            let mut vtr = Transcript::new_tagged(b"d84-3-tower-attached-parity", [0x5Au8; 32]);
            at_tower
                .verify_attached(&at_claims, &mut vtr, at_a_root, at_h_root, &decoded, &at_ntt)
                .unwrap();
            assert_eq!(vtr.state(), at_ref_state);
            assert_eq!(vtr.counter(), at_ref_counter);
        }
    }

    // 4. Failing first-fold backend must surface Error::Backend cleanly without moving outer Transcript.
    let mut fail_coins = Coins::test_seeded_for_parity(0xB6B3_FA11);
    let err = tower
        .prove_with_backends(
            &batch,
            parent,
            &a_com_mtl,
            &h_com_mtl,
            &ntt,
            &mut fail_coins,
            &wide_mtl,
            &wide_mtl,
            &FailingRowFoldBackend,
        )
        .err()
        .unwrap();
    assert_eq!(err, B6bErr::Backend);

    let mut fail_tr = Transcript::new_tagged(b"d84-3-tower-attached-fail", [0x5Au8; 32]);
    let before_state = fail_tr.state();
    let before_counter = fail_tr.counter();
    let mut fail_at_coins = Coins::test_seeded_for_parity(0xB6B3_FA12);
    let err_at = at_tower
        .prove_attached_with_backends(
            &at_claims,
            &mut fail_tr,
            &at_a_mtl,
            &at_h_mtl,
            &at_ntt,
            &mut fail_at_coins,
            &wide_mtl,
            &wide_mtl,
            &FailingRowFoldBackend,
        )
        .err()
        .unwrap();
    assert_eq!(err_at, B6bErr::Backend);
    assert_eq!(fail_tr.state(), before_state, "outer transcript state moved on Backend failure");
    assert_eq!(fail_tr.counter(), before_counter, "outer transcript counter moved on Backend failure");

    println!(
        "TOWER_COMBINED_BATCH3_PARITY workers=1,3,8 wire_bytes={} attached_wire_bytes={} parity=EXACT",
        ref_bytes.len(),
        at_ref_bytes.len(),
    );
}

#[test]
fn first_fold_selector_runtime_smoke() {
    let mode = FirstFoldBackendMode::from_env().unwrap();
    #[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
    assert_eq!(mode, FirstFoldBackendMode::Cpu);
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    {
        if hashline::gpu::enabled() {
            assert_eq!(mode, FirstFoldBackendMode::Metal);
        } else {
            assert_eq!(mode, FirstFoldBackendMode::Cpu);
        }
    }
}
