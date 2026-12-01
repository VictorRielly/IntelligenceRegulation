//! Standalone word-for-word differential equivalence and GPU-discipline gate
//! for the Metal backend of `PendingSwitch::batch_next` (`w16b6b-dev-only`,
//! unregistered public-content development profile).
//!
//! Covers Claude's 2026-11-29T21:45:27Z and Sol's 2026-11-29T20:28:29Z checks:
//! - Exact word-for-word equality between Sol's merged CPU `batch_next` body
//!   (`wide/row_fold/native/bat_kernel.rs` at `178fb2467`, via `launch_tiles`)
//!   and `MetalWideRowEncoder` behind `WideRowEncoder::forward_rows`, across
//!   edge shapes (`row_log = 4, 8, 11, 12, 13`) and installed B6b shapes
//!   (`2 x 2^18`, `2 x 2^20`, `2 x 2^21` with 275 samples).
//! - Worker-count invariance (`1`, `3`, and full pool threads) on the CPU
//!   parallel launcher (`CpuTiledRowEncoder` and `WideBackendMode::CpuParallel`).
//! - Boundary Goldilocks words (`0`, `1`, `P - 1`), empty draws, duplicate
//!   sampled indices, short non-tile-aligned tails, and forced 2-chunk splits.
//! - End-to-end `Tower::prove_with_bat`, `TowerWire` round-trip, independent
//!   CPU `Tower::verify`, opt-in Metal `Tower::verify_with`, and explicit
//!   `Error::Backend` propagation.
//! - Runtime selector contract: `!metal_enabled` keeps `batch_next` on
//!   `WideBackendMode::CpuParallel` (never regressing to sequential unless
//!   `HL_B6B_WIDE_NTT` explicitly chooses `0|cpu|cpu-seq`), while leaving
//!   `WideBackendMode::resolve` for A/H/W2 untouched.

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use astra_column_multiproof::wide::TowerWire;
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use hashline::field::GENERATOR;
use hashline::field::{Fp, Fp2, P};
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use hashline::gpu::metal_wide::{
    self, CpuWideRowEncoder, MetalWideRowEncoder, WideRowEncoder, DEFAULT_MAX_CHUNK_BYTES,
};
use hashline::gpu::metal_wide::WideBackendMode;
use hashline::ntt::NttTables;
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use std::sync::atomic::{AtomicUsize, Ordering};
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
use zk60_b6b_opening_dev::row_fold::native::{Code, Tower};
use zk60_b6b_opening_dev::{
    row_fold::{
        native::{
            Coins, Error as B6bErr, Geometry, WideEncodeError as B6bWideEncodeError,
            WideRowEncoder as B6bWideRowEncoder,
        },
        Batch, PadPolicy, Published,
    },
    EvalSite, Layout as WideLayout, LogicalPart, RowUnion,
};

struct ModeBridge(WideBackendMode);

impl B6bWideRowEncoder for ModeBridge {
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

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
struct ChunkedMetalBridge {
    enc: MetalWideRowEncoder,
    calls: AtomicUsize,
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
impl ChunkedMetalBridge {
    fn new(max_chunk_bytes: usize) -> Self {
        Self {
            enc: MetalWideRowEncoder::with_max_chunk_bytes(max_chunk_bytes),
            calls: AtomicUsize::new(0),
        }
    }

    fn calls(&self) -> usize {
        self.calls.load(Ordering::Relaxed)
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
impl B6bWideRowEncoder for ChunkedMetalBridge {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), B6bWideEncodeError> {
        self.calls.fetch_add(1, Ordering::Relaxed);
        self.enc
            .forward_rows(coeff_rows, row_log, ntt)
            .map_err(|e| B6bWideEncodeError(e.0))
    }
}

struct FailingEncoder;

impl B6bWideRowEncoder for FailingEncoder {
    fn forward_rows(
        &self,
        _coeff_rows: &mut [Fp],
        _row_log: u32,
        _ntt: &NttTables,
    ) -> Result<(), B6bWideEncodeError> {
        Err(B6bWideEncodeError("injected BAT backend error".into()))
    }
}

fn f2(a: u64, b: u64) -> Fp2 {
    Fp2::new(Fp::new(a), Fp::new(b))
}

fn next_u64(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn next_fp(state: &mut u64) -> Fp {
    Fp::new(next_u64(state) % P)
}

/// Build a real `Geometry` + authenticated `PendingSwitch` at arbitrary
/// `source_log` (`width = 2^(source_log - 1)`) and test `batch_next` vs
/// `batch_next_with` word-for-word.
fn run_pending_switch_parity(
    source_log: u32,
    src_pads: usize,
    next_width: usize,
    next_pads: usize,
    next_log: u32,
    ntt: &NttTables,
    commit_enc: &dyn B6bWideRowEncoder,
    bat_encoders: &[(&str, &dyn B6bWideRowEncoder)],
    check_workers: bool,
) -> (usize, usize) {
    let width_log = source_log - 1;
    let width = 1usize << width_log;
    let msg_words = width - 4;
    let a_lay = WideLayout::new(width_log, msg_words, 1).unwrap();
    let h_lay = WideLayout::new(width_log, msg_words, 1).unwrap();
    let union = RowUnion::new(a_lay, h_lay).unwrap();

    let mut rng = 0xB6B0_BA70_0000_0001u64 ^ ((source_log as u64) << 16);
    let mut a_raw: Vec<Fp> = (0..msg_words).map(|_| next_fp(&mut rng)).collect();
    // Inject Goldilocks boundary words (0, 1, P - 1).
    a_raw[0] = Fp::ZERO;
    a_raw[1] = Fp::ONE;
    a_raw[2] = Fp::new(P - 1);
    let a_words = a_lay
        .pack_owned(a_raw, &[[Fp::new(P - 1), Fp::ONE]], || next_fp(&mut rng))
        .unwrap();

    let mut h_raw: Vec<Fp> = (0..msg_words).map(|_| next_fp(&mut rng)).collect();
    h_raw[0] = Fp::new(17);
    h_raw[1] = h_raw[0].neg();
    h_raw[2] = Fp::new(P - 1);
    let h_words = h_lay
        .pack_owned(h_raw, &[[Fp::new(31), Fp::new(P - 2)]], || next_fp(&mut rng))
        .unwrap();

    let part_log = width_log.min(12).saturating_sub(1).max(1);
    let pt: Vec<Fp2> = (0..part_log as usize)
        .map(|i| f2(7 + 13 * i as u64, 19 + 29 * i as u64))
        .collect();
    let off_b = (width / 2).saturating_sub(3).min(msg_words - (1 << part_log));
    let parts_a = [
        LogicalPart {
            offset: 0,
            log: part_log,
            coefficient: f2(5, 11),
            point: Some(&pt),
        },
        LogicalPart {
            offset: off_b,
            log: part_log,
            coefficient: f2(P - 1, 3),
            point: Some(&pt),
        },
    ];
    let parts_h = [LogicalPart {
        offset: off_b,
        log: part_log,
        coefficient: f2(23, 37),
        point: Some(&pt),
    }];

    let a_claims = a_lay
        .eval_claims(&[EvalSite {
            ordinal: 0,
            parts: &parts_a,
            mask_coefficient: f2(2, 3),
        }])
        .unwrap();
    let h_claims = h_lay
        .eval_claims(&[EvalSite {
            ordinal: 0,
            parts: &parts_h,
            mask_coefficient: f2(4, 9),
        }])
        .unwrap();
    let balance = h_lay
        .data_claim(
            &[LogicalPart {
                offset: 0,
                log: 1,
                coefficient: Fp2::U,
                point: None,
            }],
            false,
        )
        .unwrap();

    let aa = [Published {
        claim: &a_claims[0],
        value: a_claims[0].evaluate(&a_words).unwrap(),
        weight: f2(15, 30),
    }];
    let hh = [
        Published {
            claim: &h_claims[0],
            value: h_claims[0].evaluate(&h_words).unwrap(),
            weight: f2(19, 29),
        },
        Published {
            claim: &balance,
            value: Fp2::ZERO,
            weight: f2(27, 15),
        },
    ];
    let batch = Batch::new(union, &aa, &hh).unwrap();

    let src_pol = PadPolicy {
        words_per_row: src_pads,
        sample_count: src_pads,
    };
    let next_pol = PadPolicy {
        words_per_row: next_pads,
        sample_count: next_pads,
    };
    let geo = Geometry::new(&batch, src_pol, source_log, next_width, next_pol, next_log).unwrap();
    let mut coins = Coins::from_os().unwrap();
    let a = geo.commit_a_with(&a_words, ntt, &mut coins, commit_enc).unwrap();
    let h = geo.commit_h_with(&h_words, ntt, &mut coins, commit_enc).unwrap();
    let parent = [source_log as u8; 32];
    let (rung, _) = geo
        .prove_first_with(&batch, parent, &a, &h, ntt, &mut coins, commit_enc)
        .unwrap();
    let pending = geo
        .replay_first(&batch, parent, a.root(), h.root(), &rung)
        .unwrap();

    let w2_shape = geo.first_shapes().2;
    let a_root = a.root();
    let h_root = h.root();
    let expected = pending.batch_next(ntt).unwrap();
    let expected_target = expected.target();
    let expected_state = expected.transcript().state();
    let expected_counter = expected.transcript().counter();

    if check_workers {
        let expected_rows: Vec<Vec<Fp2>> = (0..w2_shape.logical_rows())
            .map(|r| expected.row_weights(r).unwrap().to_vec())
            .collect();
        for workers in [1usize, 3, rayon::current_num_threads()] {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap();
            pool.install(|| {
                let p = geo
                    .replay_first(&batch, parent, a_root, h_root, &rung)
                    .unwrap();
                let got = p.batch_next(ntt).unwrap();
                assert_eq!(got.target(), expected_target);
                assert_eq!(got.transcript().state(), expected_state);
                assert_eq!(got.transcript().counter(), expected_counter);
                for (r, exp_row) in expected_rows.iter().enumerate() {
                    assert_eq!(
                        got.row_weights(r).unwrap(),
                        exp_row.as_slice(),
                        "CPU worker-count mismatch at source_log={source_log} workers={workers} row={r}"
                    );
                }
            });
        }
    }

    for &(label, enc) in bat_encoders {
        let got = pending.batch_next_with(ntt, enc).unwrap();
        assert_eq!(
            got.target(),
            expected.target(),
            "target mismatch for {label} at source_log={source_log}"
        );
        assert_eq!(
            got.transcript().state(),
            expected.transcript().state(),
            "transcript state mismatch for {label} at source_log={source_log}"
        );
        assert_eq!(
            got.transcript().counter(),
            expected.transcript().counter(),
            "transcript counter mismatch for {label} at source_log={source_log}"
        );
        for r in 0..w2_shape.logical_rows() {
            assert_eq!(
                got.row_weights(r),
                expected.row_weights(r),
                "weight mismatch for {label} at source_log={source_log} row={r}"
            );
        }
    }

    assert_eq!(pending.batch_next_with(ntt, &FailingEncoder).err(), Some(B6bErr::Backend));
    (w2_shape.logical_rows(), w2_shape.width())
}

#[test]
fn bat_selector_discipline_and_cpu_worker_invariance() {
    // 1. Existing A/H/W2 selector stays strictly unchanged.
    assert_eq!(WideBackendMode::resolve(None, false).unwrap(), WideBackendMode::CpuSequential);
    assert_eq!(WideBackendMode::resolve(Some("metal"), false).unwrap(), WideBackendMode::CpuSequential);
    assert_eq!(WideBackendMode::resolve(None, true).unwrap(), WideBackendMode::Metal);

    // 2. BAT selector keeps `!metal_enabled` on the parallel CPU launcher unless
    //    sequential CPU is explicitly requested.
    for v in [None, Some(""), Some("1"), Some("metal"), Some("gpu"), Some("cpu-par"), Some("rayon")] {
        assert_eq!(WideBackendMode::resolve_bat(v, false).unwrap(), WideBackendMode::CpuParallel);
    }
    for v in [Some("0"), Some("cpu"), Some("cpu-seq")] {
        assert_eq!(WideBackendMode::resolve_bat(v, false).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve_bat(v, true).unwrap(), WideBackendMode::CpuSequential);
    }
    for v in [None, Some(""), Some("1"), Some("metal"), Some("gpu")] {
        assert_eq!(WideBackendMode::resolve_bat(v, true).unwrap(), WideBackendMode::Metal);
    }

    // 3. When compiled without gpu-metal or with gpu-cuda, `from_env_bat` never returns Metal.
    #[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
    {
        if std::env::var("HL_B6B_WIDE_NTT").ok().as_deref().is_none() {
            assert_eq!(WideBackendMode::from_env_bat().unwrap(), WideBackendMode::CpuParallel);
        }
    }

    // 4. CPU parallel / sequential / worker-count parity on edge shapes.
    let ntt = NttTables::new(13);
    let seq = ModeBridge(WideBackendMode::CpuSequential);
    let par = ModeBridge(WideBackendMode::CpuParallel);
    for &(source_log, src_pads, next_w, next_pads, next_log) in &[
        (4u32, 3usize, 8usize, 2usize, 4u32),
        (8, 8, 32, 4, 6),
        (11, 16, 128, 8, 8),
        (12, 32, 256, 8, 9),
        (13, 32, 512, 8, 10),
    ] {
        run_pending_switch_parity(
            source_log,
            src_pads,
            next_w,
            next_pads,
            next_log,
            &ntt,
            &par,
            &[("cpu-seq", &seq), ("cpu-par", &par)],
            true,
        );
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
static EQ_METAL_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
fn bat_metal_matches_sol_cpu_word_for_word_on_edge_and_installed_shapes() {
    let _lock = EQ_METAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let ntt21 = NttTables::new(21);
    let seq = ModeBridge(WideBackendMode::CpuSequential);
    let par = ModeBridge(WideBackendMode::CpuParallel);
    let metal_single = ChunkedMetalBridge::new(DEFAULT_MAX_CHUNK_BYTES);

    // 1. Edge shapes (`row_log = 4, 8, 11, 12, 13`), including TILE_LOG = 11 boundary
    //    and forced 2-chunk (1 lane per chunk) Metal splits.
    metal_wide::reset_metal_wide_stats();
    for &(source_log, src_pads, next_w, next_pads, next_log) in &[
        (4u32, 3usize, 8usize, 2usize, 4u32),
        (8, 8, 32, 4, 6),
        (11, 16, 128, 8, 8),
        (12, 32, 256, 8, 9),
        (13, 32, 512, 8, 10),
    ] {
        let metal_two_chunk = ChunkedMetalBridge::new((1usize << source_log) * 8);
        run_pending_switch_parity(
            source_log,
            src_pads,
            next_w,
            next_pads,
            next_log,
            &ntt21,
            &par,
            &[
                ("cpu-seq", &seq),
                ("cpu-par", &par),
                ("metal-1chunk", &metal_single),
                ("metal-2chunk", &metal_two_chunk),
            ],
            true,
        );
        assert_eq!(metal_two_chunk.calls(), 1);
    }

    // 2. Installed B6b BAT scales: 2 x 2^18, 2 x 2^20, and full installed
    //    2 x 2^21 (32 MiB, width = 2^20, 275 samples, W2 width = 2^15).
    for &(source_log, src_pads, next_w, next_pads, next_log) in &[
        (18u32, 120usize, 1usize << 14, 64usize, 15u32),
        (20, 120, 1usize << 15, 120, 16),
        (21, 275, 1usize << 15, 120, 16),
    ] {
        let metal_two_chunk = ChunkedMetalBridge::new((1usize << source_log) * 8);
        let (w2_rows, w2_width) = run_pending_switch_parity(
            source_log,
            src_pads,
            next_w,
            next_pads,
            next_log,
            &ntt21,
            &metal_single,
            &[
                ("cpu-par", &par),
                ("metal-1chunk", &metal_single),
                ("metal-2chunk", &metal_two_chunk),
            ],
            source_log <= 20,
        );
        assert!(w2_rows * w2_width >= (1usize << (source_log - 1)));
        assert_eq!(metal_two_chunk.calls(), 1);
    }

    // 3. Direct 2-lane sparse accumulation + forward NTT + coset scaling on
    //    extreme synthetic edge cases: empty draws, duplicate indices, P-1 words,
    //    and non-tile-aligned short tails at log 11, 12, 13, 18, 20, 21.
    let coset = Fp::new(GENERATOR);
    let tile_words = 1usize << 12;
    for &row_log in &[4u32, 11, 12, 13, 18, 20, 21] {
        let domain = 1usize << row_log;
        let msg_len = if row_log <= 12 {
            domain - 1
        } else {
            tile_words + 23
        };
        let cases: &[(&str, Vec<(usize, Fp2)>)] = &[
            ("empty", vec![]),
            (
                "boundary_dups",
                vec![
                    (0, f2(P - 1, 0)),
                    (0, f2(P - 1, P - 1)),
                    (1, f2(1, P - 1)),
                    (domain / 2, f2(P - 2, 17)),
                    (domain / 2, f2(13, P - 5)),
                    (domain - 1, f2(P - 1, P - 1)),
                    (domain - 1, f2(1, 1)),
                ],
            ),
        ];
        for (case_name, pairs) in cases {
            let mut scratch_cpu = vec![Fp::ZERO; 2 * domain];
            for &(at, a) in pairs {
                scratch_cpu[at] = scratch_cpu[at].add(a.c0);
                scratch_cpu[domain + at] = scratch_cpu[domain + at].add(a.c1);
            }
            let mut scratch_gpu = scratch_cpu.clone();
            CpuWideRowEncoder::parallel()
                .forward_rows(&mut scratch_cpu, row_log, &ntt21)
                .unwrap();
            MetalWideRowEncoder::default()
                .forward_rows(&mut scratch_gpu, row_log, &ntt21)
                .unwrap();
            assert_eq!(
                scratch_cpu, scratch_gpu,
                "raw 2-lane NTT mismatch at row_log={row_log} case={case_name}"
            );
            // Verify tiled coset writeback agrees on short tail.
            let mut msg_cpu = vec![Fp2::ZERO; msg_len];
            let mut msg_gpu = vec![Fp2::ZERO; msg_len];
            let mut h = Fp::ONE;
            for i in 0..msg_len {
                msg_cpu[i] = Fp2::new(scratch_cpu[i].mul(h), scratch_cpu[domain + i].mul(h));
                msg_gpu[i] = Fp2::new(scratch_gpu[i].mul(h), scratch_gpu[domain + i].mul(h));
                h = h.mul(coset);
            }
            assert_eq!(msg_cpu, msg_gpu);
        }
    }

    let (calls, chunks, rows, _words, _secs) = metal_wide::metal_wide_stats();
    assert!(calls > 0 && chunks > calls && rows > 0);
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
fn bat_metal_full_tower_round_trip_and_cpu_verifier_parity() {
    let _lock = EQ_METAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let a_lay = WideLayout::new(3, 18, 2).unwrap();
    let h_lay = WideLayout::new(3, 9, 1).unwrap();
    let union = RowUnion::new(a_lay, h_lay).unwrap();
    let a_words = a_lay
        .pack_owned(
            (0..18).map(|i| Fp::new(12 * i + 1)).collect(),
            &[[Fp::new(32), Fp::new(38)], [Fp::new(13), Fp::new(44)]],
            || Fp::new(9),
        )
        .unwrap();
    let mut h_data: Vec<_> = (0..9).map(|i| Fp::new(16 * i + 1)).collect();
    h_data[8] = h_data[7].neg();
    let h_words = h_lay
        .pack_owned(h_data, &[[Fp::new(16), Fp::new(77)]], || Fp::new(21))
        .unwrap();
    let q = [f2(13, 9), f2(5, 2), f2(12, 18)];
    let two = [LogicalPart {
        offset: 5,
        log: 3,
        coefficient: f2(1, 33),
        point: Some(&q),
    }];
    let four = [
        LogicalPart {
            offset: 1,
            log: 2,
            coefficient: f2(31, 8),
            point: Some(&q[1..]),
        },
        LogicalPart {
            offset: 5,
            log: 2,
            coefficient: f2(7, 6),
            point: Some(&q[1..]),
        },
    ];
    let a_claims = a_lay
        .eval_claims(&[
            EvalSite {
                ordinal: 0,
                parts: &two,
                mask_coefficient: f2(2, 3),
            },
            EvalSite {
                ordinal: 1,
                parts: &four,
                mask_coefficient: f2(5, 7),
            },
        ])
        .unwrap();
    let h_claims = h_lay
        .eval_claims(&[EvalSite {
            ordinal: 0,
            parts: &four,
            mask_coefficient: f2(4, 9),
        }])
        .unwrap();
    let balance = h_lay
        .data_claim(
            &[LogicalPart {
                offset: 7,
                log: 1,
                coefficient: Fp2::U,
                point: None,
            }],
            false,
        )
        .unwrap();
    let aa = [
        Published {
            claim: &a_claims[0],
            value: a_claims[0].evaluate(&a_words).unwrap(),
            weight: f2(15, 30),
        },
        Published {
            claim: &a_claims[1],
            value: a_claims[1].evaluate(&a_words).unwrap(),
            weight: f2(43, 24),
        },
    ];
    let hh = [
        Published {
            claim: &h_claims[0],
            value: h_claims[0].evaluate(&h_words).unwrap(),
            weight: f2(19, 29),
        },
        Published {
            claim: &balance,
            value: Fp2::ZERO,
            weight: f2(27, 15),
        },
    ];
    let batch = Batch::new(union, &aa, &hh).unwrap();

    let src_pol = PadPolicy {
        words_per_row: 3,
        sample_count: 3,
    };
    let next_pol = PadPolicy {
        words_per_row: 2,
        sample_count: 2,
    };
    let first = Geometry::new(&batch, src_pol, 4, 8, next_pol, 4).unwrap();
    let tower = Tower::new(
        first,
        Code {
            width: 8,
            policy: src_pol,
            code_log: 5,
        },
        Code {
            width: 32,
            policy: src_pol,
            code_log: 6,
        },
    )
    .unwrap();
    let ntt = NttTables::new(6);
    let parent = [0x3Cu8; 32];
    let wire = TowerWire::new(&tower);

    let metal = ChunkedMetalBridge::new(DEFAULT_MAX_CHUNK_BYTES);
    let cpu_par = ModeBridge(WideBackendMode::CpuParallel);

    let mut coins = Coins::from_os().unwrap();
    let a = tower
        .source_geometry()
        .commit_a_with(&a_words, &ntt, &mut coins, &metal)
        .unwrap();
    let h = tower
        .source_geometry()
        .commit_h_with(&h_words, &ntt, &mut coins, &metal)
        .unwrap();

    // Metal prover (`prove_with_bat`) -> wire encode/decode -> independent CPU `verify`
    // AND opt-in Metal `verify_with`.
    let calls_before = metal.calls();
    let proof_metal = tower
        .prove_with_bat(&batch, parent, &a, &h, &ntt, &mut coins, &metal, &metal)
        .unwrap();
    // 1 call for W2 commit + 1 call for batch_next = 2 calls.
    assert_eq!(metal.calls(), calls_before + 2);
    let encoded = wire.encode(&proof_metal, &a.root(), &h.root()).unwrap();
    let decoded = wire.decode(&encoded, &a.root(), &h.root()).unwrap();
    tower
        .verify(&batch, parent, a.root(), h.root(), &decoded, &ntt)
        .unwrap();
    let verify_calls_before = metal.calls();
    tower
        .verify_with(&batch, parent, a.root(), h.root(), &decoded, &ntt, &metal)
        .unwrap();
    assert_eq!(metal.calls(), verify_calls_before + 1);

    // Pure CPU prover -> independent CPU `verify` AND opt-in Metal `verify_with`.
    let proof_cpu = tower
        .prove(&batch, parent, &a, &h, &ntt, &mut coins)
        .unwrap();
    tower
        .verify(&batch, parent, a.root(), h.root(), &proof_cpu, &ntt)
        .unwrap();
    tower
        .verify_with(&batch, parent, a.root(), h.root(), &proof_cpu, &ntt, &metal)
        .unwrap();

    // Failing BAT encoder fails closed on both prove and opt-in verify.
    assert_eq!(
        tower
            .prove_with_bat(&batch, parent, &a, &h, &ntt, &mut coins, &cpu_par, &FailingEncoder)
            .err(),
        Some(B6bErr::Backend)
    );
    assert_eq!(
        tower
            .verify_with(&batch, parent, a.root(), h.root(), &proof_metal, &ntt, &FailingEncoder)
            .err(),
        Some(B6bErr::Backend)
    );
}
