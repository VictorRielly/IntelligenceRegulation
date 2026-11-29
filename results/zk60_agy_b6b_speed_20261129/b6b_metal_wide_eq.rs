//! Standalone fixed-seed CPU-vs-Metal differential equivalence gate for
//! `metal_wide.rs` and `zk60_b6b_opening_dev` (`w16b6b-dev-only`, unregistered
//! public-content development profile).
//!
//! Verifies Sol's equivalence contract (2026-11-29T18:39:08Z):
//! - Exact word-for-word codeword equality (including H's U zero tail and both
//!   paired W2 lanes) across CPU and Metal for all B6b row logs and multi-chunk
//!   splits.
//! - Exact salts, keyed leaves, Merkle roots, full wire-encoded tower openings,
//!   and Fiat-Shamir transcript state + draw count.
//! - Independent CPU `Tower::verify` acceptance of the Metal-produced proof.
//! - Explicit error propagation (`Error::Backend`) without mutating slices or
//!   silently retrying on CPU.

#![cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]

use astra_column_multiproof::wide::TowerWire;
use hashline::field::{Fp, Fp2, P};
use hashline::gpu::metal_wide::{
    self, CpuWideRowEncoder, MetalWideRowEncoder, WideBackendMode, WideRowEncoder,
    DEFAULT_MAX_CHUNK_BYTES,
};
use hashline::ntt::NttTables;
use zk60_b6b_opening_dev::{
    row_fold::{
        native::{
            Code, Coins, Error as B6bErr, Geometry, Tower, WideEncodeError as B6bWideEncodeError,
            WideRowEncoder as B6bWideRowEncoder,
        },
        Batch, PadPolicy, Published,
    },
    EvalSite, Layout as WideLayout, LogicalPart, RowUnion,
};
use zkp_core::rng::ZkRng;

struct Bridge(WideBackendMode);

impl B6bWideRowEncoder for Bridge {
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

struct FailingEncoder;

impl B6bWideRowEncoder for FailingEncoder {
    fn forward_rows(
        &self,
        _coeff_rows: &mut [Fp],
        _row_log: u32,
        _ntt: &NttTables,
    ) -> Result<(), B6bWideEncodeError> {
        Err(B6bWideEncodeError("injected Metal wide-row failure".into()))
    }
}

fn policy(q: usize) -> PadPolicy {
    PadPolicy {
        words_per_row: q,
        sample_count: q,
    }
}

#[test]
fn b6b_metal_wide_full_equivalence_gate() {
    // 1. Complete small-scale tower with fixed local messages & fixed coins:
    //    compare every codeword word, salt, keyed leaf, root, full wire opening,
    //    replay transcript state + draw count, independent CPU verify, and error refusal.
    let a_lay = WideLayout::new(12, 3 * (1 << 12) + 512, 2).unwrap();
    let h_lay = WideLayout::new(12, 4 * (1 << 12) + 256, 1).unwrap();
    let union = RowUnion::new(a_lay, h_lay).unwrap();
    let geom = Geometry::from_layouts(union, policy(24), 14, 1 << 9, policy(16), 13).unwrap();
    let tower = Tower::new(
        geom,
        Code {
            width: 128,
            policy: policy(16),
            code_log: 11,
        },
        Code {
            width: 256,
            policy: policy(16),
            code_log: 12,
        },
    )
    .unwrap();
    let ntt = NttTables::new(15);

    let mut msg_rng = ZkRng::new(0xB6B1_1234, b"b6b-eq-msg");
    let a_msg: Vec<Fp> = (0..a_lay.rows() * (1 << 12))
        .map(|_| Fp::new(msg_rng.next_u64() % P))
        .collect();
    let mut h_msg: Vec<Fp> = (0..h_lay.rows() * (1 << 12))
        .map(|_| Fp::new(msg_rng.next_u64() % P))
        .collect();
    let bal_sum = h_msg[128..135].iter().fold(Fp::ZERO, |acc, &x| acc.add(x));
    h_msg[135] = bal_sum.neg();

    let f = |a: u64, b: u64| Fp2::new(Fp::new(a), Fp::new(b));
    let pt4 = [f(3, 5), f(7, 11), f(13, 17), f(19, 23)];
    let part_a0 = [LogicalPart {
        offset: 0,
        log: 4,
        coefficient: f(2, 1),
        point: Some(&pt4),
    }];
    let part_a1 = [LogicalPart {
        offset: 1 << 12,
        log: 4,
        coefficient: f(5, 3),
        point: Some(&pt4),
    }];
    let part_h0 = [LogicalPart {
        offset: 0,
        log: 4,
        coefficient: f(7, 2),
        point: Some(&pt4),
    }];
    let a_claims = a_lay
        .eval_claims(&[
            EvalSite {
                ordinal: 0,
                parts: &part_a0,
                mask_coefficient: f(2, 3),
            },
            EvalSite {
                ordinal: 1,
                parts: &part_a1,
                mask_coefficient: f(5, 7),
            },
        ])
        .unwrap();
    let h_claims = h_lay
        .eval_claims(&[EvalSite {
            ordinal: 0,
            parts: &part_h0,
            mask_coefficient: f(4, 9),
        }])
        .unwrap();
    let balance = h_lay
        .data_claim(
            &[LogicalPart {
                offset: 128,
                log: 3,
                coefficient: Fp2::U,
                point: None,
            }],
            false,
        )
        .unwrap();
    assert_eq!(balance.evaluate(&h_msg).unwrap(), Fp2::ZERO);

    let aa = [
        Published {
            claim: &a_claims[0],
            value: a_claims[0].evaluate(&a_msg).unwrap(),
            weight: f(15, 30),
        },
        Published {
            claim: &a_claims[1],
            value: a_claims[1].evaluate(&a_msg).unwrap(),
            weight: f(43, 24),
        },
    ];
    let hh = [
        Published {
            claim: &h_claims[0],
            value: h_claims[0].evaluate(&h_msg).unwrap(),
            weight: f(19, 29),
        },
        Published {
            claim: &balance,
            value: Fp2::ZERO,
            weight: f(27, 15),
        },
    ];
    let batch = Batch::new(union, &aa, &hh).unwrap();
    let parent = [0x42u8; 32];

    let cpu_enc = Bridge(WideBackendMode::CpuSequential);
    let gpu_enc = Bridge(WideBackendMode::Metal);

    metal_wide::reset_metal_wide_stats();
    let mut coins_cpu = Coins::from_fixture_rng(ZkRng::new(0x55AA_9901, b"b6b-eq-coins"));
    let a_cpu = tower
        .source_geometry()
        .commit_a_with(&a_msg, &ntt, &mut coins_cpu, &cpu_enc)
        .unwrap();
    let h_cpu = tower
        .source_geometry()
        .commit_h_with(&h_msg, &ntt, &mut coins_cpu, &cpu_enc)
        .unwrap();
    let (rung_cpu, w2_cpu) = tower
        .source_geometry()
        .prove_first_with(&batch, parent, &a_cpu, &h_cpu, &ntt, &mut coins_cpu, &cpu_enc)
        .unwrap();

    let mut coins_gpu = Coins::from_fixture_rng(ZkRng::new(0x55AA_9901, b"b6b-eq-coins"));
    let a_gpu = tower
        .source_geometry()
        .commit_a_with(&a_msg, &ntt, &mut coins_gpu, &gpu_enc)
        .unwrap();
    let h_gpu = tower
        .source_geometry()
        .commit_h_with(&h_msg, &ntt, &mut coins_gpu, &gpu_enc)
        .unwrap();
    let (rung_gpu, w2_gpu) = tower
        .source_geometry()
        .prove_first_with(&batch, parent, &a_gpu, &h_gpu, &ntt, &mut coins_gpu, &gpu_enc)
        .unwrap();

    // Codeword, salts, keyed leaves, and roots for A, H (including U tail), and W2 (paired lanes)
    assert_eq!(a_cpu.audit_codeword_and_salts(), a_gpu.audit_codeword_and_salts());
    assert_eq!(a_cpu.audit_keyed_leaves(), a_gpu.audit_keyed_leaves());
    assert_eq!(a_cpu.root(), a_gpu.root());

    assert_eq!(h_cpu.audit_codeword_and_salts(), h_gpu.audit_codeword_and_salts());
    assert_eq!(h_cpu.audit_keyed_leaves(), h_gpu.audit_keyed_leaves());
    assert_eq!(h_cpu.root(), h_gpu.root());

    assert_eq!(w2_cpu.audit_codeword_and_salts(), w2_gpu.audit_codeword_and_salts());
    assert_eq!(w2_cpu.audit_keyed_leaves(), w2_gpu.audit_keyed_leaves());
    assert_eq!(rung_cpu.w2_root, rung_gpu.w2_root);

    // First-rung replay transcript state and draw count equality
    let p_cpu = tower
        .source_geometry()
        .replay_first(&batch, parent, a_cpu.root(), h_cpu.root(), &rung_cpu)
        .unwrap();
    let p_gpu = tower
        .source_geometry()
        .replay_first(&batch, parent, a_gpu.root(), h_gpu.root(), &rung_gpu)
        .unwrap();
    assert_eq!(p_cpu.transcript().state(), p_gpu.transcript().state());
    assert_eq!(p_cpu.transcript().counter(), p_gpu.transcript().counter());
    assert!(p_cpu.transcript().counter() > 0);

    // Full tower proof wire-byte equality + independent CPU verification
    let mut tcoins_cpu = Coins::from_fixture_rng(ZkRng::new(0x77CC_3302, b"b6b-eq-tower"));
    let proof_cpu = tower
        .prove_with(&batch, parent, &a_cpu, &h_cpu, &ntt, &mut tcoins_cpu, &cpu_enc)
        .unwrap();
    let mut tcoins_gpu = Coins::from_fixture_rng(ZkRng::new(0x77CC_3302, b"b6b-eq-tower"));
    let proof_gpu = tower
        .prove_with(&batch, parent, &a_gpu, &h_gpu, &ntt, &mut tcoins_gpu, &gpu_enc)
        .unwrap();

    let wire = TowerWire::new(&tower);
    let bytes_cpu = wire.encode(&proof_cpu, &a_cpu.root(), &h_cpu.root()).unwrap();
    let bytes_gpu = wire.encode(&proof_gpu, &a_gpu.root(), &h_gpu.root()).unwrap();
    assert_eq!(bytes_cpu, bytes_gpu);
    tower
        .verify(&batch, parent, a_gpu.root(), h_gpu.root(), &proof_gpu, &ntt)
        .unwrap();

    // Explicit failure refusal: never fall back to CPU
    let mut fail_coins = Coins::from_fixture_rng(ZkRng::new(0x99EE_0001, b"b6b-eq-fail"));
    let err = tower
        .source_geometry()
        .commit_a_with(&a_msg, &ntt, &mut fail_coins, &FailingEncoder)
        .err();
    assert_eq!(err, Some(B6bErr::Backend));

    // 2. Full W16B6B production-scale geometry equivalence (word-for-word):
    //    A: 36x2^21, H: 42x2^21 (with U zero tail), W2 rate 1/32: 68x2^20, W2 rate 1/8: 68x2^18.
    let ntt21 = NttTables::new(21);
    let mut full_rng = ZkRng::new(0xB6B6_2026, b"b6b-full-scale");
    for &(label, rows, row_log, active_cols, ztail_rows, chunk_bytes) in &[
        ("A_36x2^21", 36usize, 21u32, (1usize << 20) + 275, 0usize, DEFAULT_MAX_CHUNK_BYTES),
        ("H_42x2^21_U", 42usize, 21u32, (1usize << 20) + 275, 2usize, DEFAULT_MAX_CHUNK_BYTES),
        ("W2_r32_68x2^20", 68usize, 20u32, (1usize << 15) + 120, 2usize, DEFAULT_MAX_CHUNK_BYTES),
        ("W2_r8_68x2^18", 68usize, 18u32, (1usize << 15) + 120, 2usize, 32 * (1 << 18) * 8),
    ] {
        let n = 1usize << row_log;
        let mut input = vec![Fp::ZERO; rows * n];
        let active_rows = rows - ztail_rows;
        for r in 0..rows {
            let row = &mut input[r * n..(r + 1) * n];
            let lim = if r < active_rows { active_cols } else { 1024 };
            for i in (0..lim).step_by(257) {
                row[i] = Fp::new(full_rng.next_u64() % P);
            }
            row[lim - 1] = Fp::new(full_rng.next_u64() % P);
        }
        let mut cpu = input.clone();
        let mut gpu = input;
        let t_cpu = std::time::Instant::now();
        CpuWideRowEncoder::parallel()
            .forward_rows(&mut cpu, row_log, &ntt21)
            .unwrap();
        let cpu_par_ms = t_cpu.elapsed().as_secs_f64() * 1000.0;
        let t_gpu = std::time::Instant::now();
        MetalWideRowEncoder::with_max_chunk_bytes(chunk_bytes)
            .forward_rows(&mut gpu, row_log, &ntt21)
            .unwrap();
        let gpu_ms = t_gpu.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(cpu, gpu, "word mismatch on {label}");
        eprintln!(
            "B6B-EQ-SCALE {label}: rows={rows} log={row_log} words={} cpu_par_ms={cpu_par_ms:.2} metal_ms={gpu_ms:.2} EXACT_MATCH",
            rows * n
        );
    }

    let (calls, chunks, rows, words, secs) = metal_wide::metal_wide_stats();
    eprintln!(
        "B6B-EQ-GATE PASS: wire_bytes={} replay_draws={} metal_calls={calls} chunks={chunks} rows={rows} words={words} metal_secs={secs:.4}",
        bytes_gpu.len(),
        p_gpu.transcript().counter()
    );
    assert!(calls >= 8 && chunks > calls && rows >= 36 + 42 + 68 + 68);
}
