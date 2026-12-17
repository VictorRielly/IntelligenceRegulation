//! [ZK60-METAL M0/M1, 2026-10-31] The Apple GPU commitment against the CPU oracle.
//!
//! Run with `cargo test --release --features gpu-metal --test zk60_metal_commit`.
//!
//! Every case compares the device result with zkp-core's own CPU code, never
//! with another device path:
//!   * M0: Goldilocks add / sub / mul on edge and random values (field.rs);
//!   * M1 plain: the column leaves, the Merkle root, gathered columns and
//!     row folds of `pcs::commit`;
//!   * M1 hiding: the salted root of `commit_zk_owned_with` and the complete
//!     `open_zk` bytes under the same RNG seed and transcript, unkeyed and under
//!     a tagged profile's column key (`commit_zk_owned_with_tag`).
//! Shapes cover one-chunk and many-chunk BLAKE3 columns (rows * 8 bytes up to
//! 17 chunks, so the chaining-value stack merges at several depths), several
//! rates, and a q > n pad case.
//!
//! Without the feature this file compiles one test that FAILS under
//! `HL_GPU_REQUIRED=1`, so a CPU-only build cannot pass a device gate vacuously.

#[test]
fn metal_required_gate_refuses_a_build_without_the_feature() {
    let required = std::env::var("HL_GPU_REQUIRED").map(|v| v == "1").unwrap_or(false);
    if !cfg!(feature = "gpu-metal") {
        println!("ZK60_METAL_SUMMARY {{\"executed_cases\":0,\"device\":\"built without --features gpu-metal\"}}");
        assert!(!required, "HL_GPU_REQUIRED=1 but this binary was built WITHOUT --features gpu-metal");
    }
}

#[cfg(feature = "gpu-metal")]
mod device {
    use hashline::field::{Fp, Fp2};
    use hashline::ntt::NttTables;
    use zkp_core::hashtag::HashTag;
    use zkp_core::merkle::MerkleTree;
    use zkp_core::pcs::{self, Cpu, PcsParams, Slice, Store, ZClaim, ZPart, ZkOpts};
    use zkp_core::rng::ZkRng;
    use zkp_core::transcript::Transcript;

    const P: u64 = 0xFFFF_FFFF_0000_0001;

    /// Serializes every Metal device test in this file so process-wide test
    /// overrides (`set_fused_rs_for_test`) and exact `FUSED_RS_CALLS` deltas
    /// cannot race across parallel test threads.
    static METAL_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

    struct FusedRsGuard(Option<bool>);
    impl Drop for FusedRsGuard {
        fn drop(&mut self) {
            hashline::gpu::set_fused_rs_for_test(self.0);
        }
    }

    struct SparseFoldGuard(Option<bool>);
    impl Drop for SparseFoldGuard {
        fn drop(&mut self) {
            hashline::gpu::metal_set_sparse_fold_for_test(self.0);
        }
    }

    struct OpenFastGuard {
        of: Option<bool>,
        st: Option<bool>,
        hg: Option<bool>,
    }
    impl OpenFastGuard {
        fn new(of: Option<bool>, st: Option<bool>, hg: Option<bool>) -> Self {
            Self {
                of: hashline::gpu::set_open_fast_for_test(of),
                st: hashline::gpu::set_open_skip_tables_for_test(st),
                hg: hashline::gpu::set_open_host_gather_for_test(hg),
            }
        }
    }
    impl Drop for OpenFastGuard {
        fn drop(&mut self) {
            hashline::gpu::set_open_fast_for_test(self.of);
            hashline::gpu::set_open_skip_tables_for_test(self.st);
            hashline::gpu::set_open_host_gather_for_test(self.hg);
        }
    }

    struct EnvVarGuard {
        key: &'static str,
        prev: Option<String>,
    }
    impl EnvVarGuard {
        fn new(key: &'static str) -> Self {
            Self { key, prev: std::env::var(key).ok() }
        }
    }
    impl Drop for EnvVarGuard {
        fn drop(&mut self) {
            match &self.prev {
                Some(v) => std::env::set_var(self.key, v),
                None => std::env::remove_var(self.key),
            }
        }
    }

    fn lock_device() -> std::sync::MutexGuard<'static, ()> {
        METAL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn rnd(seed: u64, len: usize) -> Vec<Fp> {
        let mut s = seed ^ 0x9E37_79B9_7F4A_7C15;
        (0..len)
            .map(|_| {
                s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
                let mut z = s;
                z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                Fp::new((z ^ (z >> 31)) % P)
            })
            .collect()
    }

    fn rnd2(seed: u64, len: usize) -> Vec<Fp2> {
        let a = rnd(seed, len);
        let b = rnd(seed ^ 0x55, len);
        a.into_iter().zip(b).map(|(x, y)| Fp2::new(x, y)).collect()
    }

    fn require_device() {
        // the backend entry points read HL_GPU; the direct calls below do not
        std::env::set_var("HL_GPU", "1");
        if let Err(e) = hashline::gpu::metal_probe_field(&[Fp::ONE], &[Fp::ONE]) {
            panic!("no usable Metal device: {e}");
        }
    }

    #[test]
    fn m0_field_ops_match_the_cpu_on_edges_and_random_values() {
        let _lock = lock_device();
        require_device();
        let edges = [0u64, 1, 2, P - 1, P - 2, 1 << 32, (1 << 32) - 1, (1 << 32) + 1, 1 << 63, (1 << 63) + 5, 0xFFFF_FFFF, P >> 1];
        let mut a = Vec::new();
        let mut b = Vec::new();
        for &x in &edges {
            for &y in &edges {
                a.push(Fp::new(x));
                b.push(Fp::new(y));
            }
        }
        a.extend(rnd(1, 100_000));
        b.extend(rnd(2, 100_000));
        let got = hashline::gpu::metal_probe_field(&a, &b).expect("probe");
        for (i, ((x, y), (s, d, m))) in a.iter().zip(&b).zip(&got).enumerate() {
            assert_eq!(*s, x.add(*y), "add #{i}: {x:?} {y:?}");
            assert_eq!(*d, x.sub(*y), "sub #{i}: {x:?} {y:?}");
            assert_eq!(*m, x.mul(*y), "mul #{i}: {x:?} {y:?}");
        }
        println!("ZK60_METAL_SUMMARY {{\"case\":\"m0-field\",\"pairs\":{}}}", a.len());
    }

    /// (log_cols, inv_rate, rows): rows * 8 bytes per column = 1 .. 17 BLAKE3 chunks.
    const SHAPES: [(u32, usize, usize); 9] =
        [(3, 4, 1), (4, 4, 5), (6, 4, 8), (8, 2, 127), (8, 4, 128), (8, 4, 129), (10, 4, 300), (12, 4, 1100), (6, 8, 2049)];

    fn params(log_cols: u32, inv_rate: usize) -> PcsParams {
        PcsParams { log_cols, inv_rate, num_col_checks: 8 }
    }

    #[test]
    fn m1_plain_commit_leaves_root_columns_and_folds_match_the_cpu() {
        let _lock = lock_device();
        require_device();
        let ntt = NttTables::new(16);
        let sf_on = hashline::gpu::metal_sparse_fold_for_test();
        let dev_fold_on = std::env::var("HL_METAL_DEVICE_FOLD").map(|v| v == "1").unwrap_or(false);
        let sf_before = hashline::gpu::metal_sparse_fold_calls_for_test();
        let fb_before = hashline::gpu::metal_sparse_fold_fallbacks_for_test();
        for (si, &(log_cols, ir, rows)) in SHAPES.iter().enumerate() {
            let p = params(log_cols, ir);
            let (n, nn) = (p.cols(), p.enc_cols());
            let data = rnd(10 + si as u64, rows * n);
            let cpu = pcs::commit(&p, &data, &ntt);
            let encoded = match &cpu.store {
                Store::Host { encoded } => encoded.clone(),
                Store::Device(never) => match *never {},
            };
            let (mc, leaves) = hashline::gpu::metal_commit(&p, &data, &ntt).expect("metal commit");
            assert_eq!(leaves, pcs::hash_columns(&encoded, rows, nn), "shape {si}: leaves");
            assert_eq!(MerkleTree::build(leaves).root(), cpu.tree.root(), "shape {si}: root");
            let idx: Vec<usize> = [0, 1, nn / 2, nn - 1, 7 % nn, (nn / 3) | 1, 0].iter().map(|&j| j % nn).collect();
            let cols = mc.columns(&idx).expect("columns");
            for (c, &j) in cols.iter().zip(&idx) {
                let want: Vec<Fp> = (0..rows).map(|i| encoded[i * nn + j]).collect();
                assert_eq!(*c, want, "shape {si}: column {j}");
            }
            let rhos = vec![rnd2(100 + si as u64, rows), rnd2(200 + si as u64, rows)];
            let got = mc.fold_rows(&rhos).expect("fold");
            for (g, rho) in rhos.iter().enumerate() {
                for j in 0..n {
                    let mut acc = Fp2::ZERO;
                    for i in 0..rows {
                        acc = acc.add(rho[i].mul_base(encoded[i * nn + j * ir]));
                    }
                    assert_eq!(got[g][j], acc, "shape {si}: fold {g} col {j}");
                }
            }
        }
        let sf_delta = hashline::gpu::metal_sparse_fold_calls_for_test() - sf_before;
        let fb_delta = hashline::gpu::metal_sparse_fold_fallbacks_for_test() - fb_before;
        assert_eq!(fb_delta, 0, "m1-plain: unexpected sparse fold fallback");
        if sf_on && !dev_fold_on {
            assert_eq!(sf_delta, SHAPES.len() as u64, "m1-plain: expected exact {} sparse fold dispatches", SHAPES.len());
        } else {
            assert_eq!(sf_delta, 0, "m1-plain: sparse fold dispatched when off");
        }
        println!("ZK60_METAL_SUMMARY {{\"case\":\"m1-plain\",\"shapes\":{},\"sparse_folds\":{sf_delta}}}", SHAPES.len());
    }

    /// claims touching data rows and a mask row through one shared column key,
    /// as `assert_mask_sites` requires; the last three rows are masks.
    fn claims(rows: usize, log_cols: u32, seed: u64) -> Vec<ZClaim> {
        let n = 1usize << log_cols;
        let r = rnd2(seed, log_cols as usize);
        let e = Fp2::new(Fp::new(99991), Fp::new(7));
        vec![
            ZClaim {
                parts: vec![
                    ZPart { slice: Slice { offset: 0, log_size: log_cols }, coef: Fp2::ONE.sub(e), point: r.clone() },
                    ZPart { slice: Slice { offset: (rows - 3) * n, log_size: log_cols }, coef: e, point: r.clone() },
                ],
                value: Fp2::ZERO,
            },
            ZClaim {
                parts: vec![ZPart { slice: Slice { offset: (rows - 2) * n, log_size: log_cols }, coef: Fp2::ONE, point: vec![] }],
                value: Fp2::ZERO,
            },
        ]
    }

    fn zk_pair(tag: Option<&HashTag>) {
        let _lock = lock_device();
        require_device();
        let ntt = NttTables::new(16);
        let backend = hashline::gpu::backend();
        let sf_on = hashline::gpu::metal_sparse_fold_for_test();
        let dev_fold_on = std::env::var("HL_METAL_DEVICE_FOLD").map(|v| v == "1").unwrap_or(false);
        let sf_before = hashline::gpu::metal_sparse_fold_calls_for_test();
        let fb_before = hashline::gpu::metal_sparse_fold_fallbacks_for_test();
        let mut cases = 0usize;
        // q_pad = num_col_checks = 8; the (3, 4, 9) shape has n = 8 < q... see below
        for (si, &(log_cols, ir, rows0)) in SHAPES.iter().enumerate() {
            let rows = rows0.max(4);
            let p = params(log_cols, ir);
            let n = p.cols();
            // q > n happens for log_cols = 3 (n = 8) with q_pad 12: the interleaved pad branch
            let q = if log_cols == 3 { 12 } else { 8 };
            if n + q > p.enc_cols() {
                continue;
            }
            let zk = ZkOpts { q_pad: q, coset: Fp::new(7) };
            let data = rnd(500 + si as u64, rows * n);
            let make = |use_dev: bool| {
                let mut rng = ZkRng::new(42 + si as u64, b"metal-zk-test");
                match (tag, use_dev) {
                    (None, false) => pcs::commit_zk_owned_with(&Cpu, &p, data.clone(), &ntt, &zk, &mut rng),
                    (Some(t), false) => pcs::commit_zk_owned_with_tag(&Cpu, &p, data.clone(), &ntt, &zk, &mut rng, t),
                    _ => unreachable!(),
                }
            };
            let mut cpu = make(false);
            let mut rng = ZkRng::new(42 + si as u64, b"metal-zk-test");
            let mut dev = match tag {
                None => pcs::commit_zk_owned_with(&backend, &p, data.clone(), &ntt, &zk, &mut rng),
                Some(t) => pcs::commit_zk_owned_with_tag(&backend, &p, data.clone(), &ntt, &zk, &mut rng, t),
            };
            assert!(matches!(dev.cm.store, Store::Device(_)), "shape {si}: the Metal backend declined");
            assert_eq!(dev.commitment().root, cpu.commitment().root, "shape {si}: salted root");
            for cm in [&mut cpu.mask_rows, &mut dev.mask_rows] {
                *cm = vec![rows - 3, rows - 2];
            }
            cpu.prox_mask_row = Some(rows - 1);
            dev.prox_mask_row = Some(rows - 1);
            let cl = claims(rows, log_cols, 900 + si as u64);
            let mut t1 = Transcript::new(b"metal-open");
            let mut t2 = Transcript::new(b"metal-open");
            let o1 = pcs::open_zk(&cpu, &cl, &mut t1);
            let o2 = pcs::open_zk(&dev, &cl, &mut t2);
            let (mut b1, mut b2) = (Vec::new(), Vec::new());
            o1.write_bytes(&mut b1);
            o2.write_bytes(&mut b2);
            assert_eq!(b1, b2, "shape {si}: opening bytes");
            assert_eq!(t1.challenge_fp2(), t2.challenge_fp2(), "shape {si}: transcript state after the opening");
            cases += 1;
        }
        assert!(cases >= 8, "too few zk shapes ran: {cases}");
        let sf_delta = hashline::gpu::metal_sparse_fold_calls_for_test() - sf_before;
        let fb_delta = hashline::gpu::metal_sparse_fold_fallbacks_for_test() - fb_before;
        assert_eq!(fb_delta, 0, "m1-zk: unexpected sparse fold fallback");
        if sf_on && !dev_fold_on {
            assert_eq!(sf_delta, cases as u64, "m1-zk: expected exact {cases} sparse fold dispatches");
        } else {
            assert_eq!(sf_delta, 0, "m1-zk: sparse fold dispatched when off");
        }
        println!("ZK60_METAL_SUMMARY {{\"case\":\"m1-zk{}\",\"shapes\":{cases},\"sparse_folds\":{sf_delta}}}", if tag.is_some() { "-keyed" } else { "" });
    }

    #[test]
    fn m1_zk_commit_and_opening_bytes_match_the_cpu() {
        zk_pair(None);
    }

    #[test]
    fn m1_keyed_zk_commit_and_opening_bytes_match_the_cpu() {
        zk_pair(Some(&HashTag::for_profile("hashline-zk-mr1/metal-test/1")));
    }

    /// [OPT-NEXT-1] Fused DIF-INTT -> DIT-FWD zero-gather coset RS encoder
    /// (`HL_METAL_FUSED_RS=1`) matches BOTH the reference 4-pass Metal path and
    /// zkp-core's CPU oracle word-for-word (leaves, roots, sampled encoded
    /// columns, row folds, and complete `OpeningZk` bytes) across:
    ///   * `(log_n=14, inv_rate=2, q=280)` (W16R2 A/H),
    ///   * `(log_n=14, inv_rate=4, q=256)` (R13/B),
    ///   * `(log_n=12, inv_rate=4, q=256)` (Stage A/H, multi-chunk BLAKE3),
    ///   * `(log_n=12/13, inv_rate=2/4)` + high-`q` (`n/2 < q <= n`),
    ///   * `(log_n=14, inv_rate=2, q=0)` (and other plain RS geometries),
    ///   * plus clean fallback on `log_n < 12` and `q > n`.
    #[test]
    fn m1_fused_rs_matches_reference_and_cpu_byte_for_byte() {
        let _lock = lock_device();
        require_device();
        let _guard = FusedRsGuard(hashline::gpu::set_fused_rs_for_test(Some(false)));
        assert!(!hashline::gpu::fused_rs_for_test(), "frs0 override did not disable fused RS");
        assert_eq!(hashline::gpu::set_fused_rs_for_test(Some(true)), Some(false));
        assert!(hashline::gpu::fused_rs_for_test(), "frs1 override did not enable fused RS");
        assert_eq!(hashline::gpu::set_fused_rs_for_test(Some(false)), Some(true));

        let ntt16 = NttTables::new(16);
        let ntt18 = NttTables::new(18);
        let backend = hashline::gpu::backend();
        let tag = HashTag::for_profile("hashline-zk-mr1/metal-test/1");
        let raw_key = [0x5Au8; 32];

        // (log_cols, inv_rate, q, rows, use_ntt18, expect_fused)
        let zk_shapes: [(u32, usize, usize, usize, bool, bool); 14] = [
            (14, 2, 280, 6, true, true),     // W16R2 A/H (k_inv_dif_top_3 + k_inv_fwd_fused_r1, max_log > log_nn)
            (14, 4, 256, 5, false, true),    // R13/B (k_inv_dif_top_3 + k_inv_fwd_fused_r2, max_log == log_nn)
            (12, 4, 256, 130, false, true),  // Stage A/H + multi-chunk BLAKE3 (k_inv_dif_top_1 + k_inv_fwd_fused_r2)
            (12, 2, 256, 5, false, true),    // Stage rate-1/2 (k_inv_dif_top_1 + k_inv_fwd_fused_r1)
            (12, 2, 2500, 4, false, true),   // High-q (n/2 < q <= n): exercises both idx0 < q and idx1 < q
            (12, 2, 4096, 4, false, true),   // Exact boundary q == n (rate-1/2)
            (12, 4, 4096, 4, false, true),   // Exact gate boundary q == n (rate-1/4, exercises k_inv_fwd_fused_r2)
            (13, 2, 280, 5, false, true),    // Mid rate-1/2 (k_inv_dif_top_2 + k_inv_fwd_fused_r1)
            (13, 4, 256, 5, true, true),     // Mid rate-1/4 (k_inv_dif_top_2 + k_inv_fwd_fused_r2)
            (10, 4, 8, 5, false, false),     // Fallback: log_n < 12
            (3, 4, 12, 5, false, false),     // Fallback: log_n < 12 and q > n
            (12, 4, 4097, 4, false, false),  // Fallback: log_n == 12 but q > n
            (15, 2, 256, 4, true, false),    // Fallback: log_n > 14
            (12, 8, 256, 4, false, false),   // Fallback: rate_log == 3 (inv_rate == 8)
        ];

        for (si, &(log_cols, ir, q, rows, use18, expect_fused)) in zk_shapes.iter().enumerate() {
            let ntt = if use18 { &ntt18 } else { &ntt16 };
            let p = params(log_cols, ir);
            let (n, nn) = (p.cols(), p.enc_cols());
            let zk = ZkOpts { q_pad: q, coset: Fp::new(7) };
            let data = rnd(7000 + si as u64, rows * n);
            let pads = rnd(8000 + si as u64, rows * q);
            let pows = pcs::coset_powers(zk.coset, nn);
            let idx: Vec<usize> = [0, 1, 2, 3, 2047 % nn, 2048 % nn, nn / 2, nn - 1, (nn / 3) | 1].into_iter().map(|j| j % nn).collect();
            let rhos = vec![rnd2(9100 + si as u64, rows), rnd2(9200 + si as u64, rows)];
            let want_delta = u64::from(expect_fused);

            // 1. Direct metal_commit_zk: frs0 vs frs1 (leaves, raw encoded columns, folds), unkeyed and keyed.
            for key in [None, Some(&raw_key)] {
                hashline::gpu::set_fused_rs_for_test(Some(false));
                let c0_before = hashline::gpu::fused_rs_calls_for_test();
                let (mc0, leaves0) = hashline::gpu::metal_commit_zk(&p, &data, &pads, &pows, ntt, key).expect("metal_commit_zk frs0");
                assert_eq!(hashline::gpu::fused_rs_calls_for_test() - c0_before, 0, "zk shape {si}: frs0 must not dispatch fused RS");
                hashline::gpu::set_fused_rs_for_test(Some(true));
                let c1_before = hashline::gpu::fused_rs_calls_for_test();
                let (mc1, leaves1) = hashline::gpu::metal_commit_zk(&p, &data, &pads, &pows, ntt, key).expect("metal_commit_zk frs1");
                assert_eq!(
                    hashline::gpu::fused_rs_calls_for_test() - c1_before,
                    want_delta,
                    "zk shape {si}: direct metal_commit_zk fused RS delta"
                );
                assert_eq!(leaves1, leaves0, "zk shape {si} (log_n={log_cols}, ir={ir}, q={q}, keyed={}): leaves", key.is_some());
                assert_eq!(mc1.columns(&idx).expect("cols1"), mc0.columns(&idx).expect("cols0"), "zk shape {si}: encoded columns");
                assert_eq!(mc1.fold_rows(&rhos).expect("fold1"), mc0.fold_rows(&rhos).expect("fold0"), "zk shape {si}: folds");
            }

            // 2. Full commit_zk + open_zk: CPU oracle vs Metal frs0 vs Metal frs1, unkeyed and tagged.
            for maybe_tag in [None, Some(&tag)] {
                let mut r_cpu = ZkRng::new(4200 + si as u64, b"metal-frs-test");
                let mut cpu = match maybe_tag {
                    None => pcs::commit_zk_owned_with(&Cpu, &p, data.clone(), ntt, &zk, &mut r_cpu),
                    Some(t) => pcs::commit_zk_owned_with_tag(&Cpu, &p, data.clone(), ntt, &zk, &mut r_cpu, t),
                };
                hashline::gpu::set_fused_rs_for_test(Some(false));
                let c0_open = hashline::gpu::fused_rs_calls_for_test();
                let mut r_dev0 = ZkRng::new(4200 + si as u64, b"metal-frs-test");
                let mut dev0 = match maybe_tag {
                    None => pcs::commit_zk_owned_with(&backend, &p, data.clone(), ntt, &zk, &mut r_dev0),
                    Some(t) => pcs::commit_zk_owned_with_tag(&backend, &p, data.clone(), ntt, &zk, &mut r_dev0, t),
                };
                assert_eq!(hashline::gpu::fused_rs_calls_for_test() - c0_open, 0, "zk shape {si}: commit_zk frs0 must not dispatch fused RS");
                hashline::gpu::set_fused_rs_for_test(Some(true));
                let c1_open = hashline::gpu::fused_rs_calls_for_test();
                let mut r_dev1 = ZkRng::new(4200 + si as u64, b"metal-frs-test");
                let mut dev1 = match maybe_tag {
                    None => pcs::commit_zk_owned_with(&backend, &p, data.clone(), ntt, &zk, &mut r_dev1),
                    Some(t) => pcs::commit_zk_owned_with_tag(&backend, &p, data.clone(), ntt, &zk, &mut r_dev1, t),
                };
                assert_eq!(
                    hashline::gpu::fused_rs_calls_for_test() - c1_open,
                    want_delta,
                    "zk shape {si}: commit_zk frs1 fused RS delta"
                );
                assert!(matches!(dev0.cm.store, Store::Device(_)), "zk shape {si}: frs0 declined");
                assert!(matches!(dev1.cm.store, Store::Device(_)), "zk shape {si}: frs1 declined");
                assert_eq!(dev1.commitment().root, cpu.commitment().root, "zk shape {si}: frs1 vs CPU salted root");
                assert_eq!(dev1.commitment().root, dev0.commitment().root, "zk shape {si}: frs1 vs frs0 salted root");

                for mr in [&mut cpu.mask_rows, &mut dev0.mask_rows, &mut dev1.mask_rows] {
                    *mr = vec![rows - 3, rows - 2];
                }
                cpu.prox_mask_row = Some(rows - 1);
                dev0.prox_mask_row = Some(rows - 1);
                dev1.prox_mask_row = Some(rows - 1);
                let cl = claims(rows, log_cols, 9500 + si as u64);
                let (mut tc, mut t0, mut t1) = (Transcript::new(b"metal-frs-open"), Transcript::new(b"metal-frs-open"), Transcript::new(b"metal-frs-open"));
                let oc = pcs::open_zk(&cpu, &cl, &mut tc);
                let o0 = pcs::open_zk(&dev0, &cl, &mut t0);
                let o1 = pcs::open_zk(&dev1, &cl, &mut t1);
                let (mut bc, mut b0, mut b1) = (Vec::new(), Vec::new(), Vec::new());
                oc.write_bytes(&mut bc);
                o0.write_bytes(&mut b0);
                o1.write_bytes(&mut b1);
                assert_eq!(b1, bc, "zk shape {si} (log_n={log_cols}, ir={ir}, q={q}): frs1 vs CPU OpeningZk bytes");
                assert_eq!(b1, b0, "zk shape {si} (log_n={log_cols}, ir={ir}, q={q}): frs1 vs frs0 OpeningZk bytes");
                assert_eq!(t1.challenge_fp2(), tc.challenge_fp2(), "zk shape {si}: transcript after opening");
            }
        }

        // 3. Plain RS (q = 0): (log_n=14, inv_rate=2, q=0) and sibling geometries vs CPU and frs0.
        let plain_shapes: [(u32, usize, usize, bool); 4] = [
            (14, 2, 6, true),
            (14, 4, 5, false),
            (13, 2, 5, false),
            (12, 4, 5, false),
        ];
        for (si, &(log_cols, ir, rows, use18)) in plain_shapes.iter().enumerate() {
            let ntt = if use18 { &ntt18 } else { &ntt16 };
            let p = params(log_cols, ir);
            let (n, nn) = (p.cols(), p.enc_cols());
            let data = rnd(12000 + si as u64, rows * n);
            let cpu = pcs::commit(&p, &data, ntt);
            let encoded = match &cpu.store {
                Store::Host { encoded } => encoded.clone(),
                Store::Device(never) => match *never {},
            };
            let cpu_leaves = pcs::hash_columns(&encoded, rows, nn);

            hashline::gpu::set_fused_rs_for_test(Some(false));
            let c0_before = hashline::gpu::fused_rs_calls_for_test();
            let (mc0, leaves0) = hashline::gpu::metal_commit(&p, &data, ntt).expect("metal_commit frs0");
            assert_eq!(hashline::gpu::fused_rs_calls_for_test() - c0_before, 0, "plain shape {si}: frs0 must not dispatch fused RS");
            hashline::gpu::set_fused_rs_for_test(Some(true));
            let c1_before = hashline::gpu::fused_rs_calls_for_test();
            let (mc1, leaves1) = hashline::gpu::metal_commit(&p, &data, ntt).expect("metal_commit frs1");
            assert_eq!(hashline::gpu::fused_rs_calls_for_test() - c1_before, 1, "plain shape {si}: expected exact 1 fused RS dispatch");

            assert_eq!(leaves1, cpu_leaves, "plain shape {si} (log_n={log_cols}, ir={ir}, q=0): frs1 vs CPU leaves");
            assert_eq!(leaves1, leaves0, "plain shape {si} (log_n={log_cols}, ir={ir}, q=0): frs1 vs frs0 leaves");
            assert_eq!(MerkleTree::build(leaves1).root(), cpu.tree.root(), "plain shape {si}: root");

            let idx: Vec<usize> = [0, 1, 2047 % nn, 2048 % nn, nn / 2, nn - 1, (nn / 3) | 1].into_iter().map(|j| j % nn).collect();
            let cols0 = mc0.columns(&idx).expect("plain cols0");
            let cols1 = mc1.columns(&idx).expect("plain cols1");
            assert_eq!(cols1, cols0, "plain shape {si}: frs1 vs frs0 columns");
            for (c, &j) in cols1.iter().zip(&idx) {
                let want: Vec<Fp> = (0..rows).map(|i| encoded[i * nn + j]).collect();
                assert_eq!(*c, want, "plain shape {si}: column {j}");
            }
            let rhos = vec![rnd2(13000 + si as u64, rows), rnd2(13100 + si as u64, rows)];
            assert_eq!(mc1.fold_rows(&rhos).expect("plain fold1"), mc0.fold_rows(&rhos).expect("plain fold0"), "plain shape {si}: folds");
        }

        println!(
            "ZK60_METAL_SUMMARY {{\"case\":\"m1-fused-rs\",\"zk_shapes\":{},\"plain_shapes\":{}}}",
            zk_shapes.len(),
            plain_shapes.len()
        );
    }

    /// [OPT-NEXT-1] Exact installed W16R2 Shieldstral classifier commitment
    /// geometries: A (2,504 rows, log_n=14, inv_rate=2, q=280, keyed),
    /// H (2,606 rows, log_n=14, inv_rate=2, q=280, keyed), traced W16R2
    /// boundary (38 rows, log_n=14, inv_rate=2, q=280, keyed), and R13
    /// boundary (38 rows, log_n=14, inv_rate=4, q=256, keyed). Checks frs1
    /// against BOTH CPU oracle and Metal frs0 on roots, leaves, sampled encoded
    /// columns, row folds, complete `OpeningZk` bytes, and post-opening
    /// transcript challenge, with exact `FUSED_RS_CALLS` delta anti-vacuity.
    #[test]
    fn m1_fused_rs_classifier_exact_shapes() {
        let _lock = lock_device();
        require_device();
        let _guard = FusedRsGuard(hashline::gpu::set_fused_rs_for_test(Some(false)));

        let ntt18 = NttTables::new(18);
        let backend = hashline::gpu::backend();
        let tag = HashTag::for_profile("hashline-zk-mr1/metal-test/1");
        let raw_key = tag.node_key().expect("keyed tag");

        // (label, log_cols, inv_rate, q, rows)
        let cls_shapes: [(&str, u32, usize, usize, usize); 4] = [
            ("w16r2_block_a", 14, 2, 280, 2504),
            ("w16r2_block_h", 14, 2, 280, 2606),
            ("w16r2_boundary_traced", 14, 2, 280, 38),
            ("r13_boundary", 14, 4, 256, 38),
        ];

        for (si, &(label, log_cols, ir, q, rows)) in cls_shapes.iter().enumerate() {
            let p = params(log_cols, ir);
            let (n, nn) = (p.cols(), p.enc_cols());
            let zk = ZkOpts { q_pad: q, coset: Fp::new(7) };
            let data = rnd(21000 + si as u64, rows * n);
            let pads = rnd(22000 + si as u64, rows * q);
            let pows = pcs::coset_powers(zk.coset, nn);
            let idx: Vec<usize> = [0, 1, 2, 2047, 2048, nn / 2, nn - 1, (nn / 3) | 1]
                .into_iter()
                .map(|j| j % nn)
                .collect();
            let rhos = vec![rnd2(23000 + si as u64, rows), rnd2(23100 + si as u64, rows)];

            // 1. Direct keyed metal_commit_zk: frs0 vs frs1 (leaves, columns, row folds) + exact delta.
            hashline::gpu::set_fused_rs_for_test(Some(false));
            let c0_before = hashline::gpu::fused_rs_calls_for_test();
            let (mc0, leaves0) = hashline::gpu::metal_commit_zk(&p, &data, &pads, &pows, &ntt18, Some(&raw_key))
                .expect("metal_commit_zk frs0");
            assert_eq!(hashline::gpu::fused_rs_calls_for_test() - c0_before, 0, "{label}: frs0 dispatched fused RS");

            hashline::gpu::set_fused_rs_for_test(Some(true));
            let c1_before = hashline::gpu::fused_rs_calls_for_test();
            let (mc1, leaves1) = hashline::gpu::metal_commit_zk(&p, &data, &pads, &pows, &ntt18, Some(&raw_key))
                .expect("metal_commit_zk frs1");
            assert_eq!(
                hashline::gpu::fused_rs_calls_for_test() - c1_before,
                1,
                "{label}: expected exact 1 fused RS dispatch"
            );
            assert_eq!(leaves1, leaves0, "{label}: frs1 vs frs0 leaves");
            assert_eq!(mc1.columns(&idx).expect("cols1"), mc0.columns(&idx).expect("cols0"), "{label}: columns");
            assert_eq!(mc1.fold_rows(&rhos).expect("fold1"), mc0.fold_rows(&rhos).expect("fold0"), "{label}: folds");
            drop((mc0, mc1, leaves0, leaves1));

            // 2. Full tagged commit_zk + open_zk: CPU oracle vs Metal frs0 vs Metal frs1.
            let mut r_cpu = ZkRng::new(24000 + si as u64, b"metal-frs-cls");
            let mut cpu = pcs::commit_zk_owned_with_tag(&Cpu, &p, data.clone(), &ntt18, &zk, &mut r_cpu, &tag);

            hashline::gpu::set_fused_rs_for_test(Some(false));
            let c0_open = hashline::gpu::fused_rs_calls_for_test();
            let mut r_dev0 = ZkRng::new(24000 + si as u64, b"metal-frs-cls");
            let mut dev0 = pcs::commit_zk_owned_with_tag(&backend, &p, data.clone(), &ntt18, &zk, &mut r_dev0, &tag);
            assert_eq!(hashline::gpu::fused_rs_calls_for_test() - c0_open, 0, "{label}: commit_zk frs0 dispatched fused RS");

            hashline::gpu::set_fused_rs_for_test(Some(true));
            let c1_open = hashline::gpu::fused_rs_calls_for_test();
            let mut r_dev1 = ZkRng::new(24000 + si as u64, b"metal-frs-cls");
            let mut dev1 = pcs::commit_zk_owned_with_tag(&backend, &p, data, &ntt18, &zk, &mut r_dev1, &tag);
            assert_eq!(
                hashline::gpu::fused_rs_calls_for_test() - c1_open,
                1,
                "{label}: commit_zk_owned_with_tag expected exact 1 fused RS dispatch"
            );
            assert!(matches!(dev0.cm.store, Store::Device(_)), "{label}: frs0 declined");
            assert!(matches!(dev1.cm.store, Store::Device(_)), "{label}: frs1 declined");
            assert_eq!(dev1.commitment().root, cpu.commitment().root, "{label}: frs1 vs CPU salted root");
            assert_eq!(dev1.commitment().root, dev0.commitment().root, "{label}: frs1 vs frs0 salted root");

            for mr in [&mut cpu.mask_rows, &mut dev0.mask_rows, &mut dev1.mask_rows] {
                *mr = vec![rows - 3, rows - 2];
            }
            cpu.prox_mask_row = Some(rows - 1);
            dev0.prox_mask_row = Some(rows - 1);
            dev1.prox_mask_row = Some(rows - 1);
            let cl = claims(rows, log_cols, 25000 + si as u64);
            let (mut tc, mut t0, mut t1) = (
                Transcript::new(b"metal-frs-cls-open"),
                Transcript::new(b"metal-frs-cls-open"),
                Transcript::new(b"metal-frs-cls-open"),
            );
            let oc = pcs::open_zk(&cpu, &cl, &mut tc);
            let o0 = pcs::open_zk(&dev0, &cl, &mut t0);
            let o1 = pcs::open_zk(&dev1, &cl, &mut t1);
            let (mut bc, mut b0, mut b1) = (Vec::new(), Vec::new(), Vec::new());
            oc.write_bytes(&mut bc);
            o0.write_bytes(&mut b0);
            o1.write_bytes(&mut b1);
            assert_eq!(b1, bc, "{label}: frs1 vs CPU OpeningZk bytes");
            assert_eq!(b1, b0, "{label}: frs1 vs frs0 OpeningZk bytes");
            assert_eq!(t1.challenge_fp2(), tc.challenge_fp2(), "{label}: transcript after opening");
        }

        println!(
            "ZK60_METAL_SUMMARY {{\"case\":\"m1-fused-rs-classifier\",\"shapes\":{}}}",
            cls_shapes.len()
        );
    }

    /// [Opt 1 + OPT-NEXT-1, M4 + L8] Composed sparse-fold + fused-RS byte parity
    /// across installed classifier shapes (holding `METAL_TEST_LOCK`), asserting
    /// exact `SPARSE_FOLD_CALLS`, `SPARSE_FOLD_FALLBACKS`, and `FUSED_RS_CALLS` deltas.
    #[test]
    fn m1_sparse_fold_and_fused_rs_composed_parity() {
        let _lock = lock_device();
        require_device();
        let _frs_guard = FusedRsGuard(hashline::gpu::set_fused_rs_for_test(Some(false)));
        let _sf_guard = SparseFoldGuard(hashline::gpu::metal_set_sparse_fold_for_test(Some(false)));

        let ntt18 = NttTables::new(18);
        let backend = hashline::gpu::backend();
        let tag = HashTag::for_profile("hashline-zk-mr1/metal-test/1");

        // Installed classifier geometries covering log_cols in {8, 12, 14}
        let shapes: [(&str, u32, usize, usize, usize, u64); 5] = [
            ("w16r2_block_a", 14, 2, 280, 2504, 1),
            ("w16r2_block_h", 14, 2, 280, 2606, 1),
            ("w16r2_boundary_traced", 14, 2, 280, 38, 1),
            ("w16r2_log12_76", 12, 4, 256, 76, 1),
            ("w16r2_log8_6", 8, 4, 256, 6, 0),
        ];

        for (si, &(label, log_cols, ir, q, rows, exp_frs)) in shapes.iter().enumerate() {
            let p = params(log_cols, ir);
            let zk = ZkOpts { q_pad: q, coset: Fp::new(7) };
            let data = rnd(31000 + si as u64, rows * p.cols());
            let cl = claims(rows, log_cols, 35000 + si as u64);

            // Reference: CPU oracle
            let mut r_cpu = ZkRng::new(34000 + si as u64, b"metal-sf-frs");
            let mut cpu = pcs::commit_zk_owned_with_tag(&Cpu, &p, data.clone(), &ntt18, &zk, &mut r_cpu, &tag);
            cpu.mask_rows = vec![rows - 3, rows - 2];
            cpu.prox_mask_row = Some(rows - 1);
            let mut t_cpu = Transcript::new(b"metal-sf-frs-open");
            let o_cpu = pcs::open_zk(&cpu, &cl, &mut t_cpu);
            let mut b_cpu = Vec::new();
            o_cpu.write_bytes(&mut b_cpu);
            let tr_cpu = t_cpu.challenge_fp2();

            for (frs_on, sf_on, arm) in [(false, false, "frs0+sf0"), (false, true, "frs0+sf1"), (true, true, "frs1+sf1")] {
                hashline::gpu::set_fused_rs_for_test(Some(frs_on));
                hashline::gpu::metal_set_sparse_fold_for_test(Some(sf_on));
                let frs_before = hashline::gpu::fused_rs_calls_for_test();
                let sf_before = hashline::gpu::metal_sparse_fold_calls_for_test();
                let fb_before = hashline::gpu::metal_sparse_fold_fallbacks_for_test();

                let mut r_dev = ZkRng::new(34000 + si as u64, b"metal-sf-frs");
                let mut dev = pcs::commit_zk_owned_with_tag(&backend, &p, data.clone(), &ntt18, &zk, &mut r_dev, &tag);
                assert!(matches!(dev.cm.store, Store::Device(_)), "{label}/{arm}: Metal declined");
                assert_eq!(dev.commitment().root, cpu.commitment().root, "{label}/{arm}: root mismatch");
                dev.mask_rows = vec![rows - 3, rows - 2];
                dev.prox_mask_row = Some(rows - 1);

                let mut t_dev = Transcript::new(b"metal-sf-frs-open");
                let o_dev = pcs::open_zk(&dev, &cl, &mut t_dev);
                let mut b_dev = Vec::new();
                o_dev.write_bytes(&mut b_dev);

                let frs_delta = hashline::gpu::fused_rs_calls_for_test() - frs_before;
                let sf_delta = hashline::gpu::metal_sparse_fold_calls_for_test() - sf_before;
                let fb_delta = hashline::gpu::metal_sparse_fold_fallbacks_for_test() - fb_before;

                assert_eq!(b_dev, b_cpu, "{label}/{arm}: OpeningZk bytes mismatch");
                assert_eq!(t_dev.challenge_fp2(), tr_cpu, "{label}/{arm}: transcript mismatch");
                assert_eq!(frs_delta, if frs_on { exp_frs } else { 0 }, "{label}/{arm}: FUSED_RS_CALLS delta");
                assert_eq!(fb_delta, 0, "{label}/{arm}: unexpected sparse fold fallback");
                if sf_on {
                    assert_eq!(sf_delta, 1, "{label}/{arm}: expected exact 1 SPARSE_FOLD_CALLS dispatch");
                } else {
                    assert_eq!(sf_delta, 0, "{label}/{arm}: sf0 dispatched sparse fold");
                }
            }
        }
        println!("ZK60_METAL_SUMMARY {{\"case\":\"m1-sparse-fold-composed\",\"shapes\":{}}}", shapes.len());
    }

    /// [OPT-NEXT-2b] Row-outer tiled host gather (`gather_columns_host_tiled` /
    /// `MetalCommit::columns_host_tiled`) matches `gather_columns_device`
    /// (`MetalCommit::columns`) word-for-word across `rows in {1, 6, 38, 76, 2504, 2606}`
    /// including duplicate indices in `idx`, both `q = 280` and power-of-two `q = 256`,
    /// empty `idx`, `rows == 0`, and out-of-range error refusal.
    #[test]
    fn m1_host_tiled_gather_matches_device_gather() {
        let _lock = lock_device();
        require_device();
        let _hg_env = EnvVarGuard::new("HL_METAL_HOST_GATHER");
        std::env::remove_var("HL_METAL_HOST_GATHER");

        // Direct empty / zero-row edge cases + counter anti-vacuity.
        let c0 = hashline::gpu::host_tiled_gather_calls_for_test();
        assert!(hashline::gpu::gather_columns_host_tiled(&[], 0, 8, &[]).is_empty());
        assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - c0, 1);

        let c1 = hashline::gpu::host_tiled_gather_calls_for_test();
        let zero_rows = hashline::gpu::gather_columns_host_tiled(&[], 0, 8, &[0, 3, 3]);
        assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - c1, 1);
        assert_eq!(zero_rows.len(), 3);
        assert!(zero_rows.iter().all(|col| col.is_empty()));

        let ntt = NttTables::new(18);
        // (log_cols, inv_rate, rows) covering single-threaded (<128, including across TILE_R=64)
        // and parallel rayon-tiled (>=128, exact W16R2 Block A and Block H row counts).
        let shapes: [(u32, usize, usize); 6] = [
            (12, 2, 1),
            (12, 4, 6),
            (14, 2, 38),
            (14, 4, 76),
            (14, 2, 2504),
            (14, 2, 2606),
        ];

        for (si, &(log_cols, ir, rows)) in shapes.iter().enumerate() {
            let p = params(log_cols, ir);
            let (n, nn) = (p.cols(), p.enc_cols());
            let data = rnd(31000 + si as u64, rows * n);
            let (mc, _) = hashline::gpu::metal_commit(&p, &data, &ntt).expect("metal_commit");

            let mut idx_280: Vec<usize> = vec![nn - 1, 0, 42 % nn, 42 % nn, nn / 2, 0, 42 % nn, nn - 1];
            let mut s = 0x1234_5678_9ABC_DEF0u64 ^ (si as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            while idx_280.len() < 280 {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                idx_280.push(((s >> 32) as usize) % nn);
            }

            for (qlabel, idx) in [("q280", idx_280.as_slice()), ("q256", &idx_280[..256])] {
                let b_dev = hashline::gpu::host_tiled_gather_calls_for_test();
                let cols_dev = mc.columns(idx).expect("device gather");
                assert_eq!(
                    hashline::gpu::host_tiled_gather_calls_for_test() - b_dev,
                    0,
                    "shape {si} {qlabel}: mc.columns unexpectedly invoked host tiled gather"
                );

                let b_tiled = hashline::gpu::host_tiled_gather_calls_for_test();
                let cols_tiled = mc.columns_host_tiled(idx).expect("host tiled gather");
                assert_eq!(
                    hashline::gpu::host_tiled_gather_calls_for_test() - b_tiled,
                    1,
                    "shape {si} {qlabel}: expected exact 1 host tiled gather call"
                );

                assert_eq!(
                    cols_tiled, cols_dev,
                    "shape {si} (rows={rows}, nn={nn}, {qlabel}): host tiled gather != device gather"
                );
                // Explicit duplicate-slot consistency checks.
                assert_eq!(cols_tiled[0], cols_tiled[7], "shape {si} {qlabel}: dup nn-1 mismatch");
                assert_eq!(cols_tiled[1], cols_tiled[5], "shape {si} {qlabel}: dup 0 mismatch");
                assert_eq!(cols_tiled[2], cols_tiled[3], "shape {si} {qlabel}: adjacent dup mismatch");
                assert_eq!(cols_tiled[2], cols_tiled[6], "shape {si} {qlabel}: triple dup mismatch");
            }

            assert!(
                mc.columns_host_tiled(&[nn]).is_err(),
                "shape {si}: out-of-range index must return Err"
            );
            assert!(
                mc.columns_host_tiled(&[]).expect("empty idx").is_empty(),
                "shape {si}: empty idx must return empty Vec"
            );
            drop(mc);
        }

        println!(
            "ZK60_METAL_SUMMARY {{\"case\":\"m1-host-tiled-gather\",\"shapes\":{}}}",
            shapes.len()
        );
    }

    /// Rich claim set covering multi-row eval, overlapping claims sharing a ZKey,
    /// single-row eval, narrow sub-row eval (`c0 > 0`), narrow sub-row sum,
    /// multi-row sum, and a zero-coefficient part. Reserves the last 6 rows as masks
    /// (5 group mask rows + 1 prox mask row); requires `rows >= 24` and `log_cols >= 3`.
    fn rich_claims(rows: usize, log_cols: u32, seed: u64) -> Vec<ZClaim> {
        let n = 1usize << log_cols;
        let e1 = Fp2::new(Fp::new(99991), Fp::new(7));
        let e2 = Fp2::new(Fp::new(4242), Fp::new(17));
        let e3 = Fp2::new(Fp::new(12345), Fp::new(89));

        let r_tail = rnd2(seed + 1, log_cols as usize);
        let mut pt_8rows = rnd2(seed + 2, 3);
        pt_8rows.extend_from_slice(&r_tail);
        let mut pt_4rows = rnd2(seed + 3, 2);
        pt_4rows.extend_from_slice(&r_tail);
        let r_single = rnd2(seed + 4, log_cols as usize);
        let r_narrow = rnd2(seed + 5, (log_cols - 2) as usize);
        let c0_eval = n / 4;
        let c0_sum = n / 2;

        vec![
            // Group 0, claim A: 8-row eval + single-row mask + zero-coef part
            ZClaim {
                parts: vec![
                    ZPart { slice: Slice { offset: 0, log_size: log_cols + 3 }, coef: e1, point: pt_8rows },
                    ZPart { slice: Slice { offset: (rows - 6) * n, log_size: log_cols }, coef: Fp2::ONE.sub(e1), point: r_tail.clone() },
                    ZPart { slice: Slice { offset: 8 * n, log_size: log_cols }, coef: Fp2::ZERO, point: r_tail.clone() },
                ],
                value: Fp2::ZERO,
            },
            // Group 0, claim B (same ZKey, overlapping rows 4..8 + same mask row)
            ZClaim {
                parts: vec![
                    ZPart { slice: Slice { offset: 4 * n, log_size: log_cols + 2 }, coef: e2, point: pt_4rows },
                    ZPart { slice: Slice { offset: (rows - 6) * n, log_size: log_cols }, coef: e3, point: r_tail },
                ],
                value: Fp2::ZERO,
            },
            // Group 1: single-row eval with distinct ZKey
            ZClaim {
                parts: vec![
                    ZPart { slice: Slice { offset: 9 * n, log_size: log_cols }, coef: e1, point: r_single.clone() },
                    ZPart { slice: Slice { offset: (rows - 5) * n, log_size: log_cols }, coef: e2, point: r_single },
                ],
                value: Fp2::ZERO,
            },
            // Group 2: narrow sub-row eval (ls < log_cols, c0 > 0)
            ZClaim {
                parts: vec![
                    ZPart { slice: Slice { offset: 10 * n + c0_eval, log_size: log_cols - 2 }, coef: e1, point: r_narrow.clone() },
                    ZPart { slice: Slice { offset: (rows - 4) * n + c0_eval, log_size: log_cols - 2 }, coef: e2, point: r_narrow },
                ],
                value: Fp2::ZERO,
            },
            // Group 3: narrow sub-row sum (ls < log_cols, point empty, c0 > 0)
            ZClaim {
                parts: vec![
                    ZPart { slice: Slice { offset: 11 * n + c0_sum, log_size: log_cols - 3 }, coef: e1, point: vec![] },
                    ZPart { slice: Slice { offset: (rows - 3) * n + c0_sum, log_size: log_cols - 3 }, coef: e2, point: vec![] },
                ],
                value: Fp2::ZERO,
            },
            // Group 4: multi-row sum (ls > log_cols, point empty) + single-row sum mask
            ZClaim {
                parts: vec![
                    ZPart { slice: Slice { offset: 12 * n, log_size: log_cols + 2 }, coef: e1, point: vec![] },
                    ZPart { slice: Slice { offset: (rows - 2) * n, log_size: log_cols }, coef: e2, point: vec![] },
                ],
                value: Fp2::ZERO,
            },
        ]
    }

    /// [OPT-NEXT-2b] `hashline::pcs::open_zk_fast` matches `zkp_core::pcs::open_zk`
    /// byte-for-byte on `OpeningZk` serialization AND leaves the exact same final
    /// `Transcript` state & counter across single-row, multi-row, narrow-slice,
    /// multi-ZKey-group, duplicate-column, and empty-claim openings for
    /// `log_cols in {8, 12, 14}` (both unkeyed and keyed, `frs0` and `frs1`, plus
    /// `fold_rows_with_pads == None` device-fold fallback and `Store::Host` fallback),
    /// with exact `OPEN_FAST_CALLS` and `HOST_TILED_GATHER_CALLS` counter deltas.
    #[test]
    fn m1_open_zk_fast_matches_core_open_zk_byte_for_byte() {
        let _lock = lock_device();
        require_device();
        let _of_guard = OpenFastGuard::new(Some(false), None, None);
        let _frs_guard = FusedRsGuard(hashline::gpu::set_fused_rs_for_test(Some(false)));

        assert!(!hashline::gpu::open_fast_for_test(), "of0 override did not disable open_fast");
        assert!(!hashline::gpu::open_skip_tables_for_test(), "of0 override did not disable skip_tables");
        assert!(!hashline::gpu::open_host_gather_for_test(), "of0 override did not disable host_gather");
        assert_eq!(hashline::gpu::set_open_fast_for_test(Some(true)), Some(false));
        assert!(hashline::gpu::open_fast_for_test(), "of1 override did not enable open_fast");
        assert!(hashline::gpu::open_skip_tables_for_test(), "of1 override did not enable skip_tables");
        assert!(hashline::gpu::open_host_gather_for_test(), "of1 override did not enable host_gather");
        assert_eq!(hashline::gpu::set_open_skip_tables_for_test(Some(false)), None);
        assert!(!hashline::gpu::open_skip_tables_for_test(), "st0 must override of1");
        assert!(hashline::gpu::open_host_gather_for_test(), "st0 must leave hg1 on");
        assert!(!hashline::gpu::open_fast_for_test(), "open_fast must be false when st0");
        assert_eq!(hashline::gpu::set_open_skip_tables_for_test(None), Some(false));
        assert_eq!(hashline::gpu::set_open_fast_for_test(Some(false)), Some(true));

        let ntt = NttTables::new(18);
        let backend = hashline::gpu::backend();
        let tag = HashTag::for_profile("hashline-zk-mr1/metal-open-fast-test/1");

        // (log_cols, inv_rate, num_col_checks, q_pad, rows, test_frs1)
        let shapes: [(u32, usize, usize, usize, usize, bool); 3] = [
            (8, 2, 96, 96, 32, false),
            (12, 4, 256, 256, 38, true),
            (14, 2, 280, 280, 38, true),
        ];

        let mut saw_duplicate_col = false;

        for (si, &(log_cols, inv_rate, num_col_checks, q_pad, rows, test_frs1)) in shapes.iter().enumerate() {
            let p = PcsParams { log_cols, inv_rate, num_col_checks };
            let zk = ZkOpts { q_pad, coset: Fp::new(7) };
            let data = rnd(41000 + si as u64, rows * p.cols());
            let frs_modes: &[bool] = if test_frs1 { &[false, true] } else { &[false] };
            let mask_rows = vec![rows - 6, rows - 5, rows - 4, rows - 3, rows - 2];

            for use_tag in [false, true] {
                let maybe_tag = if use_tag { Some(&tag) } else { None };
                let seed = 43000 + si as u64 * 10 + u64::from(use_tag);
                let mut r_cpu = ZkRng::new(seed, b"metal-open-fast");
                let mut cpu = match maybe_tag {
                    None => pcs::commit_zk_owned_with(&Cpu, &p, data.clone(), &ntt, &zk, &mut r_cpu),
                    Some(t) => pcs::commit_zk_owned_with_tag(&Cpu, &p, data.clone(), &ntt, &zk, &mut r_cpu, t),
                };
                cpu.mask_rows = mask_rows.clone();
                cpu.prox_mask_row = Some(rows - 1);

                let cl = rich_claims(rows, log_cols, seed + 100);

                let mut tc = Transcript::new(b"open-zk-fast-parity");
                let oc = pcs::open_zk(&cpu, &cl, &mut tc);
                let mut bc = Vec::new();
                oc.write_bytes(&mut bc);
                let tc_next = Transcript::clone_state(&tc).challenge_fp2();

                let mut tc_empty = Transcript::new(b"open-zk-fast-empty");
                let oc_empty = pcs::open_zk(&cpu, &[], &mut tc_empty);
                let mut bc_empty = Vec::new();
                oc_empty.write_bytes(&mut bc_empty);
                let tc_empty_next = Transcript::clone_state(&tc_empty).challenge_fp2();

                for &frs in frs_modes {
                    hashline::gpu::set_fused_rs_for_test(Some(frs));
                    let mut r_dev = ZkRng::new(seed, b"metal-open-fast");
                    let mut dev = match maybe_tag {
                        None => pcs::commit_zk_owned_with(&backend, &p, data.clone(), &ntt, &zk, &mut r_dev),
                        Some(t) => pcs::commit_zk_owned_with_tag(&backend, &p, data.clone(), &ntt, &zk, &mut r_dev, t),
                    };
                    assert!(matches!(dev.cm.store, Store::Device(_)), "shape {si}: Metal backend declined");
                    assert_eq!(dev.commitment().root, cpu.commitment().root, "shape {si}: salted root mismatch");
                    dev.mask_rows = mask_rows.clone();
                    dev.prox_mask_row = Some(rows - 1);

                    // 1. Default OFF (of0): delegates to zkp_core::pcs::open_zk with zero counter deltas.
                    hashline::gpu::set_open_fast_for_test(Some(false));
                    let of_b0 = hashline::gpu::open_fast_calls_for_test();
                    let hg_b0 = hashline::gpu::host_tiled_gather_calls_for_test();
                    let mut t0 = Transcript::new(b"open-zk-fast-parity");
                    let o0 = hashline::pcs::open_zk_fast(&dev, &cl, &mut t0);
                    assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_b0, 0, "shape {si}: of0 ran open_fast");
                    assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_b0, 0, "shape {si}: of0 ran host tiled gather");
                    let mut b0 = Vec::new();
                    o0.write_bytes(&mut b0);
                    assert_eq!(b0, bc, "shape {si} (tag={use_tag}, frs={frs}): of0 OpeningZk bytes != CPU");
                    assert_eq!(t0.state(), tc.state(), "shape {si}: of0 transcript state != CPU");
                    assert_eq!(t0.counter(), tc.counter(), "shape {si}: of0 transcript counter != CPU");

                    // 1b. Split half 1 (st1+hg0): unread-table skip ONLY, device column gather.
                    hashline::gpu::set_open_skip_tables_for_test(Some(true));
                    hashline::gpu::set_open_host_gather_for_test(Some(false));
                    let of_bs = hashline::gpu::open_fast_calls_for_test();
                    let hg_bs = hashline::gpu::host_tiled_gather_calls_for_test();
                    let mut ts = Transcript::new(b"open-zk-fast-parity");
                    let os = hashline::pcs::open_zk_fast(&dev, &cl, &mut ts);
                    assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_bs, 1, "shape {si}: st1+hg0 expected 1 open_fast call");
                    assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_bs, 0, "shape {si}: st1+hg0 must keep device gather");
                    let mut bs = Vec::new();
                    os.write_bytes(&mut bs);
                    assert_eq!(bs, bc, "shape {si} (tag={use_tag}, frs={frs}): st1+hg0 OpeningZk bytes != CPU");
                    assert_eq!(ts.state(), tc.state(), "shape {si}: st1+hg0 transcript state != CPU");
                    assert_eq!(ts.counter(), tc.counter(), "shape {si}: st1+hg0 transcript counter != CPU");

                    // 1c. Split half 2 (st0+hg1): core table path + host tiled gather ONLY.
                    hashline::gpu::set_open_skip_tables_for_test(Some(false));
                    hashline::gpu::set_open_host_gather_for_test(Some(true));
                    let of_bg = hashline::gpu::open_fast_calls_for_test();
                    let hg_bg = hashline::gpu::host_tiled_gather_calls_for_test();
                    let mut tg = Transcript::new(b"open-zk-fast-parity");
                    let og = hashline::pcs::open_zk_fast(&dev, &cl, &mut tg);
                    assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_bg, 0, "shape {si}: st0+hg1 must skip open_fast");
                    assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_bg, 1, "shape {si}: st0+hg1 expected 1 host tiled gather call");
                    let mut bg = Vec::new();
                    og.write_bytes(&mut bg);
                    assert_eq!(bg, bc, "shape {si} (tag={use_tag}, frs={frs}): st0+hg1 OpeningZk bytes != CPU");
                    assert_eq!(tg.state(), tc.state(), "shape {si}: st0+hg1 transcript state != CPU");
                    assert_eq!(tg.counter(), tc.counter(), "shape {si}: st0+hg1 transcript counter != CPU");
                    hashline::gpu::set_open_skip_tables_for_test(None);
                    hashline::gpu::set_open_host_gather_for_test(None);

                    // 2. Fast ON (of1): executes open_zk_fast + host tiled gather with exact deltas == 1.
                    hashline::gpu::set_open_fast_for_test(Some(true));
                    let of_b1 = hashline::gpu::open_fast_calls_for_test();
                    let hg_b1 = hashline::gpu::host_tiled_gather_calls_for_test();
                    let mut t1 = Transcript::new(b"open-zk-fast-parity");
                    let o1 = hashline::pcs::open_zk_fast(&dev, &cl, &mut t1);
                    assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_b1, 1, "shape {si}: of1 expected 1 open_fast call");
                    assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_b1, 1, "shape {si}: of1 expected 1 host tiled gather call");
                    let mut b1 = Vec::new();
                    o1.write_bytes(&mut b1);
                    assert_eq!(b1, bc, "shape {si} (log_n={log_cols}, tag={use_tag}, frs={frs}): of1 OpeningZk bytes != CPU");
                    assert_eq!(t1.state(), tc.state(), "shape {si}: of1 transcript state != CPU");
                    assert_eq!(t1.counter(), tc.counter(), "shape {si}: of1 transcript counter != CPU");
                    assert_eq!(Transcript::clone_state(&t1).challenge_fp2(), tc_next, "shape {si}: of1 post-open challenge != CPU");

                    let mut seen = std::collections::HashSet::with_capacity(o1.columns.len());
                    if o1.columns.iter().any(|(j, _, _, _)| !seen.insert(*j)) {
                        saw_duplicate_col = true;
                    }

                    // 3. Empty claims edge case under of1.
                    let of_be = hashline::gpu::open_fast_calls_for_test();
                    let hg_be = hashline::gpu::host_tiled_gather_calls_for_test();
                    let mut t1e = Transcript::new(b"open-zk-fast-empty");
                    let o1e = hashline::pcs::open_zk_fast(&dev, &[], &mut t1e);
                    assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_be, 1, "shape {si}: empty of1 expected 1 open_fast call");
                    assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_be, 1, "shape {si}: empty of1 expected 1 host tiled gather call");
                    let mut b1e = Vec::new();
                    o1e.write_bytes(&mut b1e);
                    assert_eq!(b1e, bc_empty, "shape {si}: empty of1 OpeningZk bytes != CPU");
                    assert_eq!(t1e.state(), tc_empty.state(), "shape {si}: empty of1 transcript state != CPU");
                    assert_eq!(t1e.counter(), tc_empty.counter(), "shape {si}: empty of1 transcript counter != CPU");
                    assert_eq!(Transcript::clone_state(&t1e).challenge_fp2(), tc_empty_next, "shape {si}: empty of1 challenge != CPU");

                    // 4. Exercise `fold_rows_with_pads -> None` fallback (via HL_METAL_DEVICE_FOLD=1).
                    if si == 0 && !use_tag && !frs {
                        let _df_env = EnvVarGuard::new("HL_METAL_DEVICE_FOLD");
                        std::env::set_var("HL_METAL_DEVICE_FOLD", "1");
                        let of_df = hashline::gpu::open_fast_calls_for_test();
                        let hg_df = hashline::gpu::host_tiled_gather_calls_for_test();
                        let mut t_df = Transcript::new(b"open-zk-fast-parity");
                        let o_df = hashline::pcs::open_zk_fast(&dev, &cl, &mut t_df);
                        assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_df, 1);
                        assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_df, 1);
                        let mut b_df = Vec::new();
                        o_df.write_bytes(&mut b_df);
                        assert_eq!(b_df, bc, "shape {si}: device-fold fallback OpeningZk bytes != CPU");
                        assert_eq!(t_df.state(), tc.state(), "shape {si}: device-fold fallback transcript state != CPU");
                        assert_eq!(t_df.counter(), tc.counter(), "shape {si}: device-fold fallback transcript counter != CPU");
                    }

                    // 4b. Compose `sf1 + of1` (sparse GPU opening fold + open_zk_fast + host tiled gather).
                    if log_cols == 14 && use_tag && frs {
                        struct Reg8Guard(Option<bool>);
                        impl Drop for Reg8Guard {
                            fn drop(&mut self) { hashline::gpu::metal_set_sparse_fold_reg8_for_test(self.0); }
                        }
                        let _sf_guard = SparseFoldGuard(hashline::gpu::metal_set_sparse_fold_for_test(Some(true)));
                        let _r8_off = Reg8Guard(hashline::gpu::metal_set_sparse_fold_reg8_for_test(Some(false)));
                        let of_sf = hashline::gpu::open_fast_calls_for_test();
                        let hg_sf = hashline::gpu::host_tiled_gather_calls_for_test();
                        let sf_b = hashline::gpu::metal_sparse_fold_calls_for_test();
                        let r8_b0 = hashline::gpu::metal_sparse_fold_reg8_calls_for_test();
                        let mut t_sf = Transcript::new(b"open-zk-fast-parity");
                        let o_sf = hashline::pcs::open_zk_fast(&dev, &cl, &mut t_sf);
                        assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_sf, 1, "shape {si}: sf1+of1 expected 1 open_fast call");
                        assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_sf, 1, "shape {si}: sf1+of1 expected 1 host tiled gather call");
                        assert_eq!(hashline::gpu::metal_sparse_fold_calls_for_test() - sf_b, 1, "shape {si}: sf1+of1 expected 1 sparse GPU fold call");
                        assert_eq!(hashline::gpu::metal_sparse_fold_reg8_calls_for_test() - r8_b0, 0, "shape {si}: sf1+of1 (r80) must not run reg8");
                        let mut b_sf = Vec::new();
                        o_sf.write_bytes(&mut b_sf);
                        assert_eq!(b_sf, bc, "shape {si}: sf1+of1 OpeningZk bytes != CPU");
                        assert_eq!(t_sf.state(), tc.state(), "shape {si}: sf1+of1 transcript state != CPU");
                        assert_eq!(t_sf.counter(), tc.counter(), "shape {si}: sf1+of1 transcript counter != CPU");
                        assert_eq!(Transcript::clone_state(&t_sf).challenge_fp2(), tc_next, "shape {si}: sf1+of1 post-open challenge != CPU");

                        // 4c. Compose `frs1 + sf1 + r81 + of1` (full bundle: reg8 sparse fold + open_zk_fast + host tiled gather).
                        let _r8_guard = Reg8Guard(hashline::gpu::metal_set_sparse_fold_reg8_for_test(Some(true)));
                        assert!(hashline::gpu::metal_sparse_fold_reg8_for_test(), "shape {si}: r81 must be active");
                        let of_r8 = hashline::gpu::open_fast_calls_for_test();
                        let hg_r8 = hashline::gpu::host_tiled_gather_calls_for_test();
                        let sf_r8 = hashline::gpu::metal_sparse_fold_calls_for_test();
                        let r8_b1 = hashline::gpu::metal_sparse_fold_reg8_calls_for_test();
                        let mut t_r8 = Transcript::new(b"open-zk-fast-parity");
                        let o_r8 = hashline::pcs::open_zk_fast(&dev, &cl, &mut t_r8);
                        assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_r8, 1, "shape {si}: frs1+sf1+r81+of1 expected 1 open_fast call");
                        assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_r8, 1, "shape {si}: frs1+sf1+r81+of1 expected 1 host tiled gather call");
                        assert_eq!(hashline::gpu::metal_sparse_fold_calls_for_test() - sf_r8, 1, "shape {si}: frs1+sf1+r81+of1 expected 1 sparse GPU fold call");
                        assert_eq!(hashline::gpu::metal_sparse_fold_reg8_calls_for_test() - r8_b1, 1, "shape {si}: frs1+sf1+r81+of1 expected 1 reg8 fold call");
                        let mut b_r8 = Vec::new();
                        o_r8.write_bytes(&mut b_r8);
                        assert_eq!(b_r8, bc, "shape {si}: frs1+sf1+r81+of1 OpeningZk bytes != CPU");
                        assert_eq!(t_r8.state(), tc.state(), "shape {si}: frs1+sf1+r81+of1 transcript state != CPU");
                        assert_eq!(t_r8.counter(), tc.counter(), "shape {si}: frs1+sf1+r81+of1 transcript counter != CPU");
                        assert_eq!(Transcript::clone_state(&t_r8).challenge_fp2(), tc_next, "shape {si}: frs1+sf1+r81+of1 post-open challenge != CPU");
                    }
                }

                // 5. Store::Host fallback with of1 enabled: must delegate cleanly with zero fast counters.
                let host_encoded = match cpu.cm.store {
                    Store::Host { encoded } => encoded,
                    Store::Device(never) => match never {},
                };
                let host_cmz: hashline::pcs::CommittedZk = zkp_core::pcs::CommittedZk {
                    cm: zkp_core::pcs::Committed {
                        params: cpu.cm.params,
                        rows: cpu.cm.rows,
                        store: Store::Host { encoded: host_encoded },
                        tree: cpu.cm.tree,
                    },
                    zk: cpu.zk,
                    data: cpu.data,
                    pads: cpu.pads,
                    salts: cpu.salts,
                    mask_rows: cpu.mask_rows,
                    prox_mask_row: cpu.prox_mask_row,
                };
                hashline::gpu::set_open_fast_for_test(Some(true));
                let of_bh = hashline::gpu::open_fast_calls_for_test();
                let hg_bh = hashline::gpu::host_tiled_gather_calls_for_test();
                let mut t_host = Transcript::new(b"open-zk-fast-parity");
                let o_host = hashline::pcs::open_zk_fast(&host_cmz, &cl, &mut t_host);
                assert_eq!(hashline::gpu::open_fast_calls_for_test() - of_bh, 0, "shape {si}: Store::Host should not increment OPEN_FAST_CALLS");
                assert_eq!(hashline::gpu::host_tiled_gather_calls_for_test() - hg_bh, 0, "shape {si}: Store::Host should not increment HOST_TILED_GATHER_CALLS");
                let mut b_host = Vec::new();
                o_host.write_bytes(&mut b_host);
                assert_eq!(b_host, bc, "shape {si}: Store::Host fallback OpeningZk bytes != CPU");
                assert_eq!(t_host.state(), tc.state(), "shape {si}: Store::Host fallback transcript state != CPU");
                assert_eq!(t_host.counter(), tc.counter(), "shape {si}: Store::Host fallback transcript counter != CPU");
            }
        }

        assert!(
            saw_duplicate_col,
            "open_zk_fast parity test must exercise at least one duplicate sampled column index"
        );
        println!(
            "ZK60_METAL_SUMMARY {{\"case\":\"m1-open-zk-fast\",\"shapes\":{}}}",
            shapes.len()
        );
    }

    /// [ZK60-METAL M2] The keyed hiding commitment at model-block sizes, CPU
    /// against Metal, roots compared, wall clocks printed. A diagnostic, not a
    /// receipt: one run each on a shared box. Shapes: Shieldstral-3B T128's A
    /// commitment (~0.6 GB of planes = 4,608 rows at n = 2^14), and an 8B T512
    /// sized one (rows x 2^15).
    #[test]
    #[ignore = "heavy: multi-GB commitments; run through the resource guard"]
    fn m2_keyed_commit_timing_at_block_sizes() {
        let _lock = lock_device();
        require_device();
        let ntt = NttTables::new(18);
        let tag = HashTag::for_profile("hashline-zk-mr1/metal-bench/1");
        let backend = hashline::gpu::backend();
        for &(log_cols, rows) in &[(14u32, 4608usize), (15, 4608), (15, 9216)] {
            let p = PcsParams { log_cols, inv_rate: 4, num_col_checks: 256 };
            let zk = ZkOpts { q_pad: 256, coset: Fp::new(7) };
            let data = rnd(7 + log_cols as u64, rows * p.cols());
            let t = std::time::Instant::now();
            let mut r1 = ZkRng::new(1, b"bench");
            let cpu = pcs::commit_zk_owned_with_tag(&Cpu, &p, data.clone(), &ntt, &zk, &mut r1, &tag);
            let cpu_s = t.elapsed().as_secs_f64();
            // warm the device path once (pipeline + twiddle upload), then time it
            let _ = hashline::gpu::metal_commit_zk(&p, &data[..p.cols()], &vec![Fp::ZERO; 256], &pcs::coset_powers(Fp::new(7), p.enc_cols()), &ntt, None);
            let t = std::time::Instant::now();
            let mut r2 = ZkRng::new(1, b"bench");
            let dev = pcs::commit_zk_owned_with_tag(&backend, &p, data.clone(), &ntt, &zk, &mut r2, &tag);
            let dev_s = t.elapsed().as_secs_f64();
            assert!(matches!(dev.cm.store, Store::Device(_)));
            assert_eq!(dev.commitment().root, cpu.commitment().root, "root at 2^{log_cols} x {rows}");
            let gb = (rows * p.enc_cols() * 8) as f64 / 1e9;
            println!(
                "ZK60_METAL_BENCH {{\"log_cols\":{log_cols},\"rows\":{rows},\"encoded_gb\":{gb:.2},\"cpu_s\":{cpu_s:.3},\"metal_s\":{dev_s:.3},\"speedup\":{:.2},\"threads\":{}}}",
                cpu_s / dev_s,
                rayon::current_num_threads()
            );
        }
    }

    /// [ZK60-METAL M21] Rate 1/2 against rate 1/4 at the W16 8B block's A
    /// shape (2^14 columns x 2,504 rows). This is the falsification test of the
    /// research handoff `research/zkp-efficiency/handoffs/20261101-gpu-work-per-block.md`:
    /// predicted device total 27 -> 16.7 ms, kill above 19 ms. Roots are checked
    /// CPU = Metal once per rate, then `HL_M21_REPS` warm device commits are
    /// timed. A diagnostic, not a receipt; no proof format changes.
    #[test]
    #[ignore = "heavy: run through the resource guard"]
    fn m21_commit_rate_half_against_quarter_at_the_w16_8b_a_shape() {
        require_device();
        let ntt = NttTables::new(18);
        let tag = HashTag::for_profile("hashline-zk-mr1/metal-bench/1");
        let backend = hashline::gpu::backend();
        let reps: usize = std::env::var("HL_M21_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(5);
        let rows = 2504usize;
        for &inv_rate in &[4usize, 2, 4, 2] {
            let p = PcsParams { log_cols: 14, inv_rate, num_col_checks: 256 };
            let zk = ZkOpts { q_pad: 256, coset: Fp::new(7) };
            let data = rnd(21 + inv_rate as u64, rows * p.cols());
            let mut r1 = ZkRng::new(1, b"bench");
            let cpu = pcs::commit_zk_owned_with_tag(&Cpu, &p, data.clone(), &ntt, &zk, &mut r1, &tag);
            let _ = hashline::gpu::metal_commit_zk(&p, &data[..p.cols()], &vec![Fp::ZERO; 256], &pcs::coset_powers(Fp::new(7), p.enc_cols()), &ntt, None);
            let mut times = Vec::with_capacity(reps);
            for _ in 0..reps {
                let d = data.clone();
                let mut r2 = ZkRng::new(1, b"bench");
                let t = std::time::Instant::now();
                let dev = pcs::commit_zk_owned_with_tag(&backend, &p, d, &ntt, &zk, &mut r2, &tag);
                times.push(t.elapsed().as_secs_f64() * 1e3);
                assert!(matches!(dev.cm.store, Store::Device(_)));
                assert_eq!(dev.commitment().root, cpu.commitment().root, "root at rate 1/{inv_rate}");
            }
            times.sort_by(|a, b| a.partial_cmp(b).unwrap());
            println!(
                "ZK60_METAL_M21 {{\"inv_rate\":{inv_rate},\"rows\":{rows},\"log_cols\":14,\"enc_cols\":{},\"reps\":{reps},\"min_ms\":{:.2},\"median_ms\":{:.2},\"max_ms\":{:.2}}}",
                p.enc_cols(),
                times[0],
                times[reps / 2],
                times[reps - 1]
            );
        }
    }

    /// [D109] CPU vs Metal byte-identical parity for single-query salted column leaves
    /// (`LeafRule::SaltedColumn`, `k_hash_cols_salted` and A28 two-pass `k_hash_chunk_salted` +
    /// `k_hash_merge_salted`) across every BLAKE3 chunk/block boundary including 124 (1024 B = 1 chunk)
    /// and 125 (1032 B = 2 chunks), plus full `commit_zk_owned_with_tag` / `open_zk` / `verify_zk_tagged`
    /// parity at identical RNG seeds.
    #[test]
    fn d109_metal_salted_column_commit_parity_across_chunk_boundaries() {
        let _lock = lock_device();
        require_device();
        let backend = hashline::gpu::backend();
        let ntt = NttTables::new(14);
        let tag_v2 = HashTag::for_profile("hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/3");
        assert_eq!(tag_v2.leaf_rule(), zkp_core::hashtag::LeafRule::SaltedColumn);
        let tag_v1 = HashTag::for_profile("hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/2");
        assert_eq!(tag_v1.leaf_rule(), zkp_core::hashtag::LeafRule::TwoStep);
        let leaf_key = tag_v2.leaf_key().expect("keyed");

        // Exercise 1-chunk, exact 1024 B (124 rows), 2-chunk crossing (125 rows), 128/129, and multi-chunk (257 rows).
        for &(log_cols, inv_rate, rows, q_pad) in &[
            (6u32, 4usize, 1usize, 8usize),
            (6, 4, 4, 8),
            (7, 4, 37, 16),
            (7, 4, 124, 16),
            (7, 4, 125, 16),
            (7, 2, 128, 16),
            (7, 4, 129, 25),
            (7, 4, 257, 16),
            (8, 2, 133, 32), // Shieldstral W16B1 endpoint rows = 133 (1096 B = 2 chunks)
        ] {
            let p = PcsParams { log_cols, inv_rate, num_col_checks: q_pad.min(16) };
            let n = p.cols();
            let nn = p.enc_cols();
            let zk = ZkOpts { q_pad, coset: Fp::new(7) };
            let data = rnd(0xD109 + rows as u64 * 17 + log_cols as u64, rows * n);

            // 1. Direct leaf-by-leaf comparison: `metal_commit_zk_salted` vs CPU `hash_columns_salted_keyed`
            let mut rng_dir = ZkRng::new(0xD109_0001 + rows as u64, b"d109-direct");
            let pads: Vec<Fp> = (0..rows * q_pad).map(|_| rng_dir.fp()).collect();
            let salts: Vec<[u8; 32]> = (0..nn).map(|_| rng_dir.bytes32()).collect();
            let pows = pcs::coset_powers(zk.coset, nn);
            let mut enc = vec![Fp::ZERO; rows * nn];
            for r in 0..rows {
                pcs::encode_row_zk(&ntt, &data[r * n..(r + 1) * n], &pads[r * q_pad..(r + 1) * q_pad], &pows, &mut enc[r * nn..(r + 1) * nn]);
            }
            let cpu_leaves = pcs::hash_columns_salted_keyed(&enc, rows, nn, &salts, Some(leaf_key));
            let (store, gpu_leaves) = hashline::gpu::metal_commit_zk_salted(&p, &data, &pads, &pows, &ntt, &salts, leaf_key)
                .expect("metal_commit_zk_salted");
            assert_eq!(gpu_leaves, cpu_leaves, "salted leaves mismatch rows={rows} log_cols={log_cols} ir={inv_rate}");
            let indices = [0usize, 1, nn / 2, nn - 1];
            let got_cols = zkp_core::pcs::EncodedStore::columns(&store, &indices).expect("columns");
            for (k, &col) in indices.iter().enumerate() {
                let want: Vec<Fp> = (0..rows).map(|r| enc[r * nn + col]).collect();
                assert_eq!(got_cols[k], want, "opened column {col} mismatch rows={rows}");
            }

            // 2. Full `commit_zk_owned_with_tag` CPU vs Metal at identical seed: identical root,
            //    Merkle tree, pads, salts, RNG continuation, and open/verify bytes.
            let mut r_cpu = ZkRng::new(0xD109_0002 + rows as u64, b"d109-full");
            let mut r_gpu = ZkRng::new(0xD109_0002 + rows as u64, b"d109-full");
            let mut cm_cpu = pcs::commit_zk_owned_with_tag(&Cpu, &p, data.clone(), &ntt, &zk, &mut r_cpu, &tag_v2);
            let mut cm_gpu = pcs::commit_zk_owned_with_tag(&backend, &p, data.clone(), &ntt, &zk, &mut r_gpu, &tag_v2);
            assert!(matches!(cm_gpu.cm.store, Store::Device(_)), "expected Metal device store at rows={rows}");
            assert_eq!(cm_gpu.commitment().root, cm_cpu.commitment().root, "root mismatch at rows={rows}");
            assert_eq!(cm_gpu.cm.tree.levels, cm_cpu.cm.tree.levels, "tree levels mismatch at rows={rows}");
            assert_eq!(cm_gpu.pads, cm_cpu.pads);
            assert_eq!(cm_gpu.salts, cm_cpu.salts);
            assert_eq!(r_gpu.fp(), r_cpu.fp(), "RNG continuation moved at rows={rows}");

            if rows >= 3 {
                cm_cpu.mask_rows = vec![1];
                cm_cpu.prox_mask_row = Some(2);
                cm_gpu.mask_rows = vec![1];
                cm_gpu.prox_mask_row = Some(2);
                let pt: Vec<Fp2> = (0..log_cols as u64).map(|i| Fp2::new(Fp::new(700 + i * 13), Fp::new(9 + i * 5))).collect();
                let e = Fp2::new(Fp::new(42421), Fp::new(19));
                let v0 = zkp_core::mle::eval_mle_base(&data[0..n], &pt);
                let v1 = zkp_core::mle::eval_mle_base(&data[n..2 * n], &pt);
                let claims = vec![ZClaim {
                    parts: vec![
                        ZPart { slice: Slice { offset: 0, log_size: log_cols }, coef: Fp2::ONE.sub(e), point: pt.clone() },
                        ZPart { slice: Slice { offset: n, log_size: log_cols }, coef: e, point: pt.clone() },
                    ],
                    value: Fp2::ONE.sub(e).mul(v0).add(e.mul(v1)),
                }];
                let tk = *tag_v2.transcript_key().unwrap();
                let mut tp_cpu = Transcript::new_tagged(b"d109-metal-open", tk);
                tp_cpu.absorb(b"root", &cm_cpu.commitment().root);
                let op_cpu = pcs::open_zk(&cm_cpu, &claims, &mut tp_cpu);

                let mut tp_gpu = Transcript::new_tagged(b"d109-metal-open", tk);
                tp_gpu.absorb(b"root", &cm_gpu.commitment().root);
                let op_gpu = pcs::open_zk(&cm_gpu, &claims, &mut tp_gpu);

                assert_eq!(tp_gpu.state(), tp_cpu.state());
                assert_eq!(op_gpu.group_vecs, op_cpu.group_vecs);
                assert_eq!(op_gpu.prox_vec, op_cpu.prox_vec);
                assert_eq!(op_gpu.columns, op_cpu.columns);

                let mut tv = Transcript::new_tagged(b"d109-metal-open", tk);
                tv.absorb(b"root", &cm_gpu.commitment().root);
                pcs::verify_zk_tagged(&p, &zk, &cm_gpu.commitment(), &claims, &op_gpu, &ntt, &mut tv, &tag_v2)
                    .expect("Metal v2 opening must verify");
                assert_eq!(tv.state(), tp_gpu.state());

                // Cross-rule refusal on Metal v2 commitment under v1 tag
                let mut tx = Transcript::new_tagged(b"d109-metal-open", tk);
                tx.absorb(b"root", &cm_gpu.commitment().root);
                assert!(pcs::verify_zk_tagged(&p, &zk, &cm_gpu.commitment(), &claims, &op_gpu, &ntt, &mut tx, &tag_v1).is_err());
            }
        }
    }
}
