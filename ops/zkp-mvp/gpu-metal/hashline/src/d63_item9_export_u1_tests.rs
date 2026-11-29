//! **D63 Item (9c): Rust-vs-Lean `W16R2_SHIELD_T128_H24` layout count audit (closing
//! Claude's Item (6) finding (3)) and 26-layer `export_u1` integer forward/witness parity
//! reference dump.**
//!
//! TEST CODE ONLY: a child of the test-only `private_block/token_io/classify_w16r2_tests.rs`
//! (declared there by one `#[cfg(test)]` line; lives in `src/`, not `src/private_block/`, so
//! `s25_tests`' `TEST_ONLY_FILES` needs no entry). Zero prover or verifier source changes;
//! nothing here is reachable from a production build.
//!
//! D62 Hygiene: never prints raw weights, embeddings, or private activations; binary witness
//! boundary planes are written ONLY to an external scratch directory named by the caller's
//! `D63_ITEM9_DUMP_DIR` environment variable (outside the repository), and only SHA-256
//! digests, layout counts, and synthetic deterministic test token IDs are reported.

use crate::private_block::argument::{self, Cm, Ctx, Points, Tab};
use crate::private_block::boundary::BoundarySpec;
use crate::private_block::layout::{Dom, Ids, Layout, A_X, A_X2};
use crate::private_block::run::RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV;
use crate::private_block::shape::{NormCalibration, Shape, W16R2_SHIELD_T128_H24};
use crate::private_block::token_io::classify::{
    policy_shieldstral_moderate_sexual, policy_shieldstral_moderate_violence, ClassifierProfile,
};
use crate::private_block::token_io::classify_cli::load_classifier_tables;
use crate::private_block::token_io::{stage_in_c, stage_out_c, Tier};
use crate::private_block::{witness, ENDPOINT_SCALES};
use super::super::load_export_w16r2;
use crate::field::{Fp, Fp2};
use crate::transcript::Transcript;
use sha2::{Digest as _, Sha256};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Instant;

// ------------------------------------------------------------------ Lean constants

/// Exact 26-layer `shieldExportU1` calibrations from `formal/ZK60Formal/RunShapeShieldU1.lean:48-74`:
/// `(sh_ao, sh_s, sh_h, sh_z, gate_shift, cn_a, cn_m, nG)`.
const LEAN_SHIELD_EXPORT_U1: [(u32, u32, u32, u32, u32, i64, i64, usize); 26] = [
    (7, 7, 16, 8, 20, 848, 1716, 3),
    (7, 7, 15, 8, 20, 2600, 1471, 3),
    (7, 7, 16, 8, 20, 2727, 1196, 4),
    (7, 7, 15, 8, 20, 2899, 1448, 3),
    (7, 7, 15, 8, 20, 2304, 1289, 3),
    (7, 7, 15, 8, 20, 2277, 1539, 3),
    (7, 7, 15, 8, 20, 2190, 1370, 3),
    (7, 7, 15, 8, 20, 2212, 1424, 3),
    (7, 7, 15, 8, 20, 2248, 1479, 3),
    (7, 7, 14, 8, 20, 2267, 1302, 4),
    (7, 7, 16, 8, 20, 2218, 1539, 3),
    (7, 7, 15, 8, 20, 2233, 1533, 4),
    (7, 7, 14, 8, 20, 2208, 1246, 4),
    (7, 7, 13, 8, 20, 2185, 999, 4),
    (7, 7, 14, 8, 20, 2118, 1052, 3),
    (7, 7, 13, 8, 20, 2015, 1182, 4),
    (7, 7, 14, 8, 20, 2174, 1481, 4),
    (7, 7, 14, 8, 20, 2430, 1435, 4),
    (7, 7, 15, 8, 20, 2448, 1607, 4),
    (7, 7, 15, 8, 20, 2599, 1835, 4),
    (7, 7, 16, 8, 20, 2273, 1926, 4),
    (7, 7, 14, 8, 20, 2343, 2091, 3),
    (7, 7, 15, 8, 20, 2753, 2455, 3),
    (7, 7, 16, 8, 20, 3854, 2062, 4),
    (7, 7, 15, 8, 20, 4532, 2467, 4),
    (7, 7, 14, 8, 20, 3047, 3106, 4),
];

/// `ZK60.Exec.Block.W16R2.shieldSlots` (`ExecBlockR13.lean:390-393`, `BlockInstW16Shield.lean:33`).
const LEAN_SHIELD_SLOTS: [(usize, usize, usize); 23] = [
    (19, 1, 4), (19, 1, 4), (7, 1, 3), (14, 1, 4), (19, 1, 3),
    (12, 1, 2), (12, 1, 2), (12, 1, 2), (10, 2, 3), (10, 2, 3),
    (12, 1, 2), (12, 1, 2), (12, 1, 2), (14, 1, 2), (19, 1, 5),
    (19, 1, 4), (17, 1, 4), (19, 1, 4), (21, 1, 5), (14, 1, 3),
    (14, 1, 2), (19, 1, 2), (19, 1, 2),
];

/// `ZK60.Exec.Block.W16R2.shieldDrawList` (`BlockInstW16Shield.lean:41-42`, sum = 426).
const LEAN_SHIELD_DRAWS: [usize; 23] = [
    7, 7, 15, 16, 13, 19, 10, 10, 19, 19, 19, 21, 14, 19, 39, 25, 23, 30, 31, 32, 0, 19, 19,
];

/// `ZK60.Exec.Block.W16R2.shieldTerms` (`BlockInstW16Shield.lean:37-38`, sum = 157).
const LEAN_SHIELD_TERMS: [usize; 23] = [
    1, 1, 22, 3, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 31, 10, 10, 15, 14, 32, 1, 2, 2,
];

/// `ZK60.Exec.Link.aCntW16Shield` (`BlockInstW16Shield.lean:120-121`, sum = 111).
const LEAN_A_CNT: [usize; 23] = [
    1, 1, 22, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 21, 7, 7, 10, 9, 16, 0, 1, 1,
];

/// `ZK60.Exec.Link.hCntW16Shield` (`BlockInstW16Shield.lean:124-125`, sum = 44; +1 logupSum = 45).
const LEAN_H_CNT: [usize; 23] = [
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 3, 5, 5, 16, 1, 0, 0,
];

/// `ZK60.RunShape.ShieldU1.famsShieldW16U1` (`RunShapeShieldU1.lean:125-126`).
const LEAN_FAMS: [(u32, usize); 9] = [
    (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (12, 1), (13, 1), (15, 2), (16, 4),
];

const LEAN_HELPERS_6: [(Dom, usize); 6] = [
    (Dom::L, 1), (Dom::D, 10), (Dom::Q, 3), (Dom::Kv, 3), (Dom::S, 4), (Dom::F, 4),
];

fn assert_layout_matches_lean(layer_idx: usize, sh: &Shape, lay: &Layout, bnd: &BoundarySpec) {
    assert_eq!(sh.profile, W16R2_SHIELD_T128_H24, "L{layer_idx}: profile");
    assert_eq!(sh.log_cols, 14, "L{layer_idx}: log_cols");
    assert_eq!(sh.inv_rate, 2, "L{layer_idx}: inv_rate");
    assert_eq!(sh.opened_cols, 280, "L{layer_idx}: n_queries");
    assert_eq!(sh.n_slots(), 23, "L{layer_idx}: n_slots");

    // Row counts: A = 2280 + 222 + 2 = 2504; H = 2516 + 88 + 2 = 2606
    assert_eq!(lay.a_data_rows, 2280, "L{layer_idx}: a_data_rows");
    assert_eq!(lay.a_site_rows().len(), 222, "L{layer_idx}: a_site_rows");
    assert_eq!(lay.a_rows - lay.a_prox, 2, "L{layer_idx}: a_prox_rows");
    assert_eq!(lay.a_rows, 2504, "L{layer_idx}: a_rows");

    assert_eq!(lay.h_data_rows, 2516, "L{layer_idx}: h_data_rows");
    assert_eq!(lay.h_site_rows().len(), 88, "L{layer_idx}: h_site_rows");
    assert_eq!(lay.h_rows - lay.h_prox, 2, "L{layer_idx}: h_prox_rows");
    assert_eq!(lay.h_rows, 2606, "L{layer_idx}: h_rows");

    // Sites, groups, mask, functionals
    assert_eq!(lay.a_sites(), &LEAN_A_CNT, "L{layer_idx}: a_sites per slot");
    assert_eq!(lay.h_sites(), &LEAN_H_CNT, "L{layer_idx}: h_sites per slot");
    let a_sites_sum: usize = lay.a_sites().iter().sum();
    let h_sites_sum: usize = lay.h_sites().iter().sum();
    assert_eq!(a_sites_sum, 111, "L{layer_idx}: a_sites sum (nA)");
    assert_eq!(h_sites_sum, 44, "L{layer_idx}: h_sites sum");
    assert_eq!(h_sites_sum + 1, 45, "L{layer_idx}: nH (h_sites + logupSum)");

    assert_eq!(sh.a_groups(), 36, "L{layer_idx}: a_groups");
    assert_eq!(sh.h_groups(), 9, "L{layer_idx}: h_groups");
    assert_eq!(lay.m_rows(), 50, "L{layer_idx}: m_rows");
    assert_eq!(sh.n_functionals(), 34, "L{layer_idx}: n_functionals");

    // Terms and slot schedules
    let terms_lay: Vec<usize> = (0..23).map(|s| lay.slot_terms(s)).collect();
    assert_eq!(terms_lay, LEAN_SHIELD_TERMS, "L{layer_idx}: terms_per_slot (Layout)");
    assert_eq!(&sh.slot_terms()[..23], &LEAN_SHIELD_TERMS, "L{layer_idx}: terms_per_slot (Shape)");
    assert_eq!(terms_lay.iter().sum::<usize>(), 157, "L{layer_idx}: terms sum");

    assert_eq!(lay.slots(), &LEAN_SHIELD_SLOTS, "L{layer_idx}: slots (Layout)");
    assert_eq!(&sh.slots()[..23], &LEAN_SHIELD_SLOTS, "L{layer_idx}: slots (Shape)");
    let total_rounds: usize = lay.slots().iter().map(|&(m, e, _)| m + e).sum();
    let block_nd: usize = lay.slots().iter().map(|&(m, e, d)| (m + e) * d).sum();
    assert_eq!(total_rounds, 370, "L{layer_idx}: sumcheck rounds");
    assert_eq!(block_nd, 1159, "L{layer_idx}: blockND");

    // Planes, helpers, range families
    assert_eq!(lay.a_planes().len(), 72, "L{layer_idx}: A planes");
    assert_eq!(lay.h_planes().len(), 44, "L{layer_idx}: H planes");
    let fams: Vec<(u32, usize)> = sh.range_families().iter().map(|f| (f.width, f.sub)).collect();
    assert_eq!(fams, LEAN_FAMS, "L{layer_idx}: range_families");
    let n_range: usize = fams.iter().map(|&(_, s)| s).sum();
    assert_eq!(n_range, 13, "L{layer_idx}: nRange");
    for &(dom, want_h) in &LEAN_HELPERS_6 {
        assert_eq!(sh.helpers(dom), want_h, "L{layer_idx}: helper count {dom:?}");
    }

    // Internal boundary commitment rows: 32 data + 2*2 site + 2 prox = 38
    assert_eq!(bnd.commitment_rows(), 38, "L{layer_idx}: boundary b_rows");
    assert_eq!(bnd.log_n(), 14, "L{layer_idx}: boundary log_n");
}

/// Fast, self-contained unit test (no external weights required): checks all 26 `export_u1`
/// calibrations under `W16R2_SHIELD_T128_H24` against Lean's `BlockInstW16Shield.lean`,
/// `BlockDefineW16Shield.lean`, `RunShapeShieldU1.lean`, and `RunBlkU1Alive.lean`.
#[test]
fn d63_item9_w16r2_shield_u1_layout_counts_all_26_calibrations() {
    for (k, &(sh_ao, sh_s, sh_h, sh_z, gate_shift, cn_a, cn_m, _n_g)) in
        LEAN_SHIELD_EXPORT_U1.iter().enumerate()
    {
        let cal = NormCalibration {
            tn: 9,
            cn_a,
            cn_m,
            ceps: 2439,
            sh_ao,
            sh_qkv: 8,
            sh_s,
            sh_o: 9,
            sh_g: 8,
            sh_h,
            sh_z,
        };
        let sh = Shape::accuracy_trained(W16R2_SHIELD_T128_H24, &cal, 9, gate_shift)
            .unwrap_or_else(|e| panic!("L{k}: Shape::accuracy_trained failed: {e}"));
        sh.check_trained_class()
            .unwrap_or_else(|e| panic!("L{k}: check_trained_class failed: {e}"));
        let lay = Layout::for_shape(&sh)
            .unwrap_or_else(|e| panic!("L{k}: Layout::for_shape failed: {e}"));
        let bnd = BoundarySpec::new_with_tag(
            [1u8; 32],
            sh.t_pad,
            sh.d_pad,
            ENDPOINT_SCALES.0,
            (k + 1) as u64,
            2,
            sh.endpoint_log_n,
            sh.endpoint_inv_rate,
            sh.opened_cols,
            38,
            &sh.hash_tag(),
        )
        .unwrap_or_else(|e| panic!("L{k}: BoundarySpec(38) failed: {e}"));
        // Negative control on boundary rows: 37 must be refused by ruling M-1.
        assert!(
            BoundarySpec::new_with_tag(
                [1u8; 32],
                sh.t_pad,
                sh.d_pad,
                ENDPOINT_SCALES.0,
                (k + 1) as u64,
                2,
                sh.endpoint_log_n,
                sh.endpoint_inv_rate,
                sh.opened_cols,
                37,
                &sh.hash_tag(),
            )
            .is_err(),
            "L{k}: BoundarySpec(37) was not refused"
        );
        assert_layout_matches_lean(k, &sh, &lay, &bnd);
    }
    eprintln!(
        "D63-ITEM9 | layout counts (26 export_u1 calibrations, W16R2_SHIELD_T128_H24): \
         ALL 26 layers match Lean (a_rows=2504, h_rows=2606, a_sites=111, h_sites=44+1=45, \
         a_groups=36, h_groups=9, m_rows=50, n_functionals=34, n_slots=23, terms_sum=157, \
         b_rows=38, log_cols=14, inv_rate=2, opened_cols=280)"
    );
}

fn sha256_i16_le(words: &[i16]) -> String {
    let mut h = Sha256::new();
    let mut buf = Vec::with_capacity(words.len() * 2);
    for &w in words {
        buf.extend_from_slice(&w.to_le_bytes());
    }
    h.update(&buf);
    let out: [u8; 32] = h.finalize().into();
    let mut s = String::with_capacity(64);
    for b in out {
        write!(s, "{b:02x}").unwrap();
    }
    s
}

fn write_i16_le(path: &Path, words: &[i16]) {
    let mut buf = Vec::with_capacity(words.len() * 2);
    for &w in words {
        buf.extend_from_slice(&w.to_le_bytes());
    }
    std::fs::write(path, &buf).unwrap_or_else(|e| panic!("write {}: {e}", path.display()));
}

fn unpad_d(sh: &Shape, padded: &[i16]) -> Vec<i16> {
    assert_eq!(padded.len(), sh.t_pad * sh.d_pad);
    // Also verify padded columns [width..d_pad) and padded rows [tokens..t_pad) are strictly zero.
    for t in 0..sh.t_pad {
        for i in 0..sh.d_pad {
            if t >= sh.tokens || i >= sh.width {
                assert_eq!(
                    padded[t * sh.d_pad + i],
                    0,
                    "nonzero pad word at ({t}, {i})"
                );
            }
        }
    }
    let mut out = Vec::with_capacity(sh.tokens * sh.width);
    for t in 0..sh.tokens {
        out.extend_from_slice(&padded[t * sh.d_pad..t * sh.d_pad + sh.width]);
    }
    out
}

/// Full live audit on the installed A29 uniform calibration `export_u1` (`D63_ITEM9_EXPORT_U1_DIR` or `$HOME/zk60-artifacts/a29-uniform-calibration/export_u1`):
/// 1. Loads all 26 layers under `W16R2_SHIELD_T128_H24` via `load_export_w16r2` (verifying every SHA-256).
/// 2. Instantiates `Layout::for_shape`, `BoundarySpec`, AND runs live `argument::define` on all 23 slots
///    of all 26 layers, asserting exact equality with Lean's `draws_per_slot` (sum 426), `aCntW16Shield`
///    (sum 111), `hCntW16Shield` (sum 44, +1 = 45), `terms_per_slot` (sum 157), `shieldSlots`, and row counts.
/// 3. Runs Rust's full Stage IN-C -> 26-layer `witness::build_for_block` -> Stage OUT-C pipeline on 2
///    deterministic synthetic prompts (zero user/dataset text) and dumps per-layer int16 outputs & JSON
///    metadata to `D63_ITEM9_DUMP_DIR` (external scratch path) for value-for-value comparison against Python Lean mirror.
#[test]
#[ignore]
fn d63_item9_export_u1_live_layout_draws_and_26layer_witness_parity() {
    let t_start = Instant::now();
    let export_dir = std::env::var_os("D63_ITEM9_EXPORT_U1_DIR")
        .or_else(|| std::env::var_os("ZK60_EXPORT_U1"))
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            let home = std::env::var_os("HOME").expect("HOME or D63_ITEM9_EXPORT_U1_DIR must be set");
            PathBuf::from(home).join("zk60-artifacts/a29-uniform-calibration/export_u1")
        });
    let dump_dir = std::env::var_os("D63_ITEM9_DUMP_DIR").map(PathBuf::from);
    if let Some(ref d) = dump_dir {
        std::fs::create_dir_all(d).expect("create D63_ITEM9_DUMP_DIR");
    }

    // 1. Load export metadata & digests via production W16R2 loader (keep = false -> streaming reload).
    let t_load = Instant::now();
    let (ep, kept) = load_export_w16r2(&export_dir, false)
        .unwrap_or_else(|e| panic!("load_export_w16r2({}) failed: {e}", export_dir.display()));
    assert!(kept.is_empty());
    assert_eq!(ep.sh.profile, W16R2_SHIELD_T128_H24);
    assert_eq!(ep.profile, RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV);
    assert_eq!(ep.layers.len(), 26);
    let load_s = t_load.elapsed().as_secs_f64();
    eprintln!(
        "D63-ITEM9 | load_export_w16r2 OK: 26 layers, profile={}, run_profile={} in {load_s:.2}s",
        ep.sh.profile, ep.profile
    );

    // 2. Load classifier tables (embedding_int16.bin + margin_int16.bin + classifier.json + token_io.json).
    let (tables, bos, final_norm) = load_classifier_tables(&export_dir.join("token_io"), ep.sh.width)
        .expect("load_classifier_tables");
    assert_eq!(bos, 1);
    assert_eq!((final_norm.g0, final_norm.tn, final_norm.ceps, final_norm.cn), (127, 10, 2439, 1024));

    // 3. Build 2 deterministic synthetic prompts conforming to registered Shieldstral category policies.
    // Prompt 0: moderate-sexual, short content n=16 (padded to T=128, verdict_row = 72+16+1-1 = 88).
    // Prompt 1: moderate-violence, full content n=55 (no pad, verdict_row = 72+55+1-1 = 127).
    let pol0 = policy_shieldstral_moderate_sexual();
    let content0: Vec<u64> = vec![
        1001, 1042, 1100, 1200, 1300, 1400, 1500, 1600,
        1700, 1800, 1900, 2000, 2100, 2200, 2300, 2400,
    ];
    let cp0 = ClassifierProfile::new(&ep.sh, &tables, bos, final_norm, &pol0, content0.len(), Tier::R1_MVP)
        .expect("ClassifierProfile prompt 0");
    let tokens0 = cp0.tokens_of(&content0).expect("tokens_of prompt 0");

    let pol1 = policy_shieldstral_moderate_violence();
    let content1: Vec<u64> = (0..55u64).map(|i| 1500 + 37 * i).collect();
    let cp1 = ClassifierProfile::new(&ep.sh, &tables, bos, final_norm, &pol1, content1.len(), Tier::R1_MVP)
        .expect("ClassifierProfile prompt 1");
    let tokens1 = cp1.tokens_of(&content1).expect("tokens_of prompt 1");

    let cps = [&cp0, &cp1];
    let policies = [&pol0, &pol1];
    let contents = [&content0, &content1];
    let all_tokens = [&tokens0, &tokens1];

    // Check stage IN-C and stage OUT-C layout counts too (informational & sanity).
    let inc_lay = stage_in_c::layout(&ep.sh, &cp0);
    let outc_lay = stage_out_c::layout(&ep.sh, &cp0);
    eprintln!(
        "D63-ITEM9 | stage layouts: IN-C (a_rows={}, h_rows={}, slots={}), OUT-C (a_rows={}, h_rows={}, slots={})",
        inc_lay.a_rows, inc_lay.h_rows, inc_lay.sched.slots.len(),
        outc_lay.a_rows, outc_lay.h_rows, outc_lay.sched.slots.len()
    );

    // 4. Stage IN-C for both prompts.
    let mut cur_x: Vec<Vec<i16>> = Vec::with_capacity(2);
    let mut b_in_shas: Vec<String> = Vec::with_capacity(2);
    for p_idx in 0..2 {
        let (_in_wit, b_in_padded, _ep_words) =
            stage_in_c::honest_inputs(cps[p_idx], &tables, all_tokens[p_idx])
                .unwrap_or_else(|e| panic!("stage_in_c prompt {p_idx}: {e}"));
        let b_in = unpad_d(&ep.sh, &b_in_padded);
        let sha = sha256_i16_le(&b_in);
        if let Some(ref d) = dump_dir {
            write_i16_le(&d.join(format!("prompt_{p_idx}_b_in.i16")), &b_in);
        }
        b_in_shas.push(sha);
        cur_x.push(b_in);
    }

    // 5. Stream all 26 layers:
    //    (a) Verify live Layout + BoundarySpec + live argument::define draws & site counts on EVERY layer 0..25!
    //    (b) Run witness::build_for_block for BOTH prompts while layer k is resident!
    let mut layer_out_shas: [Vec<String>; 2] = [Vec::with_capacity(26), Vec::with_capacity(26)];
    let mut layer_layout_records: Vec<String> = Vec::with_capacity(26);
    let mut total_define_s = 0.0f64;
    let mut total_witness_s = 0.0f64;

    for k in 0..26usize {
        let layer_id = ep.layers[k];
        assert_eq!(layer_id as usize, k);
        let blk = ep
            .ex
            .reload_block(&ep.sh, &ep.c, layer_id, false)
            .unwrap_or_else(|e| panic!("reload_block L{k}: {e}"));
        assert_eq!(blk.digest(), ep.digests[k], "L{k}: CS-6 reload digest mismatch");

        let ssh = ep.model.layers[k]
            .shape_at(&ep.sh)
            .unwrap_or_else(|e| panic!("L{k}: shape_at failed: {e}"));
        let lay = Layout::for_shape(&ssh)
            .unwrap_or_else(|e| panic!("L{k}: Layout::for_shape failed: {e}"));
        let bnd = BoundarySpec::new_with_tag(
            [1u8; 32],
            ssh.t_pad,
            ssh.d_pad,
            ENDPOINT_SCALES.0,
            (k + 1) as u64,
            2,
            ssh.endpoint_log_n,
            ssh.endpoint_inv_rate,
            ssh.opened_cols,
            ssh.endpoint_rows + 1,
            &ssh.hash_tag(),
        )
        .unwrap_or_else(|e| panic!("L{k}: BoundarySpec failed: {e}"));

        // Verify all static Layout/Shape/BoundarySpec counts against Lean.
        assert_layout_matches_lean(k, &ssh, &lay, &bnd);

        // Run LIVE `argument::define` across all 23 slots to verify exact draws_per_slot & site counts.
        let t_def = Instant::now();
        let mut tr = Transcript::new(b"d63-item9-live-define-audit");
        let beta = tr.challenge_fp2();
        let gamma = tr.challenge_fp2();
        let alpha = tr.challenge_fp2();
        let ctx = Ctx {
            accuracy: blk.accuracy(),
            lay: &lay,
            public: blk.attention(),
            ff: blk.feed_forward(),
            alpha,
            beta,
            g_u8: gamma.mul_base(Fp::new(crate::tables_attn::TAG_U8)),
            g_exp: gamma.mul_base(Fp::new(crate::tables_attn::TAG_EXP)),
            g_act: gamma.mul_base(Fp::new(crate::tables_attn::TAG_ACT)),
            g_dd: Fp2::ZERO,
        };
        let mut pts = Points::default();
        let mut live_draws = Vec::with_capacity(23);
        let mut live_a_sites = Vec::with_capacity(23);
        let mut live_h_sites = Vec::with_capacity(23);
        let mut live_ep_sites = Vec::with_capacity(23);
        let mut live_terms = Vec::with_capacity(23);

        for s in 0..23usize {
            let before = tr.counter();
            let def = argument::define(s, &ctx, &mut pts, &mut tr)
                .unwrap_or_else(|e| panic!("L{k} slot {s}: argument::define failed: {e}"));
            let draws = (tr.counter() - before) as usize;
            let mut n_a = 0usize;
            let mut n_h = 0usize;
            let mut n_ep = 0usize;
            for tab in &def.tabs {
                if let Tab::Priv(p) = tab {
                    match p.cm {
                        Cm::A => n_a += 1,
                        Cm::H => n_h += 1,
                        Cm::In | Cm::Out => n_ep += 1,
                    }
                }
            }
            live_draws.push(draws);
            live_a_sites.push(n_a);
            live_h_sites.push(n_h);
            live_ep_sites.push(n_ep);
            live_terms.push(n_a + n_h + n_ep);
        }
        total_define_s += t_def.elapsed().as_secs_f64();

        assert_eq!(live_draws, LEAN_SHIELD_DRAWS, "L{k}: live draws_per_slot mismatch");
        assert_eq!(live_draws.iter().sum::<usize>(), 426, "L{k}: live draws sum");
        assert_eq!(live_a_sites, LEAN_A_CNT, "L{k}: live A sites per slot mismatch");
        assert_eq!(live_h_sites, LEAN_H_CNT, "L{k}: live H sites per slot mismatch");
        assert_eq!(live_terms, LEAN_SHIELD_TERMS, "L{k}: live terms_per_slot mismatch");
        assert_eq!(live_terms.iter().sum::<usize>(), 157, "L{k}: live terms sum");

        let cal = ssh.norm_calibration();
        layer_layout_records.push(format!(
            "{{\"layer\":{k},\"cn_a\":{},\"cn_m\":{},\"sh_ao\":{},\"sh_s\":{},\"sh_h\":{},\"sh_z\":{},\"gate_shift\":{},\"a_rows\":{},\"a_data_rows\":{},\"h_rows\":{},\"h_data_rows\":{},\"a_sites\":{},\"h_sites\":{},\"nH\":{},\"a_groups\":{},\"h_groups\":{},\"m_rows\":{},\"n_functionals\":{},\"n_slots\":{},\"draws_sum\":{},\"terms_sum\":{},\"b_rows\":{},\"log_cols\":{},\"inv_rate\":{},\"n_queries\":{}}}",
            cal.cn_a, cal.cn_m, cal.sh_ao, cal.sh_s, cal.sh_h, cal.sh_z, ssh.accuracy_gate_shift,
            lay.a_rows, lay.a_data_rows, lay.h_rows, lay.h_data_rows,
            live_a_sites.iter().sum::<usize>(), live_h_sites.iter().sum::<usize>(), live_h_sites.iter().sum::<usize>() + 1,
            ssh.a_groups(), ssh.h_groups(), lay.m_rows(), ssh.n_functionals(), ssh.n_slots(),
            live_draws.iter().sum::<usize>(), live_terms.iter().sum::<usize>(),
            bnd.commitment_rows(), ssh.log_cols, ssh.inv_rate, ssh.opened_cols
        ));

        // Run witness::build_for_block for BOTH synthetic prompts on layer k.
        let t_wit = Instant::now();
        let ids = Ids::new(&ssh).expect("Ids::new");
        for p_idx in 0..2 {
            let wit = witness::build_for_block(&ssh, &blk, &cur_x[p_idx])
                .unwrap_or_else(|e| panic!("L{k} prompt {p_idx}: build_for_block failed: {e}"));
            // Verify A_X plane equals unpadded input on live coords and 0 on pad coords.
            let x_plane = &wit.planes[ids.at(A_X)];
            for t in 0..ssh.tokens {
                for i in 0..ssh.width {
                    assert_eq!(x_plane[t * ssh.d_pad + i], i64::from(cur_x[p_idx][t * ssh.width + i]));
                }
            }
            let x2_padded: Vec<i16> = wit.planes[ids.at(A_X2)]
                .iter()
                .map(|v| i16::try_from(*v).expect("A_X2 int16"))
                .collect();
            let x2 = unpad_d(&ssh, &x2_padded);
            let sha = sha256_i16_le(&x2);
            if let Some(ref d) = dump_dir {
                write_i16_le(&d.join(format!("prompt_{p_idx}_layer_{k:02}_x_out.i16")), &x2);
            }
            layer_out_shas[p_idx].push(sha);
            cur_x[p_idx] = x2;
        }
        total_witness_s += t_wit.elapsed().as_secs_f64();
        eprintln!("D63-ITEM9 | layer {k:02}/25: layout+define OK, witness(2 prompts) OK");
    }

    // 6. Stage OUT-C for both prompts.
    let mut prompt_jsons: Vec<String> = Vec::with_capacity(2);
    for p_idx in 0..2 {
        let cp = cps[p_idx];
        let row = cp.verdict_row();
        let x_row: Vec<i64> = (0..cp.d).map(|i| i64::from(cur_x[p_idx][row * cp.d + i])).collect();
        let ov = stage_out_c::out_values(cp, &tables, &x_row, true)
            .unwrap_or_else(|e| panic!("stage_out_c prompt {p_idx}: {e}"));
        let y_i16: Vec<i16> = ov.y[..cp.d]
            .iter()
            .map(|&v| i16::try_from(v).expect("out_c y int8/int16"))
            .collect();
        let y_sha = sha256_i16_le(&y_i16);
        if let Some(ref d) = dump_dir {
            write_i16_le(&d.join(format!("prompt_{p_idx}_out_y.i16")), &y_i16);
        }
        let shas_json: String = layer_out_shas[p_idx]
            .iter()
            .map(|s| format!("\"{s}\""))
            .collect::<Vec<_>>()
            .join(",");
        let content_json: String = contents[p_idx]
            .iter()
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let tokens_json: String = all_tokens[p_idx]
            .iter()
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(",");
        eprintln!(
            "D63-ITEM9 | prompt {p_idx} ({}, n={}, verdict_row={row}): d={}, a1={}, a2={}, margin={}, verdict={}",
            policies[p_idx].id, contents[p_idx].len(), ov.d, ov.a1, ov.a2, ov.margin, ov.verdict
        );
        prompt_jsons.push(format!(
            "{{\"prompt_index\":{p_idx},\"policy_id\":\"{}\",\"content_len\":{},\"verdict_row\":{row},\"content_ids\":[{content_json}],\"tokens_128\":[{tokens_json}],\"b_in_sha256\":\"{}\",\"layer_x_out_sha256s\":[{shas_json}],\"out_c\":{{\"d\":{},\"a1\":{},\"a2\":{},\"y_sha256\":\"{y_sha}\",\"margin\":{},\"verdict\":{}}}}}",
            policies[p_idx].id, contents[p_idx].len(), b_in_shas[p_idx], ov.d, ov.a1, ov.a2, ov.margin, ov.verdict
        ));
    }

    let elapsed_s = t_start.elapsed().as_secs_f64();
    eprintln!(
        "D63-ITEM9 | DONE in {elapsed_s:.2}s (load={load_s:.2}s, live_define_26L={total_define_s:.2}s, witness_26Lx2={total_witness_s:.2}s)"
    );

    if let Some(ref d) = dump_dir {
        let slots_json: String = LEAN_SHIELD_SLOTS
            .iter()
            .map(|&(m, e, dg)| format!("[{m},{e},{dg}]"))
            .collect::<Vec<_>>()
            .join(",");
        let layout_json = format!(
            "{{\n  \"profile\": \"{W16R2_SHIELD_T128_H24}\",\n  \"run_profile\": \"{RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV}\",\n  \"all_26_layers_identical_layout\": true,\n  \"a_rows\": 2504,\n  \"a_data_rows\": 2280,\n  \"a_site_rows\": 222,\n  \"a_prox_rows\": 2,\n  \"h_rows\": 2606,\n  \"h_data_rows\": 2516,\n  \"h_site_rows\": 88,\n  \"h_prox_rows\": 2,\n  \"a_sites\": 111,\n  \"h_sites\": 44,\n  \"nH\": 45,\n  \"a_groups\": 36,\n  \"h_groups\": 9,\n  \"m_rows\": 50,\n  \"n_functionals\": 34,\n  \"n_slots\": 23,\n  \"log_cols\": 14,\n  \"inv_rate\": 2,\n  \"n_queries\": 280,\n  \"b_rows\": 38,\n  \"b_sites\": 2,\n  \"n_a_planes\": 72,\n  \"n_h_planes\": 44,\n  \"n_range\": 13,\n  \"draws_per_slot\": {LEAN_SHIELD_DRAWS:?},\n  \"draws_sum\": 426,\n  \"terms_per_slot\": {LEAN_SHIELD_TERMS:?},\n  \"terms_sum\": 157,\n  \"a_sites_per_slot\": {LEAN_A_CNT:?},\n  \"h_sites_per_slot\": {LEAN_H_CNT:?},\n  \"slots\": [{slots_json}],\n  \"stage_in_c\": {{\"a_rows\": {}, \"h_rows\": {}, \"n_slots\": {}}},\n  \"stage_out_c\": {{\"a_rows\": {}, \"h_rows\": {}, \"n_slots\": {}}},\n  \"timing_seconds\": {{\"total\": {elapsed_s:.3}, \"load\": {load_s:.3}, \"live_define_26_layers\": {total_define_s:.3}, \"witness_26_layers_x2\": {total_witness_s:.3}}},\n  \"layers\": [\n    {}\n  ]\n}}\n",
            inc_lay.a_rows, inc_lay.h_rows, inc_lay.sched.slots.len(),
            outc_lay.a_rows, outc_lay.h_rows, outc_lay.sched.slots.len(),
            layer_layout_records.join(",\n    ")
        );
        std::fs::write(d.join("rust_layout_audit.json"), layout_json).expect("write rust_layout_audit.json");
        let fwd_json = format!(
            "{{\n  \"schema\": \"zk60-d63-item9c-rust-forward/1\",\n  \"profile\": \"{W16R2_SHIELD_T128_H24}\",\n  \"num_layers\": 26,\n  \"prompts\": [\n    {}\n  ]\n}}\n",
            prompt_jsons.join(",\n    ")
        );
        std::fs::write(d.join("rust_forward_meta.json"), fwd_json).expect("write rust_forward_meta.json");
    }
}
