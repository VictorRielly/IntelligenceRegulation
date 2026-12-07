//! Additive Shieldstral T128 public-development block core.

use super::{layout::Layout, shape::Shape};
use crate::{field::Fp, ntt::NttTables, pcs, transcript::Transcript};
use astra_column_multiproof::wide::TowerWire;
use crate::gpu::{
    metal_first_fold::FirstFoldBackendMode,
    metal_wide::WideBackendMode,
    metal_wide_commit::WideCommitBackendMode,
};
use zk60_b6b_opening_dev::{
    Layout as WideLayout, RowUnion,
    row_fold::{PadPolicy, native::{Code, Coins, CommittedSource, Geometry, SourceClaims, SourceSchedule, Tower, TowerProof, WideEncodeError as B6bWideEncodeError, WideRowEncoder as B6bWideRowEncoder}},
};

struct WideBridge(WideBackendMode);

impl B6bWideRowEncoder for WideBridge {
    fn forward_rows(&self, coeff_rows: &mut [Fp], row_log: u32, ntt: &NttTables) -> Result<(), B6bWideEncodeError> {
        self.0
            .forward_rows(coeff_rows, row_log, ntt)
            .map_err(|e| B6bWideEncodeError(e.0))
    }
}

fn wide_encoder() -> Result<WideBridge, String> {
    WideBackendMode::from_env()
        .map(WideBridge)
        .map_err(|e| format!("B6b wide encoder: {e}"))
}

fn bat_wide_encoder() -> Result<WideBridge, String> {
    WideBackendMode::from_env_bat()
        .map(WideBridge)
        .map_err(|e| format!("B6b BAT wide encoder: {e}"))
}

fn wide_committer() -> Result<WideCommitBackendMode, String> {
    WideCommitBackendMode::from_env().map_err(|e| format!("B6b wide committer: {e}"))
}

fn first_fold_backend() -> Result<FirstFoldBackendMode, String> {
    FirstFoldBackendMode::from_env().map_err(|e| format!("B6b first fold backend: {e}"))
}

// J uses the same optional runtime encoder as the existing compact source.
// It does not use the attached block tower as its commitment owner.
pub(super) fn joint_row_encoder() -> Result<impl B6bWideRowEncoder, String> {
    wide_encoder()
}

pub(super) fn enabled(sh: &Shape) -> bool { super::shape::is_w16b6b_profile(sh.profile) }

pub(super) fn revision2(sh: &Shape) -> bool {
    matches!(
        sh.profile,
        super::shape::W16B6B_SHIELD_T128_H24_V2
            | super::shape::W16B6B_SHIELD_T128_H24_V3
            | super::shape::W16B6B_8B_T128_H24_V2
            | super::shape::W16B6B_8B_T128_H24_V3
    )
}

fn policy(q: usize) -> PadPolicy { PadPolicy { words_per_row: q, sample_count: q } }
fn err(e: impl std::fmt::Debug) -> String { format!("B6b compact block: {e:?}") }

fn schedules(lay: &Layout) -> Result<[SourceSchedule; 2], String> {
    if !enabled(lay.shape()) {
        return Err("B6b tower needs an opt-in compact block profile".into());
    }
    let old = lay.shape().log_cols as u32;
    let a = SourceSchedule::new(old, lay.a_data_rows, lay.a_site_rows().len()/2, 20).map_err(err)?;
    let h = SourceSchedule::new(old, lay.h_data_rows, lay.h_site_rows().len()/2, 20).map_err(err)?;
    if super::shape::is_w16b6b_shield_profile(lay.shape().profile) {
        if (lay.a_mask_base, lay.h_mask_base, lay.m_rows()) != (2280, 2516, 50)
            || (a.layout().rows(), h.layout().rows()) != (36, 40)
        {
            return Err("unexpected installed Shieldstral layout for B6b".into());
        }
    } else {
        let total_rows = a.layout().rows() + h.layout().rows();
        if old != 14 || lay.m_rows() != 50 || a.layout().rows() == 0 || h.layout().rows() == 0 || !(65..=128).contains(&total_rows) {
            return Err(format!(
                "unexpected 8B compact layout for B6b: log_cols={old}, m_rows={}, wide_rows=({}, {})",
                lay.m_rows(), a.layout().rows(), h.layout().rows()
            ));
        }
    }
    Ok([a,h])
}

pub(super) fn tower(lay: &Layout) -> Result<Tower, String> {
    let [a,h] = schedules(lay)?;
    tower_at(a.layout(), h.layout(), revision2(lay.shape()), lay.shape().hash_tag().leaf_rule())
}

// /2 fixes the measured rate 1/8; the /1 geometry is unchanged.
const V2_W2_CHECKS: usize = 138;
const V2_W2_CODE_LOG: u32 = 18;

fn tower_at(a: WideLayout, h: WideLayout, v2: bool, leaf_rule: zkp_core::hashtag::LeafRule) -> Result<Tower, String> {
    let union = RowUnion::new(a, h).map_err(err)?;
    let (w2_checks, w2_code_log) = if v2 { (V2_W2_CHECKS, V2_W2_CODE_LOG) } else { (120, 20) };
    let first = Geometry::from_layouts(union, policy(275), 21, 1<<15, policy(w2_checks), w2_code_log).map_err(err)?;
    let tower = Tower::new(first,
        Code { width: 1024, policy: policy(120), code_log: 15 },
        Code { width: 2048, policy: policy(120), code_log: 16 },
    ).map_err(err)?;
    let s = tower.wire_shapes();
    let geometry = |x: zk60_b6b_opening_dev::row_fold::native::Shape| (x.width(), x.pads(), x.checks(), x.depth());
    if geometry(s.a) != geometry(s.h) { return Err("W16B6B sources have inconsistent code geometry".into()); }
    let tower = if v2 { tower.allow_zero_draws() } else { tower };
    Ok(tower.with_leaf_rule(leaf_rule))
}

/// Exact packed word capacity for a `/2` source (`A`: `36 * 2^20`, `H`: `40 * 2^20`),
/// letting callers allocate the exact buffer once with zero legacy-mask overshoot
/// and zero reallocation inside `pack_owned`.
pub(super) fn source_capacity_words(lay: &Layout, is_h: bool) -> Result<usize, String> {
    Ok(schedules(lay)?[usize::from(is_h)].layout().capacity_words())
}

pub(super) struct Source {
    /// Retained only on `/1` (where legacy site mask rows live in `data`).
    /// On `/2`, `data` is moved in place into `commitment.message()` with zero
    /// duplication and borrowed via `&self.commitment.message()[..self.data_len]`.
    data: Option<Vec<Fp>>,
    data_len: usize,
    masks: Option<super::argument::CompactSlotMasks>,
    commitment: CommittedSource<'static>,
}

impl Source {
    pub(super) fn new(lay: &Layout, mut data: Vec<Fp>, is_h: bool, ntt: &NttTables) -> Result<Self, String> {
        let compact = tower(lay)?;
        let mut coins = Coins::from_os().map_err(err)?;
        let mask_base = if is_h { lay.h_mask_base } else { lay.a_mask_base };
        let schedule = schedules(lay)?[usize::from(is_h)];
        let data_len = if revision2(lay.shape()) { mask_base * lay.n() } else { data.len() };
        let (retained_data, packed, masks) = if revision2(lay.shape()) {
            data.truncate(data_len);
            let cap = schedule.layout().capacity_words();
            if data.capacity() > cap {
                data.shrink_to(cap);
            }
            let (packed, masks) = schedule.prepare_data_and_site_masks_owned(data, &mut coins).map_err(err)?;
            (None, packed, Some(super::argument::CompactSlotMasks::new(mask_base, masks)))
        } else {
            let packed = schedule.prepare_prover(&mut data, &mut coins).map_err(err)?;
            (Some(data), packed, None)
        };
        let g = compact.source_geometry();
        let committer = wide_committer()?;
        let commitment = if is_h { g.commit_h_owned_with_committer(packed, ntt, &mut coins, &committer) }
            else { g.commit_a_owned_with_committer(packed, ntt, &mut coins, &committer) }.map_err(err)?;
        Ok(Self { data: retained_data, data_len, masks, commitment })
    }
    pub(super) fn data_words(&self) -> &[Fp] {
        match &self.data {
            Some(d) => d,
            None => &self.commitment.message()[..self.data_len],
        }
    }
    pub(super) fn slot_masks(&self) -> Option<&super::argument::CompactSlotMasks> { self.masks.as_ref() }
    pub(super) fn root(&self) -> [u8;32] { self.commitment.root() }
    pub(super) fn host_bytes(&self) -> usize {
        self.data.as_ref().map_or(0, |d| d.capacity() * 8)
            + self.masks.as_ref().map_or(0, super::argument::CompactSlotMasks::host_bytes)
            + self.commitment.owned_host_bytes()
    }
}

fn claims(lay: &Layout, a: &[pcs::ZClaim], h: &[pcs::ZClaim]) -> Result<SourceClaims, String> {
    let [sa, sh] = schedules(lay)?;
    let (balance, h_sites) = h.split_last().ok_or("H exactly one trailing LogUp identity")?;
    // The caller appends logup_sum_claim(lay) itself; no claim metadata
    // is decoded from the opening or its statement.
    SourceClaims::new(sa, sh, a, h_sites, balance).map_err(err)
}

pub(super) fn prove(lay: &Layout, a: Source, h: Source, ac: &[pcs::ZClaim], hc: &[pcs::ZClaim],
    ntt: &NttTables, tr: &mut Transcript,
) -> Result<TowerProof, String> {
    let Source { data: a_data, masks: a_masks, commitment: a_commit, .. } = a;
    let Source { data: h_data, masks: h_masks, commitment: h_commit, .. } = h;
    drop(a_data);
    drop(a_masks);
    drop(h_data);
    drop(h_masks);
    let mut coins = Coins::from_os().map_err(err)?;
    let committer = wide_committer()?;
    let bat_encoder = bat_wide_encoder()?;
    let first_fold = first_fold_backend()?;
    tower(lay)?.prove_attached_owned_with_all_backends(&claims(lay,ac,hc)?, tr, a_commit, h_commit, ntt, &mut coins, &committer, &bat_encoder, &first_fold).map_err(err)
}

pub(super) fn verify(lay: &Layout, a: [u8;32], h: [u8;32], ac: &[pcs::ZClaim], hc: &[pcs::ZClaim],
    proof: &TowerProof, ntt: &NttTables, tr: &mut Transcript,
) -> Result<(), String> {
    tower(lay)?.verify_attached(&claims(lay,ac,hc)?, tr, a, h, proof, ntt).map_err(err)
}

pub(super) fn wire(lay: &Layout) -> Result<TowerWire, String> {
    Ok(TowerWire::new(&tower(lay)?))
}

pub(super) fn absorb_source(lay: &Layout, is_h: bool, root: &[u8;32], tr: &mut Transcript) -> Result<(), String> {
    let label: &[u8] = if is_h { b"H" } else { b"A" };
    if !enabled(lay.shape()) {
        let rows = if is_h { lay.h_rows } else { lay.a_rows };
        super::protocol::absorb_root(tr, label, root, rows, lay.shape().log_cols);
    } else {
        let shapes = tower(lay)?.wire_shapes();
        let s = if is_h { shapes.h } else { shapes.a };
        super::protocol::absorb_root(tr, label, root, s.physical_lanes(), s.width().ilog2() as usize);
        tr.absorb_u64(b"b6b-source-data-rows", s.logical_rows() as u64);
        tr.absorb_u64(b"b6b-source-code-log", s.depth() as u64);
        tr.absorb_u64(b"b6b-source-pads", s.pads() as u64);
    }
    Ok(())
}

// Conservative per-block interactive error subtotal: three row fold
// lines, two old generator relations per fold, one terminal generator
// relation, and upper allowances for the field events. Existing W16B1
// terms remain in the outer count rather than being deducted.
pub(super) fn tower_error() -> f64 {
    let field = (crate::field::P as f64).powi(2);
    let miss = |w: u64, n: u64, q: u64| {
        let e = (n-w-q)/2;
        (1.0 - ((e+1) as f64)/(n as f64)).powi(q as i32)
    };
    let fold_lines = ((7u64<<21) + (6u64<<20) + (6u64<<15)) as f64/field;
    let columns = 2.0*(miss(1<<20,1<<21,275) + miss(1<<15,1<<20,120) + miss(1024,1<<15,120))
        + miss(2048,1<<16,120);
    fold_lines + columns + ((1u64<<16)+4096) as f64/field
}

pub(super) fn tower_error_for(lay: &Layout) -> Result<f64, String> {
    Ok(tower_error_of(&tower(lay)?))
}

pub(super) fn classifier_tower_error(sh: &Shape) -> f64 {
    if !enabled(sh) { return 0.0; }
    if !revision2(sh) { return tower_error(); }
    static V2: std::sync::OnceLock<f64> = std::sync::OnceLock::new();
    *V2.get_or_init(|| {
        let layout = |rows: usize, sites| WideLayout::new(20, rows << 14, sites).expect("fixed installed W16B6B schedule");
        let tower = tower_at(layout(2280, 111), layout(2516, 44), true, zkp_core::hashtag::LeafRule::TwoStep).expect("fixed installed W16B6B tower");
        tower_error_of(&tower)
    })
}

/// W16B6B checked accounting (W16B6B_RUN_ACCOUNTING_20261129.md): the same
/// per-block sum as `tower_error`, derived from the verifier-owned wire shapes
/// so that a changed tower cannot keep a stale constant. Each column term is
/// the delta/2 rule (1 - (e + 1)/N)^t, e = floor((N - K)/2), K = width + pads:
/// two position lists (folded source, U row) at A/H, W2 and W3, one at BASE.
/// One line N/p^2 per fold round at A/H, W2 and W3, and BASE's lambda line at
/// W4. The 1,232 counted small-field events stay inside the carried 4096.
pub(super) fn tower_error_of(t: &Tower) -> f64 {
    let s = t.wire_shapes();
    let field = (crate::field::P as f64).powi(2);
    let miss = |w: usize, p: usize, q: usize, d: u32| {
        let n = 1u64 << d;
        let e = (n - (w + p) as u64) / 2;
        (1.0 - ((e + 1) as f64) / (n as f64)).powi(q as i32)
    };
    let columns = 2.0 * (miss(s.a.width(), s.a.pads(), s.a.checks(), s.a.depth())
        + miss(s.w2.width(), s.w2.pads(), s.w2.checks(), s.w2.depth())
        + miss(s.w3.width(), s.w3.pads(), s.w3.checks(), s.w3.depth()))
        + miss(s.w4.width(), s.w4.pads(), s.w4.checks(), s.w4.depth());
    let lines = ((s.fold_rounds[0] as u64) << s.a.depth()) + ((s.fold_rounds[1] as u64) << s.w2.depth())
        + ((s.fold_rounds[2] as u64) << s.w3.depth()) + (1u64 << s.w4.depth());
    lines as f64 / field + columns + 4096.0 / field
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::private_block::{protocol, run, shape::{self, W16B6B_SHIELD_T128_H24}, token_io::classify};

    #[test]
    fn b6b_is_additive_and_keeps_the_native_circuit_layout() {
        // Layer 0 of the pinned T128 export (profile SHA-256 94643880…).
        // Generic R13 census calibration uses different window widths, so
        // it does not have the installed layout admitted by the tower.
        let c = shape::NormCalibration {
            tn: 9, cn_a: 848, cn_m: 1716, ceps: 2439,
            sh_ao: 7, sh_qkv: 8, sh_s: 7, sh_o: 9, sh_g: 8, sh_h: 16, sh_z: 8,
        };
        let baseline = Shape::accuracy_trained(shape::W16R2_SHIELD_T128_H24, &c, 9, 20).unwrap();
        let compact = Shape::accuracy_trained(W16B6B_SHIELD_T128_H24, &c, 9, 20).unwrap();
        let a = Layout::for_shape(&baseline).unwrap();
        let b = Layout::for_shape(&compact).unwrap();
        assert_eq!(shape::W16R2_PROFILES.len(), 3);
        assert_eq!(run::W16R2_DEV_CLASSIFY_RUN_PROFILES.len(), 1);
        assert_eq!(classify::W16R2_DEV_CHUNK_OVERLAPS.len(), 1);
        assert!(shape::W16R2_PROFILES.iter().all(|s| s.profile != compact.profile));
        assert_eq!(run::w16r2_dev_classify_block(run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV), Some(compact.profile));
        assert_eq!(classify::chunk_overlap_of(run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV).unwrap(), 8);
        assert_eq!(a.slots(), b.slots());
        assert_eq!((a.n(), a.a_data_rows, a.h_data_rows, a.m_rows()), (b.n(), b.a_data_rows, b.h_data_rows, b.m_rows()));
        assert_eq!((baseline.endpoint_log_n, baseline.endpoint_inv_rate, protocol::ntt_log_at(&baseline)), (14, 2, 15));
        assert_eq!((compact.endpoint_log_n, compact.endpoint_inv_rate, protocol::ntt_log_at(&compact)), (12, 8, 21));
        assert!(!enabled(&baseline) && enabled(&compact));
        assert_ne!(baseline.hash_tag(), compact.hash_tag());
        assert_eq!((b.a_mask_base, b.h_mask_base, b.m_rows()), (2280, 2516, 50));
        assert_eq!(tower(&b).unwrap().ordinary_payload_bytes(), 1_006_408);
    }

    #[test]
    fn b6b_v2_parameter_words_match_the_coordinator_text() {
        // Public test statement with the installed T128 geometry and D27
        // tier. No witness, published proof or checkpoint is generated.
        let (st, _, _) = classify::census_classify_statement(run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2, 26);
        let line = st.parameter_line().unwrap();
        let words = line.split('/').find(|part| part.starts_with("whole-run-floor-")).unwrap();
        assert_eq!(words, "whole-run-floor-97-bits-60-openings-column-plus-logup-derived-plus-pcs-field-and-sumcheck-plus-one-b6b-attached-tower-per-block-delta-half-bound-with-27-boundary-openings-at-the-unique-decoding-radius-d59");
        println!("W16B6B_V2_WHOLE_RUN={words}");
    }

    #[test]
    fn b6b_v2_is_a_separate_opt_in_with_exact_opening_counts() {
        let c = shape::NormCalibration {
            tn: 9, cn_a: 848, cn_m: 1716, ceps: 2439,
            sh_ao: 7, sh_qkv: 8, sh_s: 7, sh_o: 9, sh_g: 8, sh_h: 16, sh_z: 8,
        };
        let v1 = Shape::accuracy_trained(W16B6B_SHIELD_T128_H24, &c, 9, 20).unwrap();
        let v2 = Shape::accuracy_trained(shape::W16B6B_SHIELD_T128_H24_V2, &c, 9, 20).unwrap();
        assert!(!revision2(&v1) && revision2(&v2));
        assert_ne!(v1.hash_tag(), v2.hash_tag());
        assert!(run::RunShape::new(v1.clone(), 26, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV).is_ok());
        assert!(run::RunShape::new(v2.clone(), 26, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2).is_ok());
        assert!(run::RunShape::new(v1.clone(), 26, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2).is_err());
        assert!(run::RunShape::new(v2.clone(), 26, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV).is_err());
        assert!(!run::CLASSIFY_RUN_PROFILES.contains(&run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2));
        let mut v1_col = vec![0.0; 7];
        let mut v2_col = vec![0.0; 7];
        let (v1_special, _) = crate::private_block::token_io::run::push_classifier_block_openings(&v1, 26, &mut v1_col);
        let (v2_special, _) = crate::private_block::token_io::run::push_classifier_block_openings(&v2, 26, &mut v2_col);
        assert_eq!((v1_col.len(), v1_special), (112, 79));
        assert_eq!((v2_col.len(), v2_special), (60, 27));
        // The shared token-run accountant still has its original rule.
        let mut other = vec![0.0; 7];
        let (other_special, _) = crate::private_block::token_io::run::push_block_openings(&v2, 26, &mut other);
        assert_eq!((other.len(), other_special), (112, 79));
        let tower_v1 = tower(&Layout::for_shape(&v1).unwrap()).unwrap();
        let tower_v2 = tower(&Layout::for_shape(&v2).unwrap()).unwrap();
        let g1 = tower_v1.wire_shapes().w2;
        let g2 = tower_v2.wire_shapes().w2;
        assert_eq!((g1.width(), g1.pads(), g1.checks(), g1.depth()), (1<<15, 120, 120, 20));
        assert_eq!((g2.width(), g2.pads(), g2.checks(), g2.depth()), (1<<15, 138, 138, 18));
        assert_eq!(g1.logical_rows(), g2.logical_rows());
        assert_eq!(tower_v1.wire_shapes().fold_rounds, tower_v2.wire_shapes().fold_rounds);
        assert_eq!(classifier_tower_error(&v2), tower_error_of(&tower_v2));
    }

    #[test]
    fn b6b_tower_allowance_is_the_itemised_sum_of_its_wire_shapes() {
        let c = shape::NormCalibration {
            tn: 9, cn_a: 848, cn_m: 1716, ceps: 2439,
            sh_ao: 7, sh_qkv: 8, sh_s: 7, sh_o: 9, sh_g: 8, sh_h: 16, sh_z: 8,
        };
        let compact = Shape::accuracy_trained(W16B6B_SHIELD_T128_H24, &c, 9, 20).unwrap();
        let t = tower(&Layout::for_shape(&compact).unwrap()).unwrap();
        let s = t.wire_shapes();
        assert_eq!(s.fold_rounds, [7, 6, 6]);
        for x in [s.a, s.h] {
            assert_eq!((x.width(), x.pads(), x.checks(), x.depth()), (1 << 20, 275, 275, 21));
        }
        assert_eq!((s.w2.width(), s.w2.pads(), s.w2.checks(), s.w2.depth(), s.w2.logical_rows()), (1 << 15, 120, 120, 20, 33));
        assert_eq!((s.w3.width(), s.w3.pads(), s.w3.checks(), s.w3.depth(), s.w3.logical_rows()), (1024, 120, 120, 15, 33));
        assert_eq!((s.w4.width(), s.w4.pads(), s.w4.checks(), s.w4.depth(), s.w4.logical_rows()), (2048, 120, 120, 16, 1));
        let (fixed, derived) = (tower_error(), tower_error_of(&t));
        assert!((fixed - derived).abs() <= 1e-12 * fixed, "{fixed:e} {derived:e}");
        // w16b6b_run_accounting.out.txt: 2^-103.6534 a block, 2^-98.9530 over 26 blocks
        assert!((-fixed.log2() - 103.6534).abs() < 1e-3);
        assert!((-(26.0 * fixed).log2() - 98.9530).abs() < 1e-3);
    }

    #[test]
    fn d90_8b_compact_layout_matches_sol_count_and_keeps_rate2_endpoints() {
        let base = crate::private_block::range16_tests::built(shape::W16R2_8B_T128_H24);
        let compact = crate::private_block::range16_tests::built(shape::W16B6B_8B_T128_H24_V2);
        let (base_sh, _, _, _) = crate::private_block::range16_tests::case(base, 3);
        let (sh, _, _, _) = crate::private_block::range16_tests::case(compact, 3);
        let la = Layout::for_shape(&base_sh).unwrap();
        let lb = Layout::for_shape(&sh).unwrap();
        assert_eq!(shape::W16R2_PROFILES.len(), 3);
        assert!(shape::W16R2_PROFILES.iter().all(|s| s.profile != sh.profile));
        assert!(enabled(&sh) && revision2(&sh));
        assert!(!shape::is_w16b6b_shield_profile(sh.profile));
        assert_ne!(base_sh.hash_tag(), sh.hash_tag());
        assert_eq!((la.a_data_rows, la.h_data_rows, la.m_rows()), (lb.a_data_rows, lb.h_data_rows, lb.m_rows()));
        assert_eq!((lb.a_mask_base, lb.h_mask_base, lb.m_rows()), (2280, 2516, 50));
        // Retains W16R2 8B external endpoint geometry (log_n=14, inv_rate=2, rows=37) while using log-21 NTT.
        assert_eq!((sh.endpoint_log_n, sh.endpoint_inv_rate, sh.endpoint_rows, protocol::ntt_log_at(&sh)), (14, 2, 37, 21));
        let [sa, sh_sched] = schedules(&lb).unwrap();
        assert_eq!((sa.layout().rows(), sh_sched.layout().rows()), (36, 40));
        let t = tower(&lb).unwrap();
        let s = t.wire_shapes();
        assert_eq!(s.a.physical_lanes() + s.h.physical_lanes(), 78);
        assert_eq!(s.fold_rounds, [7, 6, 6]);
        assert_eq!((s.w2.width(), s.w2.pads(), s.w2.checks(), s.w2.depth(), s.w2.logical_rows()), (1 << 15, 138, 138, 18, 33));
        assert_eq!((s.w3.width(), s.w3.pads(), s.w3.checks(), s.w3.depth(), s.w3.logical_rows()), (1024, 120, 120, 15, 33));
        assert_eq!((s.w4.width(), s.w4.pads(), s.w4.checks(), s.w4.depth(), s.w4.logical_rows()), (2048, 120, 120, 16, 1));
        let err = tower_error_for(&lb).unwrap();
        // /2 raises W2 from 120 checks at depth 20 to 138 checks at depth 18 -> 104.0138 bits/block.
        assert!((-err.log2() - 104.0138).abs() < 1e-3, "unexpected 8B /2 block tower error: {}", -err.log2());
    }

    #[test]
    fn b6b_v2_presized_h_data_preserves_nonzero_h_u_rows_and_rng_cursor() {
        let c = shape::NormCalibration {
            tn: 9, cn_a: 848, cn_m: 1716, ceps: 2439,
            sh_ao: 7, sh_qkv: 8, sh_s: 7, sh_o: 9, sh_g: 8, sh_h: 16, sh_z: 8,
        };
        let v2 = Shape::accuracy_trained(shape::W16B6B_SHIELD_T128_H24_V2, &c, 9, 20).unwrap();
        let lay = Layout::for_shape(&v2).unwrap();
        let n = lay.n();
        let h_len = lay.h_mask_base * n;
        let a_cap = source_capacity_words(&lay, false).unwrap();
        let h_cap = source_capacity_words(&lay, true).unwrap();
        assert_eq!(a_cap, 36 << 20);
        assert_eq!(h_cap, 40 << 20);
        assert!(a_cap >= lay.a_mask_base * n && a_cap < lay.a_rows * n);
        assert!(h_cap >= h_len && h_cap < lay.h_rows * n);
        // Both hidden zero-sum rows live strictly inside [..h_mask_base*n].
        let u_rows = lay.h_u_rows();
        assert!(u_rows.iter().all(|&r| r < lay.h_mask_base));

        let mut h_old = vec![Fp::ZERO; lay.h_rows * n];
        let mut h_new = Vec::with_capacity(h_cap);
        h_new.resize(h_len, Fp::ZERO);
        let mut rng_old = crate::zk::ZkRng::new(0xB6B4_501u64, b"h-u-rows-parity");
        let mut rng_new = crate::zk::ZkRng::new(0xB6B4_501u64, b"h-u-rows-parity");
        for (buf, rng) in [(&mut h_old, &mut rng_old), (&mut h_new, &mut rng_new)] {
            for r in u_rows {
                let row = &mut buf[r * n..(r + 1) * n];
                rng.fill_fp(&mut row[..n - 1]);
                let sum = row[..n - 1].iter().fold(Fp::ZERO, |s, v| s.add(*v));
                row[n - 1] = sum.neg();
            }
        }
        assert_eq!(h_new.as_slice(), &h_old[..h_len]);
        assert_eq!(rng_new.fp(), rng_old.fp());
        for r in u_rows {
            let row = &h_new[r * n..(r + 1) * n];
            assert!(row.iter().any(|&v| v != Fp::ZERO), "h_u row {r} must be masked nonzero");
            assert_eq!(row.iter().fold(Fp::ZERO, |s, &v| s.add(v)), Fp::ZERO);
        }
    }
}
