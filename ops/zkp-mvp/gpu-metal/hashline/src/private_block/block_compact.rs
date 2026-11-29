//! Additive Shieldstral T128 public-development block core.

use super::{layout::Layout, shape::{Shape, W16B6B_SHIELD_T128_H24}};
use crate::{field::Fp, ntt::NttTables, pcs, transcript::Transcript};
use astra_column_multiproof::wide::TowerWire;
use crate::gpu::metal_wide::WideBackendMode;
use zk60_b6b_opening_dev::{
    RowUnion,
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

pub(super) fn enabled(sh: &Shape) -> bool { sh.profile == W16B6B_SHIELD_T128_H24 }

fn policy(q: usize) -> PadPolicy { PadPolicy { words_per_row: q, sample_count: q } }
fn err(e: impl std::fmt::Debug) -> String { format!("B6b compact block: {e:?}") }

fn schedules(lay: &Layout) -> Result<[SourceSchedule; 2], String> {
    if !enabled(lay.shape()) {
        return Err("B6b tower needs the separately named classifier profile".into());
    }
    let old = lay.shape().log_cols as u32;
    let a = SourceSchedule::new(old, lay.a_data_rows, lay.a_site_rows().len()/2, 20).map_err(err)?;
    let h = SourceSchedule::new(old, lay.h_data_rows, lay.h_site_rows().len()/2, 20).map_err(err)?;
    if (lay.a_mask_base, lay.h_mask_base, lay.m_rows()) != (2280, 2516, 50)
        || (a.layout().rows(), h.layout().rows()) != (36, 40)
    {
        return Err("unexpected installed Shieldstral layout for B6b".into());
    }
    Ok([a,h])
}

pub(super) fn tower(lay: &Layout) -> Result<Tower, String> {
    let [a,h] = schedules(lay)?;
    let union = RowUnion::new(a.layout(), h.layout()).map_err(err)?;
    let first = Geometry::from_layouts(union, policy(275), 21, 1<<15, policy(120), 20).map_err(err)?;
    Tower::new(first,
        Code { width: 1024, policy: policy(120), code_log: 15 },
        Code { width: 2048, policy: policy(120), code_log: 16 },
    ).map_err(err)
}

pub(super) struct Source {
    scratch: Vec<Fp>,
    commitment: CommittedSource<'static>,
}

impl Source {
    pub(super) fn new(lay: &Layout, mut scratch: Vec<Fp>, is_h: bool, ntt: &NttTables) -> Result<Self, String> {
        let compact = tower(lay)?;
        let mut coins = Coins::from_os().map_err(err)?;
        let data = schedules(lay)?[usize::from(is_h)].prepare_prover(&mut scratch, &mut coins).map_err(err)?;
        let g = compact.source_geometry();
        let encoder = wide_encoder()?;
        let commitment = if is_h { g.commit_h_owned_with(data, ntt, &mut coins, &encoder) }
            else { g.commit_a_owned_with(data, ntt, &mut coins, &encoder) }.map_err(err)?;
        Ok(Self { scratch, commitment })
    }
    pub(super) fn words(&self) -> &[Fp] { &self.scratch }
    pub(super) fn root(&self) -> [u8;32] { self.commitment.root() }
    pub(super) fn host_bytes(&self) -> usize {
        self.scratch.capacity()*8 + self.commitment.owned_host_bytes()
    }
}

fn claims(lay: &Layout, a: &[pcs::ZClaim], h: &[pcs::ZClaim]) -> Result<SourceClaims, String> {
    let [sa, sh] = schedules(lay)?;
    let (balance, h_sites) = h.split_last().ok_or("H exactly one trailing LogUp identity")?;
    // The caller appends logup_sum_claim(lay) itself; no claim metadata
    // is decoded from the opening or its statement.
    SourceClaims::new(sa, sh, a, h_sites, balance).map_err(err)
}

pub(super) fn prove(lay: &Layout, a: &Source, h: &Source, ac: &[pcs::ZClaim], hc: &[pcs::ZClaim],
    ntt: &NttTables, tr: &mut Transcript,
) -> Result<TowerProof, String> {
    let mut coins = Coins::from_os().map_err(err)?;
    let encoder = wide_encoder()?;
    tower(lay)?.prove_attached_with(&claims(lay,ac,hc)?, tr, &a.commitment, &h.commitment, ntt, &mut coins, &encoder).map_err(err)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::private_block::{protocol, run, shape, token_io::classify};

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
}
