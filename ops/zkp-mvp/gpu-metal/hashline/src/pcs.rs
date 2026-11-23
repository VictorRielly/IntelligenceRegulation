//! Compatibility adapter; the canonical Ligero commitment lives in
//! `zkp_core::pcs` (moved there in CL20 round 12, byte-for-byte: same
//! encoding, leaves, labels, transcript consumption, RNG draw order and
//! serialization).
//!
//! What stays here is hashline's GPU dispatch and its process-level
//! switches: the runtime toggle (`HL_GPU=1`, `gpu::enabled()`) and the
//! decline-to-CPU messages live in `gpu::backend()`, the `HL_TIMING` report
//! of `open` is printed here from the core's returned clocks, and
//! `commit_zk_device` (the hiding commitment of a buffer the device already
//! holds) keeps its `gpu::Pooled` argument. Every type below IS the core's
//! type: `Committed`, `CommittedZk` and `Store` are the core's generics
//! instantiated with the device store (`gpu::DevStore` = the CUDA
//! `DevCommit` under `--features gpu-cuda`, the uninhabited
//! `zkp_core::pcs::NoExternal` otherwise), so the `Store::Device(dc)` arms
//! in layer.rs, zk.rs and wcache.rs compile unchanged and nothing is
//! converted or copied.

pub use zkp_core::pcs::*;

use crate::field::Fp;
use crate::gpu::{backend, DevStore};
use crate::ntt::NttTables;
use crate::transcript::Transcript;
use zkp_core::rng::ZkRng;

/// The core's store, holding hashline's device form when the GPU made it.
pub type Store = zkp_core::pcs::Store<DevStore>;
/// The core's committed matrix over hashline's device store.
pub type Committed = zkp_core::pcs::Committed<DevStore>;
/// The core's hiding committed matrix over hashline's device store.
pub type CommittedZk = zkp_core::pcs::CommittedZk<DevStore>;

/// The weight ONE claim part puts on row `r` of a commitment `2^log_cols` columns wide, by
/// the rule the core opens with (its private `zpart_weights`):
/// - a slice of a row or less weights its own row by `coef`;
/// - a sum slice spanning several rows weights each of them by `coef`;
/// - an evaluation slice spanning several rows weights its row `r0 + i` by
///   `coef * eq_table_msb(point[..ls - log_cols])[i]`.
///
/// Rows the part does not cover get zero. The schedule audits use it to compute the row
/// weights a claim actually induces on its reserved pair (D63 L4 finding 3).
pub fn zpart_row_weight(p: &ZPart, log_cols: usize, r: usize) -> crate::field::Fp2 {
    let n = 1usize << log_cols;
    let ls = p.slice.log_size as usize;
    let r0 = p.slice.offset / n;
    if ls < log_cols {
        return if r == r0 { p.coef } else { crate::field::Fp2::ZERO };
    }
    let lr = ls - log_cols;
    if r < r0 || r >= r0 + (1usize << lr) {
        return crate::field::Fp2::ZERO;
    }
    if p.point.is_empty() {
        return p.coef;
    }
    p.coef.mul(zkp_core::mle::eq_table_msb(&p.point[..lr])[r - r0])
}

/// Commit to `data` (length must be a multiple of n); the device path
/// (`HL_GPU=1`) is offered first and declines to the CPU body.
pub fn commit(params: &PcsParams, data: &[Fp], ntt: &NttTables) -> Committed {
    zkp_core::pcs::commit_with(&backend(), params, data, ntt)
}

/// [FSP-HOST] ITEM (a) of the five-second plan's step 4: commit a v3
/// layer's W matrix with the three int8 weight planes as the SOURCE,
/// instead of the `Vec<Fp>` block tiling of them that `prove_layer_v3`
/// builds and throws away.
///
/// `None` is a DECLINE and never an error: the caller (layer.rs, through
/// `wcache::commit_w_planes`) then builds that `Vec<Fp>` exactly as before
/// and calls `commit`, so the inherited arm stays in the binary for the
/// A/B and for rollback, and every configuration this entry does not serve
/// — no `gpu-cuda` feature, `HL_GPU` unset, the device declining the
/// shape, `HL_GPU_NARROW=0`, no `k_widen`, no packing scratch — keeps the
/// behaviour it has today.
///
/// It cannot go through `zkp_core::pcs::commit_with` (the core is not this
/// lane's crate and its `Backend` seam passes `&[Fp]`), so it mirrors that
/// function's DEVICE BRANCH exactly — `try_commit`'s leaves,
/// `MerkleTree::build`, `Committed { params, rows, store: Device, tree }` —
/// the way `commit_zk_device` below already does.
#[cfg(feature = "gpu-cuda")]
pub fn commit_planes(params: &PcsParams, pt: &crate::gpu::PlaneTiling, ntt: &NttTables) -> Option<Committed> {
    use crate::merkle::MerkleTree;
    if !crate::gpu::enabled() {
        return None;
    }
    let n = params.cols();
    let len = pt.len();
    if len == 0 || len % n != 0 {
        return None;
    }
    match crate::gpu::dev_commit_planes(params, pt, ntt) {
        Ok((dc, leaves)) => {
            let tree = MerkleTree::build(leaves);
            Some(Committed { params: *params, rows: len / n, store: Store::Device(dc), tree })
        }
        Err(e) => {
            crate::gpu::declined("[FSP-HOST] plane commit", &e.to_string());
            None
        }
    }
}

/// Without the device feature there is no plane path at all.
#[cfg(not(feature = "gpu-cuda"))]
pub fn commit_planes(_params: &PcsParams, _pt: &crate::gpu::PlaneTiling, _ntt: &NttTables) -> Option<Committed> {
    None
}

/// Prover: open `claims` on the commitment (see `zkp_core::pcs::open`);
/// `HL_TIMING=1` prints the phase clocks as before.
pub fn open(cm: &Committed, claims: &[Claim], tr: &mut Transcript) -> Opening {
    let vb = std::env::var("HL_TIMING").map(|v| v == "1").unwrap_or(false);
    let (opening, t) = zkp_core::pcs::open_timed(cm, claims, tr);
    if vb {
        eprintln!(
            "[pcs::open] rows {} n {} claims {} groups {}: group_claims {:.4} | rhos {:.4} | fold {:.4} | absorb+idx {:.4} | columns {:.4} s",
            cm.rows, cm.params.cols(), t.claims, t.groups, t.group_claims, t.rhos, t.fold, t.absorb_idx, t.columns
        );
    }
    opening
}

/// Commit in ZK mode. `rng` supplies the pads and the salts.
pub fn commit_zk(params: &PcsParams, data: &[Fp], ntt: &NttTables, zk: &ZkOpts, rng: &mut ZkRng) -> CommittedZk {
    commit_zk_owned(params, data.to_vec(), ntt, zk, rng)
}

/// `commit_zk` taking the data by value (no host copy: the commitment keeps it).
pub fn commit_zk_owned(params: &PcsParams, data: Vec<Fp>, ntt: &NttTables, zk: &ZkOpts, rng: &mut ZkRng) -> CommittedZk {
    zkp_core::pcs::commit_zk_owned_with(&backend(), params, data, ntt, zk, rng)
}

/// Commit under the profile's keyed hash domains. The backend has a distinct
/// keyed offer; if CUDA declines, core uses the CPU oracle with the same
/// fresh pads, salts and receipt encoding.
pub fn commit_zk_owned_tagged(params: &PcsParams, data: Vec<Fp>, ntt: &NttTables, zk: &ZkOpts, rng: &mut ZkRng, tag: &zkp_core::hashtag::HashTag) -> CommittedZk {
    zkp_core::pcs::commit_zk_owned_with_tag(&backend(), params, data, ntt, zk, rng, tag)
}

/// [OPT-NEXT-2b] Fast hiding opening behind `HL_METAL_OPEN_SKIP_TABLES=1` or
/// composite `HL_METAL_OPEN_FAST=1` (both default OFF).
///
/// Gate: `crate::gpu::open_skip_tables_on()`. When that switch is off (the
/// default), on non-Metal builds, or on a `Store::Host` commitment, this
/// delegates straight to `zkp_core::pcs::open_zk` with zero behavioral change.
///
/// When `open_skip_tables_on()` is true on a Metal commitment
/// (`Store::Device(MetalCommit)`), `open_zk_fast_metal` computes the exact same
/// `OpeningZk` bytes and `Transcript` state as `zkp_core::pcs::open_zk` while:
/// 1. Grouping `claims` by borrowed column-weight `ZKeyRef` without computing
///    or allocating the verifier-only `2^log_cols` column-weight tables `cw`.
/// 2. Accumulating sparse `ZPart` row weights (`1..=128` rows per part) directly
///    into each group's `rho` without per-part dense `rows`-length allocations.
/// 3. Calling `MetalCommit::columns(&idx)`, which uses the row-outer tiled host
///    gather (`MetalCommit::columns_host_tiled`) when `HL_METAL_OPEN_HOST_GATHER=1`
///    (or composite `HL_METAL_OPEN_FAST=1`) is enabled, or `gather_columns_device`
///    otherwise. Note that because `HL_METAL_OPEN_HOST_GATHER=1` sits inside
///    `MetalCommit::columns` (`EncodedStore::columns` in `src/gpu/metal.rs`),
///    enabling it also serves unswapped `MetalCommit` gathers in `src/zk.rs`
///    and non-hiding `pcs::open`.
///
/// Note on `last_mask_sites()`: `open_zk_fast_metal` enforces the identical
/// `zkp_core::pcs::assert_mask_sites` invariants, **but does NOT update
/// `zkp_core::pcs`'s private thread-local `LAST_SITES`** (`last_mask_sites()`
/// after a fast opening returns whatever the previous core `open_zk` on that
/// thread recorded). Callers that read `zkp_core::pcs::last_mask_sites()` (e.g.
/// `src/zk.rs`) therefore keep calling `pcs::open_zk`.
pub fn open_zk_fast(cmz: &CommittedZk, claims: &[ZClaim], tr: &mut Transcript) -> OpeningZk {
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    {
        if crate::gpu::open_skip_tables_on() {
            if let zkp_core::pcs::Store::Device(dc) = &cmz.cm.store {
                return open_zk_fast_metal(cmz, dc, claims, tr);
            }
        }
    }
    zkp_core::pcs::open_zk(cmz, claims, tr)
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ZKeyRef<'a> {
    tail: &'a [crate::field::Fp2],
    c0: usize,
    len: usize,
}

/// Borrowed column-weight key + exact shape/bounds assertions matching
/// `zkp_core::pcs::zpart_weights`.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn zpart_key_and_check(p: &ZPart, rows: usize, log_cols: u32) -> ZKeyRef<'_> {
    let n = 1usize << log_cols;
    let ls = p.slice.log_size;
    if p.point.is_empty() {
        if ls >= log_cols {
            assert!(p.slice.offset % n == 0);
            let r0 = p.slice.offset / n;
            let n_rows = 1usize.checked_shl(ls - log_cols).expect("zk claim: slice row count overflow");
            assert!(
                r0.checked_add(n_rows).is_some_and(|end| end <= rows),
                "zk claim: slice rows {r0}..+{n_rows} out of bounds for {rows} rows"
            );
            ZKeyRef { tail: &[], c0: 0, len: n }
        } else {
            let r0 = p.slice.offset / n;
            let c0 = p.slice.offset % n;
            assert!(c0 + (1usize << ls) <= n);
            assert!(r0 < rows, "zk claim: slice row {r0} out of bounds for {rows} rows");
            ZKeyRef { tail: &[], c0, len: 1usize << ls }
        }
    } else {
        assert_eq!(p.point.len() as u32, ls, "zk claim: point arity != slice size");
        if ls >= log_cols {
            assert!(p.slice.offset % n == 0);
            let lr = (ls - log_cols) as usize;
            let r0 = p.slice.offset / n;
            let n_rows = 1usize.checked_shl(ls - log_cols).expect("zk claim: slice row count overflow");
            assert!(
                r0.checked_add(n_rows).is_some_and(|end| end <= rows),
                "zk claim: slice rows {r0}..+{n_rows} out of bounds for {rows} rows"
            );
            ZKeyRef { tail: &p.point[lr..], c0: 0, len: n }
        } else {
            let r0 = p.slice.offset / n;
            let c0 = p.slice.offset % n;
            assert!(c0 + (1usize << ls) <= n);
            assert!(r0 < rows, "zk claim: slice row {r0} out of bounds for {rows} rows");
            ZKeyRef { tail: &p.point[..], c0, len: 1usize << ls }
        }
    }
}

/// Accumulate `lam * rw(p)` directly into `rho` over only the rows `p` touches.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn add_zpart_to_rho(p: &ZPart, lam: crate::field::Fp2, log_cols: u32, rho: &mut [crate::field::Fp2]) {
    let scale = lam.mul(p.coef);
    if scale.is_zero() {
        return;
    }
    let n = 1usize << log_cols;
    let ls = p.slice.log_size;
    let r0 = p.slice.offset / n;
    if ls < log_cols {
        rho[r0] = rho[r0].add(scale);
    } else if p.point.is_empty() {
        let n_rows = 1usize << (ls - log_cols);
        for slot in &mut rho[r0..r0 + n_rows] {
            *slot = slot.add(scale);
        }
    } else {
        let lr = (ls - log_cols) as usize;
        if lr == 0 {
            rho[r0] = rho[r0].add(scale);
        } else {
            let eq_r = zkp_core::mle::eq_table_msb(&p.point[..lr]);
            for (slot, &e) in rho[r0..r0 + eq_r.len()].iter_mut().zip(eq_r.iter()) {
                if !e.is_zero() {
                    *slot = slot.add(scale.mul(e));
                }
            }
        }
    }
}

/// Fallback host pad fold when `MetalCommit::fold_rows_with_pads` declines
/// (e.g. `HL_METAL_DEVICE_FOLD=1` or `A8Form::M11`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn fold_pads_host(pads: &[Fp], rows: usize, q: usize, rhos: &[Vec<crate::field::Fp2>]) -> Vec<Vec<crate::field::Fp2>> {
    use crate::field::Fp2;
    use rayon::prelude::*;
    assert_eq!(pads.len(), rows * q);
    rhos.par_iter()
        .map(|rho| {
            let mut out = vec![Fp2::ZERO; q];
            if q == 0 {
                return out;
            }
            for (i, &r) in rho.iter().enumerate().take(rows) {
                if r.is_zero() {
                    continue;
                }
                let row = &pads[i * q..(i + 1) * q];
                for (o, &v) in out.iter_mut().zip(row.iter()) {
                    if !v.is_zero() {
                        *o = o.add(r.mul_base(v));
                    }
                }
            }
            out
        })
        .collect()
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn open_zk_fast_metal(
    cmz: &CommittedZk,
    dc: &crate::gpu::MetalCommit,
    claims: &[ZClaim],
    tr: &mut Transcript,
) -> OpeningZk {
    use crate::field::Fp2;
    use crate::merkle::Digest;

    crate::gpu::record_open_fast_call();

    let cm = &cmz.cm;
    let rows = cm.rows;
    let log_cols = cm.params.log_cols;
    let n = cm.params.cols();
    let q = cmz.zk.q_pad;

    let mut keys: Vec<ZKeyRef<'_>> = Vec::new();
    let mut groups: Vec<Vec<&ZClaim>> = Vec::new();
    for c in claims {
        assert!(!c.parts.is_empty());
        let key = zpart_key_and_check(&c.parts[0], rows, log_cols);
        for p in &c.parts[1..] {
            let key2 = zpart_key_and_check(p, rows, log_cols);
            assert!(key2 == key, "zk claim: parts with different column weights");
        }
        if let Some(gi) = keys.iter().position(|k| *k == key) {
            groups[gi].push(c);
        } else {
            keys.push(key);
            groups.push(vec![c]);
        }
    }

    let mut rhos: Vec<Vec<Fp2>> = Vec::with_capacity(groups.len() + 1);
    for members in &groups {
        let lambdas = tr.challenge_fp2_vec(members.len());
        let mut rho = vec![Fp2::ZERO; rows];
        for (c, &lam) in members.iter().zip(lambdas.iter()) {
            if lam.is_zero() {
                continue;
            }
            for p in &c.parts {
                add_zpart_to_rho(p, lam, log_cols, &mut rho);
            }
        }
        rhos.push(rho);
    }
    let prox_rho = tr.challenge_fp2_vec(rows);
    rhos.push(prox_rho);

    let _sites = zkp_core::pcs::assert_mask_sites(cmz, &rhos);

    let mut vecs = match dc.fold_rows_with_pads(&rhos, &cmz.pads, q) {
        Some(r) => {
            let v = r.expect("pcs: external store row-combination (with pads)");
            assert!(
                v.len() == rhos.len() && v.iter().all(|x| x.len() == n + q),
                "pcs: external store returned vectors of the wrong shape"
            );
            v
        }
        None => {
            // `MetalCommit::fold_batch()` is `usize::MAX`, so folding all `rhos` in a single
            // call matches `zkp_core::pcs::fold_rows_multi_zk`'s `rhos.chunks(dc.fold_batch())`.
            assert_eq!(
                <crate::gpu::MetalCommit as zkp_core::pcs::EncodedStore>::fold_batch(dc),
                usize::MAX,
                "pcs: open_zk_fast_metal assumes MetalCommit::fold_batch() == usize::MAX"
            );
            let msg = dc.fold_rows(&rhos).expect("pcs: external store row-combination");
            let padf = fold_pads_host(&cmz.pads, rows, q, &rhos);
            msg.into_iter()
                .zip(padf.into_iter())
                .map(|(mut m, p)| {
                    m.extend(p);
                    m
                })
                .collect()
        }
    };

    let prox_vec = vecs.pop().unwrap();
    for v in &vecs {
        tr.absorb_fp2(b"pcs-vec", v);
    }
    tr.absorb_fp2(b"pcs-prox", &prox_vec);
    let idx = tr.challenge_indices(cm.params.num_col_checks, cm.params.enc_cols());

    let cols = dc
        .columns(&idx)
        .expect("pcs: external store column gather");
    let columns: Vec<(usize, Vec<Fp>, [u8; 32], Vec<Digest>)> = idx
        .iter()
        .zip(cols.into_iter())
        .map(|(&j, col)| (j, col, cmz.salts[j], cm.tree.path(j)))
        .collect();

    OpeningZk { group_vecs: vecs, prox_vec, columns }
}

/// [UPERF3-ZA] Commit a DEVICE-resident data buffer in ZK mode (the H
/// commitment on the GPU path: the helper columns were computed on the
/// device; `host_data` holds the host-known rows — the masks, the table
/// helpers — at their offsets and zeros elsewhere). Draws the pads and the
/// salts in the same order as `commit_zk`, so the bytes match the CPU path.
#[cfg(feature = "gpu-cuda")]
pub fn commit_zk_device(params: &PcsParams, d_data: crate::gpu::Pooled, rows: usize, host_data: Vec<Fp>, ntt: &NttTables, zk: &ZkOpts, rng: &mut ZkRng) -> Result<CommittedZk, String> {
    use crate::merkle::{Digest, MerkleTree};
    use rayon::prelude::*;
    let n = params.cols();
    let nn = params.enc_cols();
    assert_eq!(host_data.len(), rows * n);
    let q = zk.q_pad;
    let pads = rng.fp_vec(rows * q);
    let salts: Vec<[u8; 32]> = (0..nn).map(|_| rng.bytes32()).collect();
    let pows = coset_powers(zk.coset, nn);
    let (dc, leaves) = crate::gpu::dev_commit_zk_from(params, d_data, rows, &pads, &pows, ntt)?;
    let salted: Vec<Digest> = leaves.par_iter().zip(salts.par_iter()).map(|(l, s)| salt_leaf(l, s)).collect();
    let tree = MerkleTree::build(salted);
    Ok(CommittedZk { cm: Committed { params: *params, rows, store: Store::Device(dc), tree }, zk: *zk, data: host_data, pads, salts, mask_rows: Vec::new(), prox_mask_row: None })
}
