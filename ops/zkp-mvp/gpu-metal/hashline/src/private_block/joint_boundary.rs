//! Source draft for J's installed, run-ordered classifier IO site adapter.
//! This module does not register a profile, commit a tree, or decode a proof.

use crate::{field::{Fp, Fp2, P}, ntt::NttTables, pcs::{Slice, ZPart}, transcript::Transcript};
use zk60_b6b_opening_dev::{Claim, EvalSite, Layout, LogicalPart, row_fold::{PadPolicy, native::{
    Code, Coins, JointProof, JointSource, JointTower, WideRowEncoder,
}}};

pub(super) const BLOCKS: usize = 26;
pub(super) const PLANES: usize = BLOCKS + 1;
pub(super) const SITES: usize = 2 * PLANES;
pub(super) const WIDTH_LOG: u32 = 19;
pub(super) const WIDTH: usize = 1 << WIDTH_LOG;
pub(super) const LOGICAL_ROWS: usize = PLANES + 1;
pub(super) const PHYSICAL_ROWS: usize = LOGICAL_ROWS + 2;
pub(super) const SOURCE_PADS: usize = 275;
pub(super) const SOURCE_CODE_LOG: u32 = 20;
pub(super) const FOLD_ROUNDS: usize = 5;
// Width log, code log, fresh pads and opened columns, respectively.
// The independent J profile, not the wire, supplies these domains and query counts.
// Pricing uses N = 2^code_log, K = width + pads, e = floor((N - K)/2),
// and miss = (1 - (e+1)/N)^queries. Charge two relations at J/W2/W3
// (folded data and U) and one BASE lambda-combined relation. Both BASE
// trees are authenticated, but they produce one combined codeword test.
pub(super) const DESTINATIONS: [[u32; 4]; 3] = [[14, 18, 120, 120], [10, 14, 120, 120], [11, 15, 120, 120]];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Stage { InC, Block(usize), OutC }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Lane { In, Out }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Site(usize);

impl Stage {
    pub(super) fn site(self, lane: Lane) -> Result<Site, &'static str> {
        match (self, lane) {
            (Self::InC, Lane::Out) => Ok(Site(0)),
            (Self::Block(k), Lane::In) if k < BLOCKS => Ok(Site(2 * k + 1)),
            (Self::Block(k), Lane::Out) if k < BLOCKS => Ok(Site(2 * (k + 1))),
            (Self::OutC, Lane::In) => Ok(Site(SITES - 1)),
            _ => Err("joint boundary: terminal not in the stage's site schedule"),
        }
    }
}

impl Site {
    pub(super) fn ordinal(self) -> usize { self.0 }
    pub(super) fn row(self) -> usize { self.0 / 2 }
    pub(super) fn within_mask_row(self) -> [usize; 2] { [2 * self.0, 2 * self.0 + 1] }
}

fn layout() -> Result<Layout, String> {
    let layout = Layout::new(WIDTH_LOG, PLANES * WIDTH, SITES).map_err(adapter)?;
    if layout.rows() != LOGICAL_ROWS { return Err("joint boundary: incorrect compact mask row".into()); }
    Ok(layout)
}

fn adapter(err: impl std::fmt::Debug) -> String { format!("joint boundary claim adapter: {err:?}") }
fn canonical(x: Fp2) -> bool { x.c0.0 < P && x.c1.0 < P }

/// A serialized root cannot choose the placement of a plane, pair or U word.
/// Invoke once in the new run's segment-0 prefix, before any IN-C draw.
fn bind_root(tr: &mut Transcript, context: &[u8; 32], scale: i32, root: &[u8; 32]) -> Result<(), String> {
    if tr.fs_key().is_none() { return Err("joint boundary: run transcript must already be profile-keyed".into()); }
    let mut h = blake3::Hasher::new();
    h.update(b"zk60-joint-classifier-boundary-layout-draft/1");
    h.update(context);
    h.update(&scale.to_le_bytes());
    for num in [BLOCKS, PLANES, SITES, WIDTH_LOG as usize, LOGICAL_ROWS, PHYSICAL_ROWS,
                SOURCE_PADS, SOURCE_CODE_LOG as usize, FOLD_ROUNDS] {
        h.update(&(num as u64).to_le_bytes());
    }
    for geometry in DESTINATIONS {
        for num in geometry { h.update(&num.to_le_bytes()); }
    }
    for ord in 0..SITES {
        let site = Site(ord);
        let pair = site.within_mask_row();
        for num in [ord, site.row(), ord % 2, pair[0], pair[1]] {
            h.update(&(num as u64).to_le_bytes());
        }
    }
    tr.absorb(b"joint-boundary-statement", h.finalize().as_bytes());
    tr.absorb(b"joint-boundary-root", root);
    Ok(())
}

/// Prover-only pair custody. No `Clone`, inspection accessor, or public
/// constructor from two existing pairs. Commitment packing is private to
/// preparation and each proving terminal can read only its own assigned pair.
struct PairOwner {
    pairs: [[Fp; 2]; SITES],
    next: usize,
}

struct StageHandle<'a> {
    owner: &'a mut PairOwner,
    stage: Stage,
}

impl PairOwner {
    /// All planes must already have been sealed in the authenticated run
    /// order. The `fresh` supplier is the caller's private native randomness
    /// stream. Every pair cell and every unused mask-row cell gets its own draw.
    fn prepare(planes: &[&[i16]], mut fresh: impl FnMut() -> Fp) -> Result<(Vec<Fp>, Self), String> {
        if planes.len() != PLANES || planes.iter().any(|plane| plane.len() != WIDTH) {
            return Err("joint boundary: wrong sealed plane shape".into());
        }
        let mut words = Vec::new();
        words.try_reserve_exact(LOGICAL_ROWS * WIDTH).map_err(|_| "joint boundary: plane allocation")?;
        for plane in planes {
            words.extend(plane.iter().map(|&x| {
                let word = Fp::new(x.unsigned_abs() as u64);
                if x < 0 { word.neg() } else { word }
            }));
        }
        let pairs = std::array::from_fn(|_| [fresh(), fresh()]);
        let words = layout()?.pack_owned(words, &pairs, fresh).map_err(adapter)?;
        Ok((words, Self { pairs, next: 0 }))
    }

    fn for_stage(&mut self, stage: Stage) -> StageHandle<'_> {
        StageHandle { owner: self, stage }
    }

    /// Must be consumed by the owner of the final J opening.
    fn finish(self) -> Result<(), &'static str> {
        if self.next == SITES { Ok(()) } else { Err("joint boundary: unconsumed prover pairs") }
    }
}

impl StageHandle<'_> {
    fn take(&mut self, lane: Lane) -> Result<Fp2, &'static str> {
        let site = self.stage.site(lane)?;
        if site.ordinal() != self.owner.next {
            return Err("joint boundary: repeated, skipped, or reordered prover pair");
        }
        let [re, im] = std::mem::replace(&mut self.owner.pairs[site.ordinal()], [Fp::ZERO; 2]);
        self.owner.next += 1;
        Ok(Fp2::new(re, im))
    }
}

/// Only the caller's verifier-derived stage may supply this capability to a
/// slot. Proof bytes never carry it, pick an ordinal or see the pair.
pub(super) struct StageIo<'a, 'pairs> {
    stage: Stage,
    pairs: Option<StageHandle<'pairs>>,
    claims: &'a mut ClaimCensus,
}

impl<'a, 'pairs> StageIo<'a, 'pairs> {
    fn prover(pairs: StageHandle<'pairs>, claims: &'a mut ClaimCensus) -> Self {
        Self { stage: pairs.stage, pairs: Some(pairs), claims }
    }

    fn verifier(stage: Stage, claims: &'a mut ClaimCensus) -> Self {
        Self { stage, pairs: None, claims }
    }

    pub(super) fn stage(&self) -> Stage { self.stage }
    pub(super) fn is_prover(&self) -> bool { self.pairs.is_some() }

    pub(super) fn take(&mut self, lane: Lane) -> Result<Fp2, String> {
        Ok(self.pairs.as_mut().ok_or("joint boundary: verifier does not read masks")?.take(lane)?)
    }

    pub(super) fn record(&mut self, lane: Lane, slices: &[(usize, Fp2)], log: usize,
                         point: Vec<Fp2>, cd: Fp2, cm: Fp2, value: Fp2) -> Result<(), String> {
        let &[(offset, coefficient)] = slices else { return Err("joint boundary: terminal must claim one data plane".into()); };
        let log_size = u32::try_from(log).map_err(|_| "joint boundary: terminal cube log")?;
        let data = ZPart { slice: Slice { offset, log_size }, coef: coefficient.mul(cd), point };
        Ok(self.claims.push(self.stage, lane, data, cm, value)?)
    }
}

pub(super) fn io_lane(cm: super::argument::Cm) -> Option<Lane> {
    use super::argument::Cm;
    match cm { Cm::In => Some(Lane::In), Cm::Out => Some(Lane::Out), _ => None }
}

struct SiteClaim {
    site: Site,
    data: ZPart,
    mask: Fp2,
    value: Fp2,
}

/// This accumulator is independent of the prover handle. Only the stage
/// verifier's own IO slot and terminal construction may insert into it.
struct ClaimCensus {
    records: [Option<SiteClaim>; SITES],
    next: usize,
}

impl ClaimCensus {
    fn new() -> Self {
        Self { records: std::array::from_fn(|_| None), next: 0 }
    }

    /// `data` is the original IO terminal's unswapped data part, before
    /// converting its flat offset to J. `mask` is the terminal's actual cm,
    /// not a new draw. A short IO cube must fit wholly and align within the
    /// owned plane. The point includes every fixed and variable coordinate.
    fn push(&mut self, stage: Stage, lane: Lane, data: ZPart, mask: Fp2, value: Fp2) -> Result<(), &'static str> {
        let site = stage.site(lane)?;
        let span = 1usize.checked_shl(data.slice.log_size).filter(|&n| n <= WIDTH)
            .ok_or("joint boundary: wrong IO data span")?;
        let column = data.slice.offset;
        if site.ordinal() != self.next || !column.is_multiple_of(span) || column > WIDTH - span
            || data.point.len() != data.slice.log_size as usize || !canonical(mask) || mask.is_zero()
            || !canonical(data.coef) || !canonical(value) || !data.point.iter().copied().all(canonical) {
            return Err("joint boundary: invalid or out-of-order verifier-derived site claim");
        }
        self.records[self.next] = Some(SiteClaim { site, data, mask, value });
        self.next += 1;
        Ok(())
    }

    /// The shared layout adapter adds only the assigned pair, using cm and
    /// u*cm in the declared extension basis. No raw secret pair enters here.
    fn into_wide(self) -> Result<Vec<(Claim, Fp2)>, String> {
        if self.next != SITES { return Err("joint boundary: incomplete verifier claim census".into()); }
        let records = self.records.into_iter().collect::<Option<Vec<_>>>()
            .ok_or("joint boundary: missing verifier claim")?;
        let parts: Vec<_> = records.iter().map(|c| [LogicalPart {
            offset: c.site.row() * WIDTH + c.data.slice.offset,
            log: c.data.slice.log_size,
            coefficient: c.data.coef,
            point: Some(&c.data.point),
        }]).collect();
        let sites: Vec<_> = records.iter().zip(&parts).map(|(c, p)| EvalSite {
            ordinal: c.site.ordinal(), parts: p, mask_coefficient: c.mask,
        }).collect();
        let claims = layout()?.eval_claims(&sites).map_err(adapter)?;
        Ok(claims.into_iter().zip(records.into_iter().map(|c| c.value)).collect())
    }
}

pub(super) fn installed_tower() -> Result<JointTower, String> {
    let [w2, w3, w4] = DESTINATIONS.map(|[width_log, code_log, pads, checks]| Code {
        width: 1 << width_log, code_log,
        policy: PadPolicy { words_per_row: pads as usize, sample_count: checks as usize },
    });
    let tower = JointTower::new(layout()?, PadPolicy { words_per_row: SOURCE_PADS, sample_count: SOURCE_PADS },
                                SOURCE_CODE_LOG, w2, w3, w4).map_err(adapter)?;
    let wire = tower.wire_shapes();
    if wire.source.physical_lanes() != PHYSICAL_ROWS || wire.fold_rounds != [FOLD_ROUNDS, 6, 5] {
        return Err("joint boundary: installed fold shape mismatch".into());
    }
    Ok(tower)
}

/// The state that exists after sealing, before the first IN-C challenge.
/// There is deliberately no way to create a stage capability from it.
pub(super) struct UnboundProver {
    tower: JointTower,
    source: JointSource,
    pairs: PairOwner,
}

impl UnboundProver {
    /// Use the installed runtime's CPU/Metal policy for J's source rows.
    /// The caller owns the frozen sealing-pass planes, in boundary order.
    pub(super) fn prepare_runtime(planes: &[&[i16]], ntt: &NttTables) -> Result<Self, String> {
        let encoder = super::block_compact::joint_row_encoder()?;
        Self::prepare(planes, ntt, &encoder)
    }

    pub(super) fn prepare(planes: &[&[i16]], ntt: &NttTables, encoder: &dyn WideRowEncoder) -> Result<Self, String> {
        let tower = installed_tower()?;
        let mut coins = Coins::from_os().map_err(adapter)?;
        let (message, pairs) = PairOwner::prepare(planes, || coins.base())?;
        let source = tower.commit_owned(message, ntt, &mut coins, encoder).map_err(adapter)?;
        Ok(Self { tower, source, pairs })
    }

    /// Invoke in segment 0 immediately after its header. The returned
    /// digest is the same one that is absorbed and then written to wire.
    pub(super) fn begin(self, tr: &mut Transcript, context: &[u8; 32], scale: i32) -> Result<([u8; 32], ProverRun), String> {
        let root = self.source.root();
        bind_root(tr, context, scale, &root)?;
        Ok((root, ProverRun { tower: self.tower, source: self.source, pairs: self.pairs, claims: ClaimCensus::new() }))
    }
}

pub(super) struct ProverRun {
    tower: JointTower,
    source: JointSource,
    pairs: PairOwner,
    claims: ClaimCensus,
}

impl ProverRun {
    pub(super) fn stage(&mut self, stage: Stage) -> StageIo<'_, '_> {
        StageIo::prover(self.pairs.for_stage(stage), &mut self.claims)
    }

    pub(super) fn finish(self, tr: &mut Transcript, ntt: &NttTables) -> Result<JointProof, String> {
        self.pairs.finish()?;
        let sites = self.claims.into_wide()?;
        let mut coins = Coins::from_os().map_err(adapter)?;
        let encoder = super::block_compact::joint_row_encoder()?;
        self.tower.prove_attached_with_w2_encoder(self.source, &sites, tr, ntt, &mut coins, Some(&encoder)).map_err(adapter)
    }
}

pub(super) struct VerifierRun {
    tower: JointTower,
    root: [u8; 32],
    claims: ClaimCensus,
}

impl VerifierRun {
    pub(super) fn begin(root: [u8; 32], tr: &mut Transcript, context: &[u8; 32], scale: i32) -> Result<Self, String> {
        let tower = installed_tower()?;
        bind_root(tr, context, scale, &root)?;
        Ok(Self { tower, root, claims: ClaimCensus::new() })
    }

    pub(super) fn stage(&mut self, stage: Stage) -> StageIo<'_, 'static> {
        StageIo::verifier(stage, &mut self.claims)
    }

    pub(super) fn finish(self, tr: &mut Transcript, ntt: &NttTables, proof: &JointProof) -> Result<(), String> {
        let sites = self.claims.into_wide()?;
        self.tower.verify_attached(self.root, &sites, tr, proof, ntt).map_err(adapter)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verifier_owned_geometry_prices_both_base_paths_and_all_lanes() {
        let tower = installed_tower().unwrap();
        let wire = tower.wire_shapes();
        assert_eq!(wire.source.logical_rows(), 28);
        assert_eq!(wire.source.physical_lanes(), 30);
        assert_eq!((wire.w2.logical_rows(), wire.w3.logical_rows(), wire.w4.logical_rows()), (33, 17, 1));
        assert_eq!([wire.source.depth(), wire.w2.depth(), wire.w3.depth(), wire.w4.depth()], [20, 18, 14, 15]);
        assert_eq!([wire.source.checks(), wire.w2.checks(), wire.w3.checks(), wire.w4.checks()], [275, 120, 120, 120]);
        assert_eq!(tower.ordinary_payload_bytes() + 32, 648_424);
        let codec = astra_column_multiproof::wide::JointWire::new(&tower).unwrap();
        assert_eq!(codec.encoded_len() + 32, 648_432);
    }

    #[test]
    fn scheduled_roles_cover_every_plane_and_pair_once() {
        let ordered = std::iter::once(Stage::InC.site(Lane::Out).unwrap())
            .chain((0..BLOCKS).flat_map(|k| [Stage::Block(k).site(Lane::In).unwrap(), Stage::Block(k).site(Lane::Out).unwrap()]))
            .chain(std::iter::once(Stage::OutC.site(Lane::In).unwrap()));
        for (i, site) in ordered.enumerate() {
            assert_eq!(site.ordinal(), i);
            assert_eq!(site.row(), i / 2);
            assert_eq!(layout().unwrap().mask_pair(i).unwrap(), [PLANES * WIDTH + 2 * i, PLANES * WIDTH + 2 * i + 1]);
        }
        assert!(Stage::InC.site(Lane::In).is_err());
        assert!(Stage::OutC.site(Lane::Out).is_err());
        assert!(Stage::Block(BLOCKS).site(Lane::In).is_err());
    }

    #[test]
    fn pair_handles_do_not_reread_or_jump_the_schedule() {
        let mut owner = PairOwner { pairs: [[Fp::ONE, Fp::new(2)]; SITES], next: 0 };
        assert!(owner.for_stage(Stage::Block(0)).take(Lane::In).is_err());
        let mut handle = owner.for_stage(Stage::InC);
        assert!(handle.take(Lane::In).is_err());
        assert_eq!(handle.take(Lane::Out).unwrap(), Fp2::new(Fp::ONE, Fp::new(2)));
        assert!(handle.take(Lane::Out).is_err());
        for block in 0..BLOCKS {
            let mut stage = owner.for_stage(Stage::Block(block));
            assert!(stage.take(Lane::Out).is_err());
            stage.take(Lane::In).unwrap();
            stage.take(Lane::Out).unwrap();
        }
        owner.for_stage(Stage::OutC).take(Lane::In).unwrap();
        owner.finish().unwrap();
    }

    #[test]
    fn verifier_census_uses_original_coefficient_and_refuses_missing_or_reordered_sites() {
        let data = ZPart { slice: Slice { offset: 1, log_size: 0 }, coef: Fp2::ONE, point: vec![] };
        let mut census = ClaimCensus::new();
        assert!(ClaimCensus::new().into_wide().is_err());
        assert!(census.push(Stage::Block(0), Lane::In, data.clone(), Fp2::ONE, Fp2::ZERO).is_err());
        assert!(census.push(Stage::InC, Lane::Out, data.clone(), Fp2::ZERO, Fp2::ZERO).is_err());
        let mask = Fp2::new(Fp::new(3), Fp::new(4));
        census.push(Stage::InC, Lane::Out, data.clone(), mask, Fp2::ZERO).unwrap();
        assert!(census.push(Stage::InC, Lane::Out, data.clone(), mask, Fp2::ZERO).is_err());
        for block in 0..BLOCKS {
            census.push(Stage::Block(block), Lane::In, data.clone(), mask, Fp2::ZERO).unwrap();
            census.push(Stage::Block(block), Lane::Out, data.clone(), mask, Fp2::ZERO).unwrap();
        }
        census.push(Stage::OutC, Lane::In, data, mask, Fp2::ONE).unwrap();
        let wide = census.into_wide().unwrap();
        assert_eq!(wide.len(), SITES);
        assert!(wide.iter().all(|c| c.0.terms() == 3));
        assert_eq!(wide[SITES - 1].1, Fp2::ONE);
    }
}
