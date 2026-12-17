//! Source draft for J's installed, run-ordered classifier IO site adapter.
//! This module does not register a profile, commit a tree, or decode a proof.

use crate::{field::{Fp, Fp2, P}, ntt::NttTables, pcs::{Slice, ZClaim, ZPart}, transcript::Transcript};
use std::fmt::Write as _;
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

pub(super) const LLAMA_8B_BLOCKS: usize = 32;
pub(super) const LLAMA_8B_PLANES: usize = LLAMA_8B_BLOCKS - 1;
pub(super) const LLAMA_8B_SITES: usize = 2 * LLAMA_8B_PLANES;
pub(super) const LLAMA_8B_LOGICAL_ROWS: usize = LLAMA_8B_PLANES + 1;
pub(super) const LLAMA_8B_PHYSICAL_ROWS: usize = LLAMA_8B_LOGICAL_ROWS + 2;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct JointConfig {
    pub domain: &'static [u8],
    pub blocks: usize,
    pub planes: usize,
    pub sites: usize,
    pub width_log: u32,
    pub logical_rows: usize,
    pub physical_rows: usize,
    pub source_pads: usize,
    pub source_code_log: u32,
    pub fold_rounds: usize,
    pub destinations: [[u32; 4]; 3],
    pub has_endpoint_stages: bool,
    pub leaf_rule: zkp_core::hashtag::LeafRule,
}

impl JointConfig {
    pub(crate) const SHIELD_3B: Self = Self {
        domain: b"zk60-joint-classifier-boundary-layout-draft/1",
        blocks: BLOCKS,
        planes: PLANES,
        sites: SITES,
        width_log: WIDTH_LOG,
        logical_rows: LOGICAL_ROWS,
        physical_rows: PHYSICAL_ROWS,
        source_pads: SOURCE_PADS,
        source_code_log: SOURCE_CODE_LOG,
        fold_rounds: FOLD_ROUNDS,
        destinations: DESTINATIONS,
        has_endpoint_stages: true,
        leaf_rule: zkp_core::hashtag::LeafRule::TwoStep,
    };

    pub(super) const LLAMA_8B_J31: Self = Self {
        domain: b"zk60-joint-8b-d55-internal-boundary-layout-dev/1",
        blocks: LLAMA_8B_BLOCKS,
        planes: LLAMA_8B_PLANES,
        sites: LLAMA_8B_SITES,
        width_log: WIDTH_LOG,
        logical_rows: LLAMA_8B_LOGICAL_ROWS,
        physical_rows: LLAMA_8B_PHYSICAL_ROWS,
        source_pads: SOURCE_PADS,
        source_code_log: SOURCE_CODE_LOG,
        fold_rounds: FOLD_ROUNDS,
        destinations: DESTINATIONS,
        has_endpoint_stages: false,
        leaf_rule: zkp_core::hashtag::LeafRule::TwoStep,
    };

    pub(crate) const fn with_leaf_rule(mut self, leaf_rule: zkp_core::hashtag::LeafRule) -> Self {
        self.leaf_rule = leaf_rule;
        self
    }

    pub(super) const fn width(self) -> usize { 1usize << self.width_log }

    pub(super) fn site_opt(self, stage: Stage, lane: Lane) -> Option<Site> {
        if self.has_endpoint_stages {
            match (stage, lane) {
                (Stage::InC, Lane::Out) => Some(Site(0)),
                (Stage::Block(k), Lane::In) if k < self.blocks => Some(Site(2 * k + 1)),
                (Stage::Block(k), Lane::Out) if k < self.blocks => Some(Site(2 * (k + 1))),
                (Stage::OutC, Lane::In) => Some(Site(self.sites - 1)),
                _ => None,
            }
        } else {
            match (stage, lane) {
                (Stage::Block(k), Lane::In) if k >= 1 && k < self.blocks => Some(Site(2 * k - 1)),
                (Stage::Block(k), Lane::Out) if k + 1 < self.blocks => Some(Site(2 * k)),
                _ => None,
            }
        }
    }

    pub(super) fn site(self, stage: Stage, lane: Lane) -> Result<Site, &'static str> {
        self.site_opt(stage, lane)
            .ok_or("joint boundary: terminal not in the stage's site schedule")
    }

    fn layout(self) -> Result<Layout, String> {
        let layout = Layout::new(self.width_log, self.planes * self.width(), self.sites).map_err(adapter)?;
        if layout.rows() != self.logical_rows {
            return Err("joint boundary: incorrect compact mask row".into());
        }
        Ok(layout)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Stage { InC, Block(usize), OutC }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Lane { In, Out }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Site(usize);

impl Stage {
    pub(super) fn site(self, lane: Lane) -> Result<Site, &'static str> {
        JointConfig::SHIELD_3B.site(self, lane)
    }
}

impl Site {
    pub(super) fn ordinal(self) -> usize { self.0 }
    pub(super) fn row(self) -> usize { self.0 / 2 }
    pub(super) fn within_mask_row(self) -> [usize; 2] { [2 * self.0, 2 * self.0 + 1] }
}

#[cfg(test)]
fn layout() -> Result<Layout, String> {
    JointConfig::SHIELD_3B.layout()
}

fn adapter(err: impl std::fmt::Debug) -> String { format!("joint boundary claim adapter: {err:?}") }
fn canonical(x: Fp2) -> bool { x.c0.0 < P && x.c1.0 < P }

/// Layout-binding statement digest hashed into `joint-boundary-statement`.
pub(crate) fn statement_digest(config: JointConfig, context: &[u8; 32], scale: i32) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(config.domain);
    h.update(context);
    h.update(&scale.to_le_bytes());
    for num in [config.blocks, config.planes, config.sites, config.width_log as usize, config.logical_rows,
                config.physical_rows, config.source_pads, config.source_code_log as usize, config.fold_rounds] {
        h.update(&(num as u64).to_le_bytes());
    }
    for geometry in config.destinations {
        for num in geometry { h.update(&num.to_le_bytes()); }
    }
    for ord in 0..config.sites {
        let site = Site(ord);
        let pair = site.within_mask_row();
        for num in [ord, site.row(), ord % 2, pair[0], pair[1]] {
            h.update(&(num as u64).to_le_bytes());
        }
    }
    *h.finalize().as_bytes()
}

/// A serialized root cannot choose the placement of a plane, pair or U word.
/// Invoke once before any stage/fork challenge is drawn.
fn bind_root(config: JointConfig, tr: &mut Transcript, context: &[u8; 32], scale: i32, root: &[u8; 32]) -> Result<(), String> {
    if tr.fs_key().is_none() { return Err("joint boundary: run transcript must already be profile-keyed".into()); }
    let digest = statement_digest(config, context, scale);
    tr.absorb(b"joint-boundary-statement", &digest);
    tr.absorb(b"joint-boundary-root", root);
    Ok(())
}

/// Prover-only pair custody. No `Clone`, inspection accessor, or public
/// constructor from two existing pairs. Commitment packing is private to
/// preparation and each proving terminal can read only its own assigned pair.
struct PairOwner {
    config: JointConfig,
    pairs: Vec<[Fp; 2]>,
    next: usize,
}

struct StageHandle<'a> {
    owner: &'a mut PairOwner,
    stage: Stage,
}

/// Single-use prover pair custody for one concurrent D55 fork block.
/// Neither `Clone` nor `Copy`; each assigned pair is zeroed on consumption.
pub(super) struct ForkBlockPairs {
    config: JointConfig,
    block: usize,
    in_pair: Option<[Fp; 2]>,
    out_pair: Option<[Fp; 2]>,
}

impl ForkBlockPairs {
    fn take(&mut self, lane: Lane) -> Result<Fp2, &'static str> {
        let _ = self.config.site(Stage::Block(self.block), lane)?;
        let slot = match lane {
            Lane::In => &mut self.in_pair,
            Lane::Out => &mut self.out_pair,
        };
        let [re, im] = slot.take().ok_or("joint boundary: repeated or missing fork prover pair")?;
        Ok(Fp2::new(re, im))
    }

    fn finish(self) -> Result<(), &'static str> {
        if self.in_pair.is_none() && self.out_pair.is_none() {
            Ok(())
        } else {
            Err("joint boundary: unconsumed fork prover pair")
        }
    }
}

impl PairOwner {
    /// All planes must already have been sealed in the authenticated run
    /// order. The `fresh` supplier is the caller's private native randomness
    /// stream. Every pair cell and every unused mask-row cell gets its own draw.
    fn prepare(config: JointConfig, planes: &[&[i16]], mut fresh: impl FnMut() -> Fp) -> Result<(Vec<Fp>, Self), String> {
        let width = config.width();
        if planes.len() != config.planes || planes.iter().any(|plane| plane.len() != width) {
            return Err("joint boundary: wrong sealed plane shape".into());
        }
        let mut words = Vec::new();
        words.try_reserve_exact(config.logical_rows * width).map_err(|_| "joint boundary: plane allocation")?;
        for plane in planes {
            words.extend(plane.iter().map(|&x| {
                let word = Fp::new(x.unsigned_abs() as u64);
                if x < 0 { word.neg() } else { word }
            }));
        }
        let pairs: Vec<[Fp; 2]> = (0..config.sites).map(|_| [fresh(), fresh()]).collect();
        let words = config.layout()?.pack_owned(words, &pairs, fresh).map_err(adapter)?;
        Ok((words, Self { config, pairs, next: 0 }))
    }

    fn for_stage(&mut self, stage: Stage) -> StageHandle<'_> {
        StageHandle { owner: self, stage }
    }

    /// Consume the whole owner and split into per-block single-use pair custody
    /// for concurrent D55 forks. Only valid for internal-boundary configs (`!has_endpoint_stages`).
    fn into_fork_blocks(mut self) -> Result<Vec<ForkBlockPairs>, &'static str> {
        if self.config.has_endpoint_stages || self.next != 0 || self.pairs.len() != self.config.sites {
            return Err("joint boundary: fork pair split requires a fresh internal-boundary config");
        }
        let mut out = Vec::with_capacity(self.config.blocks);
        let mut used = 0usize;
        for block in 0..self.config.blocks {
            let in_pair = self.config.site_opt(Stage::Block(block), Lane::In).map(|site| {
                used += 1;
                std::mem::replace(&mut self.pairs[site.ordinal()], [Fp::ZERO; 2])
            });
            let out_pair = self.config.site_opt(Stage::Block(block), Lane::Out).map(|site| {
                used += 1;
                std::mem::replace(&mut self.pairs[site.ordinal()], [Fp::ZERO; 2])
            });
            out.push(ForkBlockPairs { config: self.config, block, in_pair, out_pair });
        }
        if used != self.config.sites {
            return Err("joint boundary: fork pair split did not cover every site");
        }
        Ok(out)
    }

    /// Must be consumed by the owner of the final J opening.
    fn finish(self) -> Result<(), &'static str> {
        if self.next == self.config.sites { Ok(()) } else { Err("joint boundary: unconsumed prover pairs") }
    }
}

impl StageHandle<'_> {
    fn take(&mut self, lane: Lane) -> Result<Fp2, &'static str> {
        let site = self.owner.config.site(self.stage, lane)?;
        if site.ordinal() != self.owner.next {
            return Err("joint boundary: repeated, skipped, or reordered prover pair");
        }
        let [re, im] = std::mem::replace(&mut self.owner.pairs[site.ordinal()], [Fp::ZERO; 2]);
        self.owner.next += 1;
        Ok(Fp2::new(re, im))
    }
}

enum StageIoMode<'a, 'pairs> {
    Sequential {
        pairs: Option<StageHandle<'pairs>>,
        claims: &'a mut ClaimCensus,
    },
    Fork {
        pairs: Option<ForkBlockPairs>,
        in_claim: Option<SiteClaim>,
        out_claim: Option<SiteClaim>,
    },
}

/// Only the caller's verifier-derived stage may supply this capability to a
/// slot. Proof bytes never carry it, pick an ordinal or see the pair.
pub(super) struct StageIo<'a, 'pairs> {
    config: JointConfig,
    stage: Stage,
    mode: StageIoMode<'a, 'pairs>,
}

/// Verifier-derived (or prover-derived) J site claims for one D55 fork block.
#[derive(Clone)]
pub(super) struct ForkJointClaims {
    config: JointConfig,
    block: usize,
    in_claim: Option<SiteClaim>,
    out_claim: Option<SiteClaim>,
}

impl ForkJointClaims {
    /// Deterministic public representation of one lane's J site claim for the
    /// D55 join transcript (`pb-join-in-claims` / `pb-join-out-claims`).
    pub(super) fn join_zclaims(&self, lane: Lane) -> Vec<ZClaim> {
        let claim = match lane {
            Lane::In => self.in_claim.as_ref(),
            Lane::Out => self.out_claim.as_ref(),
        };
        match claim {
            Some(c) => vec![ZClaim {
                parts: vec![
                    c.data.clone(),
                    ZPart { slice: Slice { offset: c.site.ordinal(), log_size: 0 }, coef: c.mask, point: Vec::new() },
                ],
                value: c.value,
            }],
            None => Vec::new(),
        }
    }

    fn push_into(self, census: &mut ClaimCensus) -> Result<(), &'static str> {
        let stage = Stage::Block(self.block);
        let expect_in = self.config.site_opt(stage, Lane::In).is_some();
        let expect_out = self.config.site_opt(stage, Lane::Out).is_some();
        if self.in_claim.is_some() != expect_in || self.out_claim.is_some() != expect_out {
            return Err("joint boundary: fork claims disagree with block site schedule");
        }
        if let Some(c) = self.in_claim {
            census.push_site_claim(stage, Lane::In, c)?;
        }
        if let Some(c) = self.out_claim {
            census.push_site_claim(stage, Lane::Out, c)?;
        }
        Ok(())
    }

    /// Test-only helper for Gate (3): move the recorded site claim's ordinal or data offset.
    #[cfg(test)]
    pub(super) fn tamper_move_site_offset(&mut self, lane: Lane, new_offset: usize) -> Result<(), &'static str> {
        let slot = match lane {
            Lane::In => self.in_claim.as_mut(),
            Lane::Out => self.out_claim.as_mut(),
        };
        let c = slot.ok_or("joint boundary: no site claim on requested lane")?;
        c.data.slice.offset = new_offset;
        Ok(())
    }

    /// Test-only helper for Gate (3): move a site claim to a different site ordinal.
    #[cfg(test)]
    pub(super) fn tamper_swap_out_with_in(&mut self, other: &mut Self) -> Result<(), &'static str> {
        let a = self.out_claim.as_mut().ok_or("missing out_claim")?;
        let b = other.in_claim.as_mut().ok_or("missing in_claim")?;
        std::mem::swap(&mut a.data, &mut b.data);
        std::mem::swap(&mut a.mask, &mut b.mask);
        std::mem::swap(&mut a.value, &mut b.value);
        Ok(())
    }
}

impl<'a, 'pairs> StageIo<'a, 'pairs> {
    fn prover(pairs: StageHandle<'pairs>, claims: &'a mut ClaimCensus) -> Self {
        let config = pairs.owner.config;
        let stage = pairs.stage;
        Self { config, stage, mode: StageIoMode::Sequential { pairs: Some(pairs), claims } }
    }

    fn verifier(stage: Stage, claims: &'a mut ClaimCensus) -> Self {
        let config = claims.config;
        Self { config, stage, mode: StageIoMode::Sequential { pairs: None, claims } }
    }

    pub(super) fn fork_prover(config: JointConfig, block: usize, pairs: ForkBlockPairs) -> Result<Self, &'static str> {
        if pairs.config != config || pairs.block != block {
            return Err("joint boundary: fork pair custody belongs to another block");
        }
        Ok(Self {
            config,
            stage: Stage::Block(block),
            mode: StageIoMode::Fork { pairs: Some(pairs), in_claim: None, out_claim: None },
        })
    }

    pub(super) fn fork_verifier(config: JointConfig, block: usize) -> Self {
        Self {
            config,
            stage: Stage::Block(block),
            mode: StageIoMode::Fork { pairs: None, in_claim: None, out_claim: None },
        }
    }

    pub(super) fn stage(&self) -> Stage { self.stage }
    pub(super) fn width(&self) -> usize { self.config.width() }
    pub(super) fn handles(&self, lane: Lane) -> bool { self.config.site_opt(self.stage, lane).is_some() }

    pub(super) fn is_prover(&self) -> bool {
        match &self.mode {
            StageIoMode::Sequential { pairs, .. } => pairs.is_some(),
            StageIoMode::Fork { pairs, .. } => pairs.is_some(),
        }
    }

    pub(super) fn take(&mut self, lane: Lane) -> Result<Fp2, String> {
        match &mut self.mode {
            StageIoMode::Sequential { pairs, .. } => {
                Ok(pairs.as_mut().ok_or("joint boundary: verifier does not read masks")?.take(lane)?)
            }
            StageIoMode::Fork { pairs, .. } => {
                Ok(pairs.as_mut().ok_or("joint boundary: verifier does not read masks")?.take(lane)?)
            }
        }
    }

    pub(super) fn record(&mut self, lane: Lane, slices: &[(usize, Fp2)], log: usize,
                         point: Vec<Fp2>, cd: Fp2, cm: Fp2, value: Fp2) -> Result<(), String> {
        let &[(offset, coefficient)] = slices else { return Err("joint boundary: terminal must claim one data plane".into()); };
        let log_size = u32::try_from(log).map_err(|_| "joint boundary: terminal cube log")?;
        let data = ZPart { slice: Slice { offset, log_size }, coef: coefficient.mul(cd), point };
        match &mut self.mode {
            StageIoMode::Sequential { claims, .. } => Ok(claims.push(self.stage, lane, data, cm, value)?),
            StageIoMode::Fork { in_claim, out_claim, .. } => {
                let sc = validate_site_claim(self.config, self.stage, lane, data, cm, value)?;
                let slot = match lane {
                    Lane::In => in_claim,
                    Lane::Out => out_claim,
                };
                if slot.is_some() {
                    return Err("joint boundary: duplicate fork site claim".into());
                }
                *slot = Some(sc);
                Ok(())
            }
        }
    }

    pub(super) fn finish_fork(self) -> Result<ForkJointClaims, String> {
        let Stage::Block(block) = self.stage else {
            return Err("joint boundary: finish_fork called on non-block stage".into());
        };
        let StageIoMode::Fork { pairs, in_claim, out_claim } = self.mode else {
            return Err("joint boundary: finish_fork called on sequential stage".into());
        };
        if let Some(p) = pairs {
            p.finish()?;
        }
        let expect_in = self.config.site_opt(self.stage, Lane::In).is_some();
        let expect_out = self.config.site_opt(self.stage, Lane::Out).is_some();
        if in_claim.is_some() != expect_in || out_claim.is_some() != expect_out {
            return Err("joint boundary: incomplete fork site claims".into());
        }
        Ok(ForkJointClaims { config: self.config, block, in_claim, out_claim })
    }
}

pub(super) fn io_lane(cm: super::argument::Cm) -> Option<Lane> {
    use super::argument::Cm;
    match cm { Cm::In => Some(Lane::In), Cm::Out => Some(Lane::Out), _ => None }
}

#[derive(Clone)]
struct SiteClaim {
    site: Site,
    data: ZPart,
    mask: Fp2,
    value: Fp2,
}

fn validate_site_claim(config: JointConfig, stage: Stage, lane: Lane, data: ZPart, mask: Fp2, value: Fp2) -> Result<SiteClaim, &'static str> {
    let site = config.site(stage, lane)?;
    let width = config.width();
    let span = 1usize.checked_shl(data.slice.log_size).filter(|&n| n <= width)
        .ok_or("joint boundary: wrong IO data span")?;
    let column = data.slice.offset;
    if !column.is_multiple_of(span) || column > width - span
        || data.point.len() != data.slice.log_size as usize || !canonical(mask) || mask.is_zero()
        || !canonical(data.coef) || data.coef.is_zero() || !canonical(value)
        || !data.point.iter().copied().all(canonical) {
        return Err("joint boundary: invalid or out-of-order verifier-derived site claim");
    }
    Ok(SiteClaim { site, data, mask, value })
}

/// This accumulator is independent of the prover handle. Only the stage
/// verifier's own IO slot and terminal construction may insert into it.
struct ClaimCensus {
    config: JointConfig,
    records: Vec<Option<SiteClaim>>,
    next: usize,
}

impl ClaimCensus {
    fn new_with(config: JointConfig) -> Self {
        Self { config, records: vec![None; config.sites], next: 0 }
    }

    #[cfg(test)]
    fn new() -> Self {
        Self::new_with(JointConfig::SHIELD_3B)
    }

    /// `data` is the original IO terminal's unswapped data part, before
    /// converting its flat offset to J. `mask` is the terminal's actual cm,
    /// not a new draw. A short IO cube must fit wholly and align within the
    /// owned plane. The point includes every fixed and variable coordinate.
    fn push(&mut self, stage: Stage, lane: Lane, data: ZPart, mask: Fp2, value: Fp2) -> Result<(), &'static str> {
        let sc = validate_site_claim(self.config, stage, lane, data, mask, value)?;
        self.push_site_claim(stage, lane, sc)
    }

    fn push_site_claim(&mut self, stage: Stage, lane: Lane, sc: SiteClaim) -> Result<(), &'static str> {
        let expected = self.config.site(stage, lane)?;
        if sc.site != expected || sc.site.ordinal() != self.next {
            return Err("joint boundary: invalid or out-of-order verifier-derived site claim");
        }
        self.records[self.next] = Some(sc);
        self.next += 1;
        Ok(())
    }

    /// The shared layout adapter adds only the assigned pair, using cm and
    /// u*cm in the declared extension basis. No raw secret pair enters here.
    fn into_wide(self) -> Result<Vec<(Claim, Fp2)>, String> {
        if self.next != self.config.sites { return Err("joint boundary: incomplete verifier claim census".into()); }
        let width = self.config.width();
        let records = self.records.into_iter().collect::<Option<Vec<_>>>()
            .ok_or("joint boundary: missing verifier claim")?;
        let parts: Vec<_> = records.iter().map(|c| [LogicalPart {
            offset: c.site.row() * width + c.data.slice.offset,
            log: c.data.slice.log_size,
            coefficient: c.data.coef,
            point: Some(&c.data.point),
        }]).collect();
        let sites: Vec<_> = records.iter().zip(&parts).map(|(c, p)| EvalSite {
            ordinal: c.site.ordinal(), parts: p, mask_coefficient: c.mask,
        }).collect();
        let claims = self.config.layout()?.eval_claims(&sites).map_err(adapter)?;
        Ok(claims.into_iter().zip(records.into_iter().map(|c| c.value)).collect())
    }
}

pub(super) fn installed_tower() -> Result<JointTower, String> {
    installed_tower_for(JointConfig::SHIELD_3B)
}

pub(super) fn installed_tower_for(config: JointConfig) -> Result<JointTower, String> {
    let [w2, w3, w4] = config.destinations.map(|[width_log, code_log, pads, checks]| Code {
        width: 1 << width_log, code_log,
        policy: PadPolicy { words_per_row: pads as usize, sample_count: checks as usize },
    });
    let tower = JointTower::new(config.layout()?, PadPolicy { words_per_row: config.source_pads, sample_count: config.source_pads },
                                config.source_code_log, w2, w3, w4)
        .map_err(adapter)?
        .with_leaf_rule(config.leaf_rule);
    let wire = tower.wire_shapes();
    if wire.source.physical_lanes() != config.physical_rows || wire.fold_rounds != [config.fold_rounds, 6, 5] {
        return Err("joint boundary: installed fold shape mismatch".into());
    }
    Ok(tower)
}

pub(super) fn tower_error_of(tower: &JointTower) -> Result<f64, String> {
    let wire = tower.wire_shapes();
    let shapes = [wire.source, wire.w2, wire.w3, wire.w4];
    let [j, w2, w3] = wire.fold_rounds;
    let rounds = [j, w2, w3, 1];
    let weights = [2.0, 2.0, 2.0, 1.0];
    let field = (P as f64).powi(2);
    let mut error = 4096.0 / field;
    for ((shape, rounds), weight) in shapes.into_iter().zip(rounds).zip(weights) {
        let n = 1u64 << shape.depth();
        let k = (shape.width() + shape.pads()) as u64;
        let e = n.checked_sub(k).ok_or("joint boundary: padded dimension exceeds the domain")? / 2;
        let miss = (1.0 - ((e + 1) as f64) / (n as f64)).powi(shape.checks() as i32);
        error += weight * miss + (rounds as f64) * (n as f64) / field;
    }
    Ok(error)
}

pub(super) fn geometry_words_for(config: JointConfig) -> Result<String, String> {
    let wire = installed_tower_for(config)?.wire_shapes();
    let mut words = format!(
        "joint-boundaries-{}-planes-{}-sites-one-root-before-forks-one-opening-at-tail",
        config.planes, config.sites
    );
    for (name, shape) in [("J", wire.source), ("W2", wire.w2), ("W3", wire.w3), ("W4", wire.w4)] {
        write!(
            words,
            "/{name}-widthlog{}-depth{}-pad{}-queries{}-rows{}-lanes{}",
            shape.width().ilog2(),
            shape.depth(),
            shape.pads(),
            shape.checks(),
            shape.logical_rows(),
            shape.physical_lanes()
        )
        .expect("write to string");
    }
    Ok(words)
}

fn finish_joint_proof(tower: JointTower, source: JointSource, sites: &[(Claim, Fp2)], tr: &mut Transcript, ntt: &NttTables) -> Result<JointProof, String> {
    let mut coins = Coins::from_os().map_err(adapter)?;
    let encoder = super::block_compact::joint_row_encoder()?;
    tower.prove_attached_with_w2_encoder(source, sites, tr, ntt, &mut coins, Some(&encoder)).map_err(adapter)
}

/// The state that exists after sealing, before the first IN-C or fork challenge.
/// There is deliberately no way to create a stage capability from it.
pub(super) struct UnboundProver {
    config: JointConfig,
    tower: JointTower,
    source: JointSource,
    pairs: PairOwner,
}

impl UnboundProver {
    /// Use the installed runtime's CPU/Metal policy for J's source rows (3B classifier).
    pub(super) fn prepare_runtime(planes: &[&[i16]], ntt: &NttTables) -> Result<Self, String> {
        Self::prepare_runtime_with(JointConfig::SHIELD_3B, planes, ntt)
    }

    pub(super) fn prepare_runtime_with(config: JointConfig, planes: &[&[i16]], ntt: &NttTables) -> Result<Self, String> {
        let encoder = super::block_compact::joint_row_encoder()?;
        Self::prepare_with(config, planes, ntt, &encoder)
    }

    pub(super) fn prepare(planes: &[&[i16]], ntt: &NttTables, encoder: &dyn WideRowEncoder) -> Result<Self, String> {
        Self::prepare_with(JointConfig::SHIELD_3B, planes, ntt, encoder)
    }

    pub(super) fn prepare_with(config: JointConfig, planes: &[&[i16]], ntt: &NttTables, encoder: &dyn WideRowEncoder) -> Result<Self, String> {
        let tower = installed_tower_for(config)?;
        let mut coins = Coins::from_os().map_err(adapter)?;
        let (message, pairs) = PairOwner::prepare(config, planes, || coins.base())?;
        let source = tower.commit_owned(message, ntt, &mut coins, encoder).map_err(adapter)?;
        Ok(Self { config, tower, source, pairs })
    }

    /// Invoke in segment 0 immediately after its header (3B sequential classifier).
    pub(super) fn begin(self, tr: &mut Transcript, context: &[u8; 32], scale: i32) -> Result<([u8; 32], ProverRun), String> {
        let root = self.source.root();
        bind_root(self.config, tr, context, scale, &root)?;
        Ok((root, ProverRun { tower: self.tower, source: self.source, pairs: self.pairs, claims: ClaimCensus::new_with(self.config) }))
    }

    /// Invoke in D55 Phase 1 before `pb-fork-s0`: binds `j_root` and splits
    /// pair custody into one single-use `ForkBlockPairs` per block.
    pub(super) fn begin_fork(self, tr: &mut Transcript, context: &[u8; 32], scale: i32) -> Result<([u8; 32], ForkJointProver, Vec<ForkBlockPairs>), String> {
        let root = self.source.root();
        bind_root(self.config, tr, context, scale, &root)?;
        let fork_pairs = self.pairs.into_fork_blocks()?;
        Ok((root, ForkJointProver { config: self.config, tower: self.tower, source: self.source }, fork_pairs))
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
        finish_joint_proof(self.tower, self.source, &sites, tr, ntt)
    }
}

pub(super) struct ForkJointProver {
    config: JointConfig,
    tower: JointTower,
    source: JointSource,
}

impl ForkJointProver {
    pub(super) fn finish(self, claims: Vec<ForkJointClaims>, tr: &mut Transcript, ntt: &NttTables) -> Result<JointProof, String> {
        if claims.len() != self.config.blocks {
            return Err("joint boundary: fork claim count does not match block count".into());
        }
        let mut census = ClaimCensus::new_with(self.config);
        for (k, fc) in claims.into_iter().enumerate() {
            if fc.block != k || fc.config != self.config {
                return Err("joint boundary: fork claims out of block order".into());
            }
            fc.push_into(&mut census)?;
        }
        let sites = census.into_wide()?;
        finish_joint_proof(self.tower, self.source, &sites, tr, ntt)
    }
}

pub(super) struct VerifierRun {
    tower: JointTower,
    root: [u8; 32],
    claims: ClaimCensus,
}

impl VerifierRun {
    pub(super) fn begin(root: [u8; 32], tr: &mut Transcript, context: &[u8; 32], scale: i32) -> Result<Self, String> {
        Self::begin_with(JointConfig::SHIELD_3B, root, tr, context, scale)
    }

    pub(super) fn begin_with(config: JointConfig, root: [u8; 32], tr: &mut Transcript, context: &[u8; 32], scale: i32) -> Result<Self, String> {
        let tower = installed_tower_for(config)?;
        bind_root(config, tr, context, scale, &root)?;
        Ok(Self { tower, root, claims: ClaimCensus::new_with(config) })
    }

    pub(super) fn stage(&mut self, stage: Stage) -> StageIo<'_, 'static> {
        StageIo::verifier(stage, &mut self.claims)
    }

    pub(super) fn finish(self, tr: &mut Transcript, ntt: &NttTables, proof: &JointProof) -> Result<(), String> {
        let sites = self.claims.into_wide()?;
        self.tower.verify_attached(self.root, &sites, tr, proof, ntt).map_err(adapter)
    }
}

pub(super) struct ForkJointVerifier {
    config: JointConfig,
    tower: JointTower,
    root: [u8; 32],
}

impl ForkJointVerifier {
    pub(super) fn begin(config: JointConfig, root: [u8; 32], tr: &mut Transcript, context: &[u8; 32], scale: i32) -> Result<Self, String> {
        let tower = installed_tower_for(config)?;
        bind_root(config, tr, context, scale, &root)?;
        Ok(Self { config, tower, root })
    }

    pub(super) fn finish(self, claims: Vec<ForkJointClaims>, tr: &mut Transcript, ntt: &NttTables, proof: &JointProof) -> Result<(), String> {
        if claims.len() != self.config.blocks {
            return Err("joint boundary: fork claim count does not match block count".into());
        }
        let mut census = ClaimCensus::new_with(self.config);
        for (k, fc) in claims.into_iter().enumerate() {
            if fc.block != k || fc.config != self.config {
                return Err("joint boundary: fork claims out of block order".into());
            }
            fc.push_into(&mut census)?;
        }
        let sites = census.into_wide()?;
        self.tower.verify_attached(self.root, &sites, tr, proof, ntt).map_err(adapter)
    }
}

/// Bind an existing J root into a rebuilt fork transcript without constructing a verifier.
pub(super) fn bind_root_only(config: JointConfig, tr: &mut Transcript, context: &[u8; 32], scale: i32, root: &[u8; 32]) -> Result<(), String> {
    bind_root(config, tr, context, scale, root)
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
        let mut owner = PairOwner { config: JointConfig::SHIELD_3B, pairs: vec![[Fp::ONE, Fp::new(2)]; SITES], next: 0 };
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

    #[test]
    fn joint_census_refuses_mask_only_records_in_j_and_j31() {
        let slices = [(0, Fp2::ONE)];
        let point = vec![Fp2::ONE; WIDTH_LOG as usize];
        let mut census = ClaimCensus::new();
        let mut j = StageIo::verifier(Stage::InC, &mut census);
        assert!(j.record(Lane::Out, &slices, WIDTH_LOG as usize,
            point.clone(), Fp2::ZERO, Fp2::ONE, Fp2::ONE).is_err());
        j.record(Lane::Out, &slices, WIDTH_LOG as usize,
            point.clone(), Fp2::ONE, Fp2::ONE, Fp2::ONE).unwrap();
        assert_eq!(census.next, 1);

        let mut j31 = StageIo::fork_verifier(JointConfig::LLAMA_8B_J31, 0);
        assert!(j31.record(Lane::Out, &slices, WIDTH_LOG as usize,
            point.clone(), Fp2::ZERO, Fp2::ONE, Fp2::ONE).is_err());
        j31.record(Lane::Out, &slices, WIDTH_LOG as usize,
            point, Fp2::ONE, Fp2::ONE, Fp2::ONE).unwrap();
        assert!(j31.finish_fork().is_ok());
    }

    #[test]
    fn d90_joint_census_wrong_plane_has_valid_shape_but_fails_authentication() {
        use zk60_b6b_opening_dev::row_fold::{FoldError, native::{CpuWideRowEncoder, Error}};

        // Three blocks have two full-width planes, four sites and no endpoint
        // stages, mirroring the J31 ownership schedule without its 8B cost.
        let cfg = JointConfig {
            domain: b"d90-mini-j31-wrong-plane/1",
            blocks: 3,
            planes: 2,
            sites: 4,
            width_log: 3,
            logical_rows: 3,
            physical_rows: 5,
            source_pads: 3,
            source_code_log: 5,
            fold_rounds: 2,
            destinations: [[3, 5, 3, 3], [3, 5, 3, 3], [5, 6, 3, 3]],
            ..JointConfig::LLAMA_8B_J31
        };
        let layout = cfg.layout().unwrap();
        let w = cfg.width();
        let point = vec![Fp2::ONE; cfg.width_log as usize];
        let data = ZPart { slice: Slice { offset: 0, log_size: cfg.width_log }, coef: Fp2::ONE, point: point.clone() };
        let cm = Fp2::new(Fp::new(5), Fp::new(8));
        let planes = [Fp::new(11), Fp::new(53)];
        let masks: Vec<_> = (0..cfg.sites).map(|s| [Fp::new(19 + s as u64), Fp::new(37 + s as u64)]).collect();
        let mut message = vec![planes[0]; w];
        message.extend(vec![planes[1]; w]);
        let packed = layout.pack_owned(message, &masks, || Fp::ZERO).unwrap();

        let mut census = ClaimCensus::new_with(cfg);
        for k in 0..cfg.blocks {
            for lane in [Lane::In, Lane::Out] {
                let stage = Stage::Block(k);
                if let Some(s) = cfg.site_opt(stage, lane) {
                    let [re, im] = masks[s.ordinal()];
                    let value = Fp2::from_base(planes[s.row()]).add(cm.mul(Fp2::new(re, im)));
                    census.push(stage, lane, data.clone(), cm, value).unwrap();
                }
            }
        }
        let honest = census.into_wide().unwrap();
        assert!(honest.iter().all(|(claim, value)| claim.evaluate(&packed).unwrap() == *value));

        // Route only site 0's data term to the other existing plane. Keep
        // the site ordinal, its mask pair, coefficient, point and published
        // value. Offset `w` is aligned and fits the full-width second plane.
        let parts: Vec<_> = (0..cfg.sites).map(|s| [LogicalPart {
            offset: (if s == 0 { 1 } else { s / 2 }) * w,
            log: cfg.width_log, coefficient: data.coef, point: Some(&point),
        }]).collect();
        let routed: Vec<_> = parts.iter().enumerate().map(|(ordinal, parts)| EvalSite {
            ordinal, parts, mask_coefficient: cm,
        }).collect();
        let wrong: Vec<_> = layout.eval_claims(&routed).expect("wrong plane still has valid geometry")
            .into_iter().zip(honest.iter().map(|(_, value)| *value)).collect();
        assert_ne!(wrong[0].0, honest[0].0);
        assert_eq!(wrong[1..], honest[1..]);
        assert_ne!(wrong[0].0.evaluate(&packed).unwrap(), wrong[0].1);

        let policy = PadPolicy { words_per_row: 3, sample_count: 3 };
        let [w2, w3, w4] = cfg.destinations.map(|[width_log, code_log, _, _]| Code {
            width: 1 << width_log, code_log, policy,
        });
        let tower = JointTower::new(layout, policy, cfg.source_code_log, w2, w3, w4).unwrap();
        let ntt = NttTables::new(6);
        let mut coins = Coins::from_os().unwrap();
        let source = tower.commit_owned(packed, &ntt, &mut coins, &CpuWideRowEncoder).unwrap();
        let root = source.root();
        let mut outer = Transcript::new_tagged(cfg.domain, [7; 32]);
        bind_root(cfg, &mut outer, &[0; 32], 0, &root).unwrap();
        let proof = tower.prove_attached(source, &honest, &mut Transcript::clone_state(&outer), &ntt, &mut coins).unwrap();
        tower.verify_attached(root, &honest, &mut Transcript::clone_state(&outer), &proof, &ntt).unwrap();
        let mut trial = Transcript::clone_state(&outer);
        let err = tower.verify_attached(root, &wrong, &mut trial, &proof, &ntt).unwrap_err();
        assert!(matches!(err, Error::Authentication | Error::Terminal | Error::Fold(FoldError::ProverSum)),
            "a valid shape must fail proof authentication, not an earlier routing check: {err:?}");
        assert_eq!((trial.state(), trial.counter()), (outer.state(), outer.counter()));
    }

    #[test]
    fn d90_j31_geometry_prices_all_34_lanes_and_matches_sol_657232_bytes() {
        let cfg = JointConfig::LLAMA_8B_J31;
        let tower = installed_tower_for(cfg).unwrap();
        let wire = tower.wire_shapes();
        assert_eq!(wire.source.logical_rows(), 32);
        assert_eq!(wire.source.physical_lanes(), 34);
        assert_eq!(wire.fold_rounds, [5, 6, 5]);
        assert_eq!((wire.w2.logical_rows(), wire.w3.logical_rows(), wire.w4.logical_rows()), (33, 17, 1));
        assert_eq!([wire.source.depth(), wire.w2.depth(), wire.w3.depth(), wire.w4.depth()], [20, 18, 14, 15]);
        assert_eq!([wire.source.checks(), wire.w2.checks(), wire.w3.checks(), wire.w4.checks()], [275, 120, 120, 120]);
        let codec = astra_column_multiproof::wide::JointWire::new(&tower).unwrap();
        // Sol's D83_8B_D55_RECEIPT_COUNT.json: J31_root_plus_payload == 657,232 B
        assert_eq!(codec.encoded_len() + 32, 657_232);
        assert!((-tower_error_of(&tower).unwrap().log2() - 104.75215246052774).abs() < 1e-9);
        // Mixed IO schedule: Block(0) handles Out only; Blocks 1..31 handle In+Out; Block(31) handles In only.
        assert_eq!(cfg.site_opt(Stage::Block(0), Lane::In), None);
        assert_eq!(cfg.site_opt(Stage::Block(0), Lane::Out), Some(Site(0)));
        assert_eq!(cfg.site_opt(Stage::Block(31), Lane::In), Some(Site(61)));
        assert_eq!(cfg.site_opt(Stage::Block(31), Lane::Out), None);
        assert_eq!(cfg.site_opt(Stage::InC, Lane::Out), None);
        assert_eq!(cfg.site_opt(Stage::OutC, Lane::In), None);
        // Split PairOwner into 32 independent ForkBlockPairs and verify out-of-order execution assembles all 62 sites.
        let owner = PairOwner { config: cfg, pairs: (0..cfg.sites).map(|i| [Fp::new((i + 1) as u64), Fp::new((i + 101) as u64)]).collect(), next: 0 };
        let fork_pairs = owner.into_fork_blocks().unwrap();
        assert_eq!(fork_pairs.len(), 32);
        let mut collected: Vec<Option<ForkJointClaims>> = vec![None; 32];
        // Process in reverse order to prove concurrent/out-of-order independence.
        for (k, pairs) in fork_pairs.into_iter().enumerate().rev() {
            let mut io = StageIo::fork_prover(cfg, k, pairs).unwrap();
            assert_eq!(io.handles(Lane::In), k > 0);
            assert_eq!(io.handles(Lane::Out), k + 1 < 32);
            if k == 0 {
                assert!(io.take(Lane::In).is_err());
            } else {
                let p = io.take(Lane::In).unwrap();
                assert_eq!(p, Fp2::new(Fp::new((2 * k) as u64), Fp::new((2 * k + 100) as u64)));
                assert!(io.take(Lane::In).is_err());
                io.record(Lane::In, &[(0, Fp2::ONE)], 0, vec![], Fp2::ONE, Fp2::new(Fp::new(3), Fp::new(4)), Fp2::ZERO).unwrap();
            }
            if k + 1 == 32 {
                assert!(io.take(Lane::Out).is_err());
            } else {
                let p = io.take(Lane::Out).unwrap();
                assert_eq!(p, Fp2::new(Fp::new((2 * k + 1) as u64), Fp::new((2 * k + 101) as u64)));
                assert!(io.take(Lane::Out).is_err());
                io.record(Lane::Out, &[(0, Fp2::ONE)], 0, vec![], Fp2::ONE, Fp2::new(Fp::new(5), Fp::new(6)), Fp2::ONE).unwrap();
            }
            collected[k] = Some(io.finish_fork().unwrap());
        }
        let mut census = ClaimCensus::new_with(cfg);
        for fc in collected.into_iter().map(Option::unwrap) {
            fc.push_into(&mut census).unwrap();
        }
        let wide = census.into_wide().unwrap();
        assert_eq!(wide.len(), 62);
        assert!(wide.iter().all(|c| c.0.terms() == 3));
    }
}
#[cfg(test)] #[path = "j4_census_export.rs"] mod j4_census_export;
