//! Single-source J opening, using the same sparse first fold and W2/W3/BASE
//! suffix as the paired block tower. Nothing in this type registers a run.

use super::{absorb_terminal, bat, commit_switch, prove_base, verify_base, BaseProof, Batch,
    Code, Coins, Digest, Error, Fp2, GeneratorTarget, HashTag, LaterRung, NttTables, OpenedColumn,
    PadPolicy, ProverSwitch, Role, Shape, SwitchBatch, Transcript, Transition};
use super::super::{authenticate, source, CommittedSource, WideRowEncoder};
use crate::{canonical, eq, Claim, ClaimKind, Layout, field::Fp,
    row_fold::{prove_prebound, replay_prebound, switch, Mask, Published}};
use std::borrow::Cow;
use super::super::commit_switch_with;

pub const JOINT_OPENING: &str = "hashline-zk-mr1/b6b-joint-classifier-boundary-opening-dev-only/1";

pub struct JointSource(CommittedSource<'static>);

impl JointSource {
    pub fn root(&self) -> Digest { self.0.root() }
}

pub struct JointProof {
    pub first: LaterRung,
    pub second: LaterRung,
    pub third: LaterRung,
    pub base: BaseProof,
}

#[derive(Clone, Copy)]
pub struct JointWireShapes {
    pub source: Shape,
    pub w2: Shape,
    pub w3: Shape,
    pub w4: Shape,
    pub base_mask: Shape,
    pub fold_rounds: [usize; 3],
}

pub struct JointTower {
    layout: Layout,
    source: Shape,
    w2: Shape,
    switch: switch::Geometry,
    second: Transition,
    third: Transition,
}

impl JointTower {
    pub fn new(layout: Layout, source_policy: PadPolicy, source_log: u32, w2: Code, w3: Code, w4: Code) -> Result<Self, Error> {
        let width = 1usize.checked_shl(layout.width_log).ok_or(Error::Geometry)?;
        let source = Shape::new(Role::Joint, layout.rows, width, source_policy, source_log)?;
        if layout.eval_sites == 0 || source.rows < 2 || source.fold_mask_words() > width { return Err(Error::Geometry); }
        let switch = switch::Geometry::new(width, source.pads, source.fold_mask_words() + source.pads, w2.width, w2.policy)?;
        let w2 = Shape::new(Role::W2, switch.rows(), w2.width, w2.policy, w2.code_log)?;
        let second = Transition::new(w2, Role::W3, w3)?;
        let third = Transition::new(second.next, Role::W4, w4)?;
        if third.next.rows != 1 { return Err(Error::Geometry); }
        Ok(Self { layout, source, w2, switch, second, third })
    }

    /// [D109] Select the leaf-hashing rule across every oracle in this joint tower.
    pub fn with_leaf_rule(mut self, leaf_rule: zkp_core::hashtag::LeafRule) -> Self {
        self.source = self.source.with_leaf_rule(leaf_rule);
        self.w2 = self.w2.with_leaf_rule(leaf_rule);
        self.second = self.second.with_leaf_rule(leaf_rule);
        self.third = self.third.with_leaf_rule(leaf_rule);
        self
    }

    pub fn wire_shapes(&self) -> JointWireShapes {
        let w3 = self.second.next;
        let w4 = self.third.next;
        JointWireShapes {
            source: self.source, w2: self.w2, w3, w4,
            base_mask: Shape { role: Role::BaseMask, ..w4 },
            fold_rounds: [self.source.row_variables(), self.w2.row_variables(), w3.row_variables()],
        }
    }

    pub fn ordinary_payload_bytes(&self) -> u128 {
        let nonterminal = |s: Shape| {
            let column = 8 + 32 + 8 * s.physical_lanes() as u128 + 32 * s.depth() as u128;
            s.checks as u128 * column + 16 * s.fold_mask_words() as u128 + 32
        };
        let base = self.third.next;
        let column = 32 + 8 * base.physical_lanes() as u128 + 32 * base.depth() as u128;
        nonterminal(self.source) + nonterminal(self.w2) + nonterminal(self.second.next)
            + 32 + 16 + 16 * (base.width + base.pads) as u128 + base.checks as u128 * (8 + 2 * column)
    }

    /// Commit the base-valued plane rows and compact pair row. Native source
    /// ownership creates two extra U lanes and independent RS pads. The run
    /// owner must absorb `root()` before starting the classifier transcript.
    pub fn commit_owned(&self, message: Vec<Fp>, ntt: &NttTables, coins: &mut Coins,
                        encoder: &dyn WideRowEncoder) -> Result<JointSource, Error> {
        if message.iter().any(|x| x.0 >= crate::field::P) { return Err(Error::NonCanonical); }
        Ok(JointSource(source(self.source, Cow::Owned(message), self.source.fold_mask_words(), ntt, coins, encoder)?))
    }

    fn bind<'a>(&self, root: Digest, sites: &'a [(Claim, Fp2)], trial: &mut Transcript) -> Result<(Batch<'a>, Transcript), Error> {
        let profile_key = trial.fs_key().ok_or(Error::Geometry)?;
        if sites.len() != self.layout.eval_sites { return Err(Error::Geometry); }
        trial.absorb(b"joint-classifier-final-source-root", &root);
        trial.absorb_u64(b"joint-classifier-final-site-count", sites.len() as u64);
        for (ordinal, (claim, value)) in sites.iter().enumerate() {
            if claim.layout != self.layout || claim.kind != ClaimKind::Site(ordinal) {
                return Err(Error::Geometry);
            }
            if !canonical(*value) { return Err(Error::NonCanonical); }
            trial.absorb_u64(b"joint-classifier-final-site", ordinal as u64);
            trial.absorb_fp2(b"joint-classifier-final-value", &[*value]);
            trial.absorb_u64(b"joint-classifier-final-part-count", claim.terms.len() as u64);
            for term in &claim.terms {
                trial.absorb_u64(b"joint-classifier-term-row", term.row as u64);
                trial.absorb_u64(b"joint-classifier-term-column", term.column as u64);
                trial.absorb_u64(b"joint-classifier-term-log", term.log as u64);
                trial.absorb_fp2(b"joint-classifier-term-coefficient", &[term.coefficient]);
                let point = term.point.as_deref();
                trial.absorb_u64(b"joint-classifier-term-is-evaluation", u64::from(point.is_some()));
                trial.absorb_fp2(b"joint-classifier-term-point", point.unwrap_or(&[]));
            }
        }
        // All claims are now bound. Use the /2 zero-draw policy so the
        // separately budgeted field terms, not re-sampling, cover zeros.
        let mut publications = Vec::with_capacity(sites.len());
        for (claim, value) in sites {
            publications.push(Published { claim, value: *value, weight: bat::draw_field(trial, true)? });
        }
        let batch = Batch::single(self.layout, &publications, true)?;
        let tag = HashTag::for_profile(JOINT_OPENING);
        let mut tr = Transcript::new_tagged(JOINT_OPENING.as_bytes(), *tag.transcript_key().ok_or(Error::Geometry)?);
        tr.absorb(b"joint-classifier-outer-key", &profile_key);
        tr.absorb(b"joint-classifier-outer-anchor", &trial.state());
        tr.absorb_u64(b"joint-classifier-outer-draw-count", trial.counter());
        tr.absorb(b"joint-classifier-bound-source", &root);
        self.source.absorb(&mut tr, b"joint-classifier-source-shape");
        self.w2.absorb(&mut tr, b"joint-classifier-w2-shape");
        self.second.next.absorb(&mut tr, b"joint-classifier-w3-shape");
        self.third.next.absorb(&mut tr, b"joint-classifier-w4-shape");
        Ok((batch, tr))
    }

    fn start(&self, batch: &Batch<'_>, mask_sum: Fp2, tr: &mut Transcript) -> Result<(Fp2, Fp2), Error> {
        if !canonical(mask_sum) { return Err(Error::NonCanonical); }
        tr.absorb_fp2(b"joint-classifier-fold-target", &[batch.targets]);
        tr.absorb_fp2(b"joint-classifier-fold-mask-sum", &[mask_sum]);
        let epsilon = bat::draw_field(tr, true)?;
        Ok((epsilon, mask_sum.add(epsilon.mul(batch.targets))))
    }

    fn positions(&self, tr: &mut Transcript, w2_root: &Digest) -> Vec<usize> {
        tr.absorb(b"joint-classifier-w2-root-before-source-columns", w2_root);
        tr.challenge_indices(self.source.checks, self.source.domain())
    }

    fn prove_first(&self, batch: &Batch<'_>, mut tr: Transcript, data: &CommittedSource<'_>,
                   ntt: &NttTables, coins: &mut Coins,
                   encoder: Option<&dyn WideRowEncoder>) -> Result<(LaterRung, ProverSwitch), Error> {
        let s = self.source;
        let m = s.fold_mask_words();
        if data.oracle.shape != s || data.mask.len() != m + s.pads { return Err(Error::Geometry); }
        let pad = |row, col| Fp2::from_base(data.pads.get(row * s.pads + col).copied().unwrap_or(Fp::ZERO));
        let word = |row, col| Fp2::from_base(data.message.get(row * s.width + col).copied().unwrap_or(Fp::ZERO));
        let mask = Mask::new(s.row_variables(), &data.mask[..m])?;
        let mask_sum = mask.total();
        let (epsilon, target) = self.start(batch, mask_sum, &mut tr)?;
        let (fold, _, folded) = prove_prebound(batch, s.pads, &mask, mask_sum, epsilon, target, &mut tr, word, pad)?;
        let witness = self.switch.pack(folded, &data.mask, || coins.extension())?;
        let w2 = match encoder {
            Some(enc) => commit_switch_with(self.w2, witness, ntt, coins, enc),
            None => commit_switch(self.w2, witness, ntt, coins),
        }?;
        let next_root = w2.oracle.root();
        let columns = self.positions(&mut tr, &next_root).into_iter().map(|at| OpenedColumn { at, column: data.oracle.open(at) }).collect();
        Ok((LaterRung { next_root, fold, columns }, w2))
    }

    fn replay_first(&self, batch: &Batch<'_>, mut tr: Transcript, root: Digest, proof: &LaterRung,
                    ntt: &NttTables) -> Result<SwitchBatch, Error> {
        let s = self.source;
        let (epsilon, target) = self.start(batch, proof.fold.mask_sum, &mut tr)?;
        let pending = replay_prebound(batch, &proof.fold, epsilon, target, &mut tr)?;
        let positions = self.positions(&mut tr, &proof.next_root);
        if positions.len() != proof.columns.len() { return Err(Error::Geometry); }
        let row_weights: Vec<_> = (0..s.rows).map(|row| eq(&pending.point, row)).collect();
        let generators = zkp_core::kernel::launch_ordered_checks(positions.len(), |i| {
            let (at, opened) = (positions[i], &proof.columns[i]);
            if at != opened.at { return Err(Error::Authentication); }
            authenticate(s, &root, at, &opened.column)?;
            let (data, lanes) = opened.column.words.split_at(s.rows);
            let &[re, im] = lanes else { return Err(Error::Geometry); };
            let folded_source = row_weights.iter().zip(data).fold(Fp2::ZERO, |sum, (&c, &x)| sum.add(c.mul_base(x)));
            Ok(GeneratorTarget { at, folded_source, u: Fp2::new(re, im) })
        })?;
        tr.absorb_fp2(b"joint-classifier-scalar-target", &[pending.target]);
        for g in &generators {
            tr.absorb_u64(b"joint-classifier-sampled-source-index", g.at as u64);
            tr.absorb_fp2(b"joint-classifier-authenticated-source-and-u", &[g.folded_source, g.u]);
        }
        bat::batch_from_source(s, s.fold_mask_words(), self.w2, batch, &pending, &generators,
                              tr, b"joint-classifier-w2-bat-weights", ntt)
    }

    /// The source owner is consumed even on failure. The caller still has
    /// to enforce one stage read per pair and an exhaustive 54-site census.
    pub fn prove_attached(&self, source: JointSource, sites: &[(Claim, Fp2)], outer: &mut Transcript,
                          ntt: &NttTables, coins: &mut Coins) -> Result<JointProof, Error> {
        self.prove_attached_with_w2_encoder(source, sites, outer, ntt, coins, None)
    }

    /// Select only the prover's W2 forward transforms. All coefficients, coins, hashes
    /// and transcript operations are the same as in the CPU reference.
    pub fn prove_attached_with_w2_encoder(&self, source: JointSource, sites: &[(Claim, Fp2)],
        outer: &mut Transcript, ntt: &NttTables, coins: &mut Coins, encoder: Option<&dyn WideRowEncoder>,
    ) -> Result<JointProof, Error> {
        let mut trial = Transcript::try_clone_state(outer).ok_or(Error::CallerState)?;
        let root = source.root();
        let (batch, tr) = self.bind(root, sites, &mut trial)?;
        let replay = Transcript::try_clone_state(&tr).ok_or(Error::Geometry)?;
        let (first, w2) = self.prove_first(&batch, tr, &source.0, ntt, coins, encoder)?;
        drop(source);
        let b2 = self.replay_first(&batch, replay, root, &first, ntt)?;
        let (second, w3) = self.second.prove(&w2, &b2, ntt, coins)?;
        drop(w2);
        let b3 = self.second.replay(&first.next_root, &b2, &second, ntt)?;
        drop(b2);
        let (third, w4) = self.third.prove(&w3, &b3, ntt, coins)?;
        drop(w3);
        let b4 = self.third.replay(&second.next_root, &b3, &third, ntt)?;
        let (base, terminal) = prove_base(self.third.next, &w4, &b4, ntt, coins)?;
        absorb_terminal(&mut trial, &terminal);
        *outer = trial;
        Ok(JointProof { first, second, third, base })
    }

    pub fn verify_attached(&self, root: Digest, sites: &[(Claim, Fp2)], outer: &mut Transcript,
                           proof: &JointProof, ntt: &NttTables) -> Result<(), Error> {
        let mut trial = Transcript::try_clone_state(outer).ok_or(Error::CallerState)?;
        let (batch, tr) = self.bind(root, sites, &mut trial)?;
        let b2 = self.replay_first(&batch, tr, root, &proof.first, ntt)?;
        let b3 = self.second.replay(&proof.first.next_root, &b2, &proof.second, ntt)?;
        drop(b2);
        let b4 = self.third.replay(&proof.second.next_root, &b3, &proof.third, ntt)?;
        drop(b3);
        let terminal = verify_base(self.third.next, &proof.third.next_root, &b4, &proof.base)?;
        absorb_terminal(&mut trial, &terminal);
        *outer = trial;
        Ok(())
    }
}
#[cfg(test)] #[path = "j5_tower_export.rs"] mod j5_tower_export;
