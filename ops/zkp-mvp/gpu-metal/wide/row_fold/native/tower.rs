//! Two masked same-column folds, two code switches and an independent
//! masking commitment at BASE. The public caller still owns slot admission
//! and binds the exact A/LogUp/H/slot/BAT prefix.

use super::{
    authenticate, bat, commit_switch, commit_switch_with, lane, switch, Batch, Coins, Column, CommittedSource, Digest,
    Error, FoldError, FoldProof, Fp2, GeneratorTarget, Geometry, HashTag, NttTables, Oracle,
    PadPolicy, ProverSwitch, Role, Rung, Shape, SourceClaims, SwitchBatch, Transcript,
    OPENING_PROFILE,
};
use crate::{
    canonical, eq,
    row_fold::{advance, generator_at, shrink, FoldedSource, Mask, Pending},
};

use zkp_core::kernel::{launch_ordered_checks, launch_reduce, launch_tiles};

pub(super) mod joint;

#[derive(Clone, Copy)]
pub struct Code {
    pub width: usize,
    pub policy: PadPolicy,
    pub code_log: u32,
}

struct Transition {
    source: Shape,
    next: Shape,
    switch: switch::Geometry,
}

impl Transition {
    fn new(source: Shape, role: Role, code: Code) -> Result<Self, Error> {
        let switch = switch::Geometry::new(
            source.width,
            source.pads,
            source.fold_mask_words() + source.pads,
            code.width,
            code.policy,
        )?;
        let next = Shape::new(role, switch.rows(), code.width, code.policy, code.code_log)?
            .with_leaf_rule(source.leaf_rule);
        Ok(Self {
            source,
            next,
            switch,
        })
    }

    fn with_leaf_rule(mut self, leaf_rule: zkp_core::hashtag::LeafRule) -> Self {
        self.source = self.source.with_leaf_rule(leaf_rule);
        self.next = self.next.with_leaf_rule(leaf_rule);
        self
    }

    fn start(
        &self,
        root: &Digest,
        batch: &SwitchBatch,
        mask_sum: Fp2,
        tr: &mut Transcript,
    ) -> Result<(Fp2, Fp2), Error> {
        if batch.width != self.source.width || batch.rows != self.source.rows {
            return Err(Error::Geometry);
        }
        if !canonical(mask_sum) {
            return Err(Error::NonCanonical);
        }
        self.source.absorb(tr, b"b6b-later-fold-source");
        self.next.absorb(tr, b"b6b-later-fold-destination");
        tr.absorb(b"b6b-later-fold-data-and-u-root", root);
        tr.absorb_fp2(b"b6b-later-fold-batched-target", &[batch.target]);
        tr.absorb_fp2(b"b6b-later-fold-u-sum", &[mask_sum]);
        let epsilon = bat::draw_field(tr, batch.allow_zero)?;
        Ok((epsilon, mask_sum.add(epsilon.mul(batch.target))))
    }

    fn positions(&self, tr: &mut Transcript, next_root: &Digest) -> Vec<usize> {
        tr.absorb(b"b6b-later-bind-next-before-old-positions", next_root);
        tr.challenge_indices(self.source.checks, self.source.domain())
    }

    fn prove(
        &self,
        before: &ProverSwitch,
        batch: &SwitchBatch,
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<(LaterRung, ProverSwitch), Error> {
        if before.oracle.shape != self.source {
            return Err(Error::Geometry);
        }
        let k = self.source.row_variables();
        let m = self.source.fold_mask_words();
        if before.mask.len() != m + self.source.pads {
            return Err(Error::Geometry);
        }
        let mask = Mask::new(k, &before.mask[..m])?;
        let mut tr = batch.transcript();
        let (epsilon, mut target) =
            self.start(&before.oracle.root(), batch, mask.total(), &mut tr)?;
        let mut proof = FoldProof {
            mask_sum: mask.total(),
            rounds: Vec::with_capacity(k),
        };
        let mut rho = Vec::with_capacity(k);
        let mut coefficient = padded_coefficients(batch, self.source)?;
        let row_count = 1 << k;
        let mut data = bat::zero_words(row_count * self.source.width, Fp2::ZERO)?;
        let mut pads = bat::zero_words(row_count * self.source.pads, Fp2::ZERO)?;
        for row in 0..self.source.rows {
            let (d, p) = before.witness.row(row)?;
            let (i, j) = (row * self.source.width, row * self.source.pads);
            data[i..i + d.len()].copy_from_slice(d);
            pads[j..j + p.len()].copy_from_slice(p);
        }
        for _ in 0..k {
            let poly = product_round(&coefficient, &data);
            let u = mask.round(&rho);
            let [c, l, q] = std::array::from_fn(|i| epsilon.mul(poly[i]).add(u[i]));
            if c.double().add(l).add(q) != target {
                return Err(FoldError::ProverSum.into());
            }
            let msg = [c, q];
            let (r, out) = advance(msg, target, &mut tr)?;
            proof.rounds.push(msg);
            rho.push(r);
            target = out;
            shrink_later(&mut coefficient, r);
            shrink_later(&mut data, r);
            shrink_later(&mut pads, r);
        }
        let witness = self.switch.pack(
            FoldedSource {
                message: data,
                pads,
            },
            &before.mask,
            || coins.extension(),
        )?;
        let next = if self.next.role == Role::W3 {
            commit_switch_with(self.next, witness, ntt, coins, &super::CpuTiledRowEncoder)?
        } else {
            commit_switch(self.next, witness, ntt, coins)?
        };
        let next_root = next.oracle.root();
        let columns = self
            .positions(&mut tr, &next_root)
            .into_iter()
            .map(|at| OpenedColumn {
                at,
                column: before.oracle.open(at),
            })
            .collect();
        Ok((
            LaterRung {
                next_root,
                fold: proof,
                columns,
            },
            next,
        ))
    }

    fn replay(
        &self,
        root: &Digest,
        batch: &SwitchBatch,
        proof: &LaterRung,
        ntt: &NttTables,
    ) -> Result<SwitchBatch, Error> {
        let k = self.source.row_variables();
        if proof.fold.rounds.len() != k {
            return Err(Error::Geometry);
        }
        let mut tr = batch.transcript();
        let (epsilon, mut target) = self.start(root, batch, proof.fold.mask_sum, &mut tr)?;
        let mut point = Vec::with_capacity(k);
        let mut coefficient = padded_coefficients(batch, self.source)?;
        for &word in &proof.fold.rounds {
            let (r, next) = advance(word, target, &mut tr)?;
            point.push(r);
            shrink_later(&mut coefficient, r);
            target = next;
        }
        let pending = Pending {
            point,
            epsilon,
            target,
        };
        let positions = self.positions(&mut tr, &proof.next_root);
        if positions.len() != proof.columns.len() {
            return Err(Error::Geometry);
        }
        let row_weights: Vec<_> = (0..self.source.rows)
            .map(|i| eq(&pending.point, i))
            .collect();
        let generators = launch_ordered_checks(positions.len(), |i| {
            let (at, opened) = (positions[i], &proof.columns[i]);
            if at != opened.at {
                return Err(Error::Authentication);
            }
            authenticate(self.source, root, at, &opened.column)?;
            let mut pairs = opened.column.words.chunks_exact(2);
            let folded_source = row_weights.iter().fold(Fp2::ZERO, |sum, &weight| {
                let row = pairs.next().expect("exact authenticated column shape");
                sum.add(Fp2::new(row[0], row[1]).mul(weight))
            });
            let u = pairs.next().expect("one authenticated trailing mask row");
            Ok(GeneratorTarget {
                at,
                folded_source,
                u: Fp2::new(u[0], u[1]),
            })
        })?;
        tr.absorb_fp2(b"b6b-later-scalar-target", &[pending.target]);
        for g in &generators {
            tr.absorb_u64(b"b6b-later-old-index", g.at as u64);
            tr.absorb_fp2(b"b6b-later-old-targets", &[g.folded_source, g.u]);
        }
        let draws = bat::draws(
            &mut tr,
            b"b6b-later-bat-weights",
            pending.target,
            &generators,
            batch.allow_zero,
        )?;
        let mut weights = bat::generator_weights(
            self.source,
            self.source.fold_mask_words(),
            self.next,
            &draws,
            ntt,
        )?;
        let u_base = self.source.width + self.source.pads;
        let scale = draws.scalar.mul(pending.epsilon);
        for (out, &c) in weights.iter_mut().zip(&coefficient) {
            *out = out.add(c.mul(scale));
        }
        bat::add_mask_target(&mut weights[u_base..], &pending.point, draws.scalar);
        Ok(SwitchBatch {
            rows: self.next.rows,
            width: self.next.width,
            weights,
            target: draws.target,
            transcript: tr,
            allow_zero: batch.allow_zero,
        })
    }
}

fn padded_coefficients(batch: &SwitchBatch, shape: Shape) -> Result<Vec<Fp2>, Error> {
    if (batch.rows, batch.width) != (shape.rows, shape.width)
        || batch.weights.len() != shape.rows * shape.width
    {
        return Err(Error::Geometry);
    }
    let count = 1usize
        .checked_shl(shape.row_variables() as u32)
        .and_then(|r| r.checked_mul(shape.width))
        .ok_or(Error::Geometry)?;
    let mut coeff = bat::zero_words(count, Fp2::ZERO)?;
    coeff[..batch.weights.len()].copy_from_slice(&batch.weights);
    Ok(coeff)
}

const FOLD_TILE: usize = 1 << 12;

fn product_round(coefficients: &[Fp2], values: &[Fp2]) -> [Fp2; 3] {
    let half = coefficients.len() / 2;
    let range = |lo: usize, hi: usize| {
        let mut poly = [Fp2::ZERO; 3];
        for i in lo..hi {
            let (c, v) = (coefficients[i], values[i]);
            let dc = coefficients[i + half].sub(c);
            let dv = values[i + half].sub(v);
            poly[0] = poly[0].add(c.mul(v));
            poly[1] = poly[1].add(dc.mul(v)).add(c.mul(dv));
            poly[2] = poly[2].add(dc.mul(dv));
        }
        poly
    };
    if half < 2 * FOLD_TILE {
        return range(0, half);
    }
    // Every partial is exact field arithmetic. The ordered tile reduction
    // never changes with worker count and has no transcript side effects.
    launch_reduce(
        half.div_ceil(FOLD_TILE),
        |i| {
            let lo = i * FOLD_TILE;
            range(lo, (lo + FOLD_TILE).min(half))
        },
        |x, y| std::array::from_fn(|i| x[i].add(y[i])),
        [Fp2::ZERO; 3],
    )
}

fn shrink_later(values: &mut Vec<Fp2>, point: Fp2) {
    let half = values.len() / 2;
    if half < 2 * FOLD_TILE {
        return shrink(values, point);
    }
    let (dst, rhs) = values.split_at_mut(half);
    let rhs: &[Fp2] = rhs;
    launch_tiles(dst, FOLD_TILE, |i, tile| {
        let offset = i * FOLD_TILE;
        let right = &rhs[offset..offset + tile.len()];
        for (l, &r) in tile.iter_mut().zip(right) {
            *l = l.add(point.mul(r.sub(*l)));
        }
    });
    values.truncate(half);
}

#[derive(Clone)]
pub struct OpenedColumn {
    pub at: usize,
    pub column: Column,
}

#[derive(Clone)]
pub struct LaterRung {
    pub next_root: Digest,
    pub fold: FoldProof,
    pub columns: Vec<OpenedColumn>,
}

#[derive(Clone)]
pub struct BaseColumn {
    pub at: usize,
    pub data: Column,
    pub mask: Column,
}

#[derive(Clone)]
pub struct BaseProof {
    pub mask_root: Digest,
    pub mask_target: Fp2,
    /// Only the independently masked linear responses are public.
    pub message_response: Vec<Fp2>,
    pub pad_response: Vec<Fp2>,
    pub columns: Vec<BaseColumn>,
}

fn base_start(
    shape: Shape,
    batch: &SwitchBatch,
    root: &Digest,
    mask_root: &Digest,
    mask_target: Fp2,
) -> Result<(Transcript, Fp2), Error> {
    if shape.role != Role::W4
        || shape.rows != 1
        || batch.rows != 1
        || batch.width != shape.width
        || batch.weights.len() != shape.width
    {
        return Err(Error::Geometry);
    }
    if !canonical(mask_target) {
        return Err(Error::NonCanonical);
    }
    let mut tr = batch.transcript();
    shape.absorb(&mut tr, b"b6b-base-geometry");
    tr.absorb(b"b6b-base-data-root", root);
    tr.absorb(b"b6b-base-independent-mask-root", mask_root);
    tr.absorb_fp2(b"b6b-base-targets", &[batch.target, mask_target]);
    let lambda = bat::draw_field(&mut tr, batch.allow_zero)?;
    Ok((tr, lambda))
}

fn base_positions(
    tr: &mut Transcript,
    shape: Shape,
    message: &[Fp2],
    pads: &[Fp2],
) -> Result<Vec<usize>, Error> {
    if message.len() != shape.width || pads.len() != shape.pads {
        return Err(Error::Geometry);
    }
    if message.iter().chain(pads).copied().any(|x| !canonical(x)) {
        return Err(Error::NonCanonical);
    }
    tr.absorb_fp2(b"b6b-base-masked-message", message);
    tr.absorb_fp2(b"b6b-base-masked-pads", pads);
    Ok(tr.challenge_indices(shape.checks, shape.domain()))
}

fn dot(c: &[Fp2], v: &[Fp2]) -> Fp2 {
    c.iter()
        .zip(v)
        .fold(Fp2::ZERO, |s, (&x, &y)| s.add(x.mul(y)))
}

fn prove_base(
    shape: Shape,
    data: &ProverSwitch,
    batch: &SwitchBatch,
    ntt: &NttTables,
    coins: &mut Coins,
) -> Result<(BaseProof, Transcript), Error> {
    if data.oracle.shape != shape {
        return Err(Error::Geometry);
    }
    let (message, pads) = data.witness.row(0)?;
    if dot(&batch.weights, message) != batch.target {
        return Err(Error::Terminal);
    }
    let dm: Vec<_> = (0..shape.width).map(|_| coins.extension()).collect();
    let dp: Vec<_> = (0..shape.pads).map(|_| coins.extension()).collect();
    let masking = Oracle::commit(
        Shape {
            role: Role::BaseMask,
            ..shape
        },
        |r, c| lane(dm[c], r),
        |r, c| lane(dp[c], r),
        ntt,
        coins,
    )?;
    let mask_root = masking.root();
    let mask_target = dot(&batch.weights, &dm);
    let (mut tr, lambda) = base_start(shape, batch, &data.oracle.root(), &mask_root, mask_target)?;
    let response = |v: &[Fp2], m: &[Fp2]| -> Vec<Fp2> {
        v.iter()
            .zip(m)
            .map(|(&x, &r)| r.add(x.mul(lambda)))
            .collect()
    };
    let message_response = response(message, &dm);
    let pad_response = response(pads, &dp);
    let columns = base_positions(&mut tr, shape, &message_response, &pad_response)?
        .into_iter()
        .map(|at| BaseColumn {
            at,
            data: data.oracle.open(at),
            mask: masking.open(at),
        })
        .collect();
    Ok((
        BaseProof {
            mask_root,
            mask_target,
            message_response,
            pad_response,
            columns,
        },
        tr,
    ))
}

fn verify_base(
    shape: Shape,
    root: &Digest,
    batch: &SwitchBatch,
    proof: &BaseProof,
) -> Result<Transcript, Error> {
    let (mut tr, lambda) = base_start(shape, batch, root, &proof.mask_root, proof.mask_target)?;
    let positions = base_positions(&mut tr, shape, &proof.message_response, &proof.pad_response)?;
    if positions.len() != proof.columns.len() {
        return Err(Error::Geometry);
    }
    let expected = proof.mask_target.add(batch.target.mul(lambda));
    if expected != dot(&batch.weights, &proof.message_response) {
        return Err(Error::Terminal);
    }
    launch_ordered_checks(positions.len(), |i| {
        let (at, opened) = (positions[i], &proof.columns[i]);
        if at != opened.at {
            return Err(Error::Authentication);
        }
        authenticate(shape, root, at, &opened.data)?;
        authenticate(
            Shape {
                role: Role::BaseMask,
                ..shape
            },
            &proof.mask_root,
            at,
            &opened.mask,
        )?;
        let d = Fp2::new(opened.data.words[0], opened.data.words[1]);
        let m = Fp2::new(opened.mask.words[0], opened.mask.words[1]);
        let result = generator_at(
            &proof.message_response,
            &proof.pad_response,
            shape.code_log,
            at,
        )?;
        if d.mul(lambda).add(m) != result {
            return Err(Error::Terminal);
        }
        Ok(())
    })?;
    Ok(tr)
}

#[derive(Clone)]
pub struct TowerProof {
    pub first: Rung,
    pub second: LaterRung,
    pub third: LaterRung,
    pub base: BaseProof,
}

/// Configured by the verifier. The expected statement, source roots and
/// admitted source claims are not supplied by this proof.
pub struct Tower {
    first: Geometry,
    second: Transition,
    third: Transition,
    allow_zero: bool,
}

/// Opaque, profile-selected commitment shapes for the wire adapter. Shape
/// fields can be read but not constructed or mutated by receipt decoding.
#[derive(Clone, Copy)]
pub struct WireShapes {
    pub a: Shape,
    pub h: Shape,
    pub w2: Shape,
    pub w3: Shape,
    pub w4: Shape,
    pub base_mask: Shape,
    /// Sumcheck round lengths for the first, second and third folds.
    pub fold_rounds: [usize; 3],
}

impl Tower {
    pub fn new(first: Geometry, w3: Code, w4: Code) -> Result<Self, Error> {
        let second = Transition::new(first.w2, Role::W3, w3)?;
        let third = Transition::new(second.next, Role::W4, w4)?;
        if third.next.rows != 1 {
            return Err(Error::Geometry);
        }
        Ok(Self {
            first,
            second,
            third,
            allow_zero: false,
        })
    }

    /// For a separately named revision whose per-attempt allowance includes
    /// degenerate tower draws. The default keeps the /1 refusal policy.
    pub fn allow_zero_draws(mut self) -> Self {
        self.allow_zero = true;
        self
    }

    /// [D109] Select the leaf-hashing rule across every oracle in this tower.
    pub fn with_leaf_rule(mut self, leaf_rule: zkp_core::hashtag::LeafRule) -> Self {
        self.first = self.first.with_leaf_rule(leaf_rule);
        self.second = self.second.with_leaf_rule(leaf_rule);
        self.third = self.third.with_leaf_rule(leaf_rule);
        self
    }

    pub fn source_geometry(&self) -> &Geometry {
        &self.first
    }

    pub fn wire_shapes(&self) -> WireShapes {
        let (a, h, w2) = self.first.first_shapes();
        let w3 = self.second.next;
        let w4 = self.third.next;
        WireShapes {
            a,
            h,
            w2,
            w3,
            w4,
            base_mask: Shape {
                role: Role::BaseMask,
                ..w4
            },
            fold_rounds: [
                self.first.first_fold_rounds(),
                w2.row_variables(),
                w3.row_variables(),
            ],
        }
    }

    /// Full-path byte accounting for the typed proof, before the caller's
    /// envelope and canonical Merkle frontier encoding. Source A/H roots
    /// are part of the caller's prefix rather than this payload.
    pub fn ordinary_payload_bytes(&self) -> u128 {
        let first = self.first.a.checks as u128 * self.first.old_position_bytes() as u128
            + 16 * self.first.mask_words as u128
            + 32;
        let later = |t: &Transition| {
            let s = t.source;
            let column = 8 + 32 + 32 * s.code_log as u128 + 8 * s.physical_rows().unwrap() as u128;
            32 + 16 * s.fold_mask_words() as u128 + s.checks as u128 * column
        };
        let base = self.third.next;
        let two_trees =
            8 + 2 * (32 + 32 * base.code_log as u128 + 8 * base.physical_rows().unwrap() as u128);
        first
            + later(&self.second)
            + later(&self.third)
            + 32
            + 16
            + 16 * (base.width + base.pads) as u128
            + base.checks as u128 * two_trees
    }

    fn context(&self, parent: Digest) -> Digest {
        let tag = HashTag::for_profile(OPENING_PROFILE);
        let mut tr =
            Transcript::new_tagged(b"b6b-native-tower-plan", *tag.transcript_key().unwrap());
        tr.absorb(b"b6b-tower-parent", &parent);
        self.second.next.absorb(&mut tr, b"b6b-tower-w3-geometry");
        self.third.next.absorb(&mut tr, b"b6b-tower-w4-geometry");
        tr.state()
    }

    pub fn prove(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<TowerProof, Error> {
        Ok(self
            .prove_inner_with(
                batch,
                parent,
                a,
                h,
                ntt,
                coins,
                &super::CpuWideRowEncoder,
                &super::CpuTiledRowEncoder,
                &super::CpuRowFoldBackend,
            )?
            .0)
    }

    pub fn prove_with(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn super::WideRowEncoder,
    ) -> Result<TowerProof, Error> {
        Ok(self
            .prove_inner_with(
                batch,
                parent,
                a,
                h,
                ntt,
                coins,
                encoder,
                encoder,
                &super::CpuRowFoldBackend,
            )?
            .0)
    }

    pub fn prove_with_bat(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn super::WideRowEncoder,
        bat_encoder: &dyn super::WideRowEncoder,
    ) -> Result<TowerProof, Error> {
        Ok(self
            .prove_inner_with(
                batch,
                parent,
                a,
                h,
                ntt,
                coins,
                encoder,
                bat_encoder,
                &super::CpuRowFoldBackend,
            )?
            .0)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn prove_with_backends(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn super::WideRowEncoder,
        bat_encoder: &dyn super::WideRowEncoder,
        first_fold: &dyn super::RowFoldBackend,
    ) -> Result<TowerProof, Error> {
        Ok(self
            .prove_inner_with(
                batch,
                parent,
                a,
                h,
                ntt,
                coins,
                encoder,
                bat_encoder,
                first_fold,
            )?
            .0)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn prove_with_all_backends(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn super::WideOracleCommitter,
        bat_encoder: &dyn super::WideRowEncoder,
        first_fold: &dyn super::RowFoldBackend,
    ) -> Result<TowerProof, Error> {
        Ok(self
            .prove_inner_with_committer(
                batch,
                parent,
                a,
                h,
                ntt,
                coins,
                committer,
                bat_encoder,
                first_fold,
            )?
            .0)
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_inner_with(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn super::WideRowEncoder,
        bat_encoder: &dyn super::WideRowEncoder,
        first_fold: &dyn super::RowFoldBackend,
    ) -> Result<(TowerProof, Transcript), Error> {
        let parent = self.context(parent);
        let (first, w2) = self
            .first
            .prove_first_with_fold(batch, parent, a, h, ntt, coins, encoder, first_fold)?;
        self.prove_after_first(
            batch,
            parent,
            a.root(),
            h.root(),
            first,
            w2,
            ntt,
            coins,
            bat_encoder,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_inner_with_committer(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn super::WideOracleCommitter,
        bat_encoder: &dyn super::WideRowEncoder,
        first_fold: &dyn super::RowFoldBackend,
    ) -> Result<(TowerProof, Transcript), Error> {
        let parent = self.context(parent);
        let (first, w2) = self.first.prove_first_with_committer(
            batch, parent, a, h, ntt, coins, committer, first_fold,
        )?;
        self.prove_after_first(
            batch,
            parent,
            a.root(),
            h.root(),
            first,
            w2,
            ntt,
            coins,
            bat_encoder,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_inner_owned_with_committer(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: CommittedSource<'_>,
        h: CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn super::WideOracleCommitter,
        bat_encoder: &dyn super::WideRowEncoder,
        first_fold: &dyn super::RowFoldBackend,
    ) -> Result<(TowerProof, Transcript), Error> {
        let parent = self.context(parent);
        let a_root = a.root();
        let h_root = h.root();
        let (first, w2) = self.first.prove_first_with_committer(
            batch, parent, &a, &h, ntt, coins, committer, first_fold,
        )?;
        // Drop A and H source commitments immediately after the first rung
        // finishes opening them (~2,240 MiB/lane on /2) before BAT and later rungs.
        drop(a);
        drop(h);
        self.prove_after_first(
            batch,
            parent,
            a_root,
            h_root,
            first,
            w2,
            ntt,
            coins,
            bat_encoder,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_after_first(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a_root: Digest,
        h_root: Digest,
        first: Rung,
        w2: ProverSwitch,
        ntt: &NttTables,
        coins: &mut Coins,
        bat_encoder: &dyn super::WideRowEncoder,
    ) -> Result<(TowerProof, Transcript), Error> {
        let b2 = self
            .first
            .replay_first(batch, parent, a_root, h_root, &first)?
            .batch_next_with(ntt, bat_encoder)?;
        let (second, w3) = self.second.prove(&w2, &b2, ntt, coins)?;
        drop(w2);
        let b3 = self.second.replay(&first.w2_root, &b2, &second, ntt)?;
        drop(b2);
        let (third, w4) = self.third.prove(&w3, &b3, ntt, coins)?;
        drop(w3);
        let b4 = self.third.replay(&second.next_root, &b3, &third, ntt)?;
        drop(b3);
        let (base, terminal) = prove_base(self.third.next, &w4, &b4, ntt, coins)?;
        Ok((
            TowerProof {
                first,
                second,
                third,
                base,
            },
            terminal,
        ))
    }

    /// Verify the complete PCS tower, not the surrounding classifier or
    /// its real slot proofs. The caller supplies those expected inputs.
    pub fn verify(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a_root: Digest,
        h_root: Digest,
        proof: &TowerProof,
        ntt: &NttTables,
    ) -> Result<(), Error> {
        self.verify_inner_with(batch, parent, a_root, h_root, proof, ntt, None)?;
        Ok(())
    }

    /// Opt-in verifier entry point that runs `batch_next`'s two forward NTTs
    /// through an external [`WideRowEncoder`]; [`Self::verify`] stays on CPU.
    pub fn verify_with(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a_root: Digest,
        h_root: Digest,
        proof: &TowerProof,
        ntt: &NttTables,
        bat_encoder: &dyn super::WideRowEncoder,
    ) -> Result<(), Error> {
        self.verify_inner_with(batch, parent, a_root, h_root, proof, ntt, Some(bat_encoder))?;
        Ok(())
    }

    fn verify_inner_with(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a_root: Digest,
        h_root: Digest,
        proof: &TowerProof,
        ntt: &NttTables,
        bat_encoder: Option<&dyn super::WideRowEncoder>,
    ) -> Result<Transcript, Error> {
        let parent = self.context(parent);
        let b2 = self
            .first
            .replay_first(batch, parent, a_root, h_root, &proof.first)?
            .batch_next_using(ntt, bat_encoder)?;
        let b3 = self
            .second
            .replay(&proof.first.w2_root, &b2, &proof.second, ntt)?;
        drop(b2);
        let b4 = self
            .third
            .replay(&proof.second.next_root, &b3, &proof.third, ntt)?;
        drop(b3);
        verify_base(self.third.next, &proof.third.next_root, &b4, &proof.base)
    }

    /// Resume the live classifier transcript after source opening proof.
    /// The caller has already absorbed A, the LogUp draws, H, and the
    /// verified slot evidence. Neither a failed opening nor an unchecked
    /// proof may move the parent transcript.
    pub fn prove_attached(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<TowerProof, Error> {
        self.prove_attached_with_bat(
            claims,
            outer,
            a,
            h,
            ntt,
            coins,
            &super::CpuWideRowEncoder,
            &super::CpuTiledRowEncoder,
        )
    }

    pub fn prove_attached_with(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn super::WideRowEncoder,
    ) -> Result<TowerProof, Error> {
        self.prove_attached_with_bat(claims, outer, a, h, ntt, coins, encoder, encoder)
    }

    pub fn prove_attached_with_bat(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn super::WideRowEncoder,
        bat_encoder: &dyn super::WideRowEncoder,
    ) -> Result<TowerProof, Error> {
        self.prove_attached_with_backends(
            claims,
            outer,
            a,
            h,
            ntt,
            coins,
            encoder,
            bat_encoder,
            &super::CpuRowFoldBackend,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn prove_attached_with_backends(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn super::WideRowEncoder,
        bat_encoder: &dyn super::WideRowEncoder,
        first_fold: &dyn super::RowFoldBackend,
    ) -> Result<TowerProof, Error> {
        let mut trial = Transcript::try_clone_state(outer).ok_or(Error::CallerState)?;
        let bound = claims.bind_with_zero_policy(&mut trial, a.root(), h.root(), self.allow_zero)?;
        let (proof, terminal) = self.prove_inner_with(
            &bound.batch,
            bound.parent,
            a,
            h,
            ntt,
            coins,
            encoder,
            bat_encoder,
            first_fold,
        )?;
        absorb_terminal(&mut trial, &terminal);
        *outer = trial;
        Ok(proof)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn prove_attached_with_all_backends(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn super::WideOracleCommitter,
        bat_encoder: &dyn super::WideRowEncoder,
        first_fold: &dyn super::RowFoldBackend,
    ) -> Result<TowerProof, Error> {
        let mut trial = Transcript::try_clone_state(outer).ok_or(Error::CallerState)?;
        let bound = claims.bind_with_zero_policy(&mut trial, a.root(), h.root(), self.allow_zero)?;
        let (proof, terminal) = self.prove_inner_with_committer(
            &bound.batch,
            bound.parent,
            a,
            h,
            ntt,
            coins,
            committer,
            bat_encoder,
            first_fold,
        )?;
        absorb_terminal(&mut trial, &terminal);
        *outer = trial;
        Ok(proof)
    }

    /// Owned variant of [`Self::prove_attached_with_all_backends`] that drops
    /// `a` and `h` immediately after the first rung opens them, avoiding host
    /// overlap with BAT and later rungs while producing identical proof bytes,
    /// transcript state, and RNG advancement.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_attached_owned_with_all_backends(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a: CommittedSource<'_>,
        h: CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn super::WideOracleCommitter,
        bat_encoder: &dyn super::WideRowEncoder,
        first_fold: &dyn super::RowFoldBackend,
    ) -> Result<TowerProof, Error> {
        let mut trial = Transcript::try_clone_state(outer).ok_or(Error::CallerState)?;
        let bound = claims.bind_with_zero_policy(&mut trial, a.root(), h.root(), self.allow_zero)?;
        let (proof, terminal) = self.prove_inner_owned_with_committer(
            &bound.batch,
            bound.parent,
            a,
            h,
            ntt,
            coins,
            committer,
            bat_encoder,
            first_fold,
        )?;
        absorb_terminal(&mut trial, &terminal);
        *outer = trial;
        Ok(proof)
    }

    pub fn verify_attached(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a_root: Digest,
        h_root: Digest,
        proof: &TowerProof,
        ntt: &NttTables,
    ) -> Result<(), Error> {
        self.verify_attached_using(claims, outer, a_root, h_root, proof, ntt, None)
    }

    pub fn verify_attached_with(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a_root: Digest,
        h_root: Digest,
        proof: &TowerProof,
        ntt: &NttTables,
        bat_encoder: &dyn super::WideRowEncoder,
    ) -> Result<(), Error> {
        self.verify_attached_using(claims, outer, a_root, h_root, proof, ntt, Some(bat_encoder))
    }

    fn verify_attached_using(
        &self,
        claims: &SourceClaims,
        outer: &mut Transcript,
        a_root: Digest,
        h_root: Digest,
        proof: &TowerProof,
        ntt: &NttTables,
        bat_encoder: Option<&dyn super::WideRowEncoder>,
    ) -> Result<(), Error> {
        let mut trial = Transcript::try_clone_state(outer).ok_or(Error::CallerState)?;
        let bound = claims.bind_with_zero_policy(&mut trial, a_root, h_root, self.allow_zero)?;
        let terminal =
            self.verify_inner_with(&bound.batch, bound.parent, a_root, h_root, proof, ntt, bat_encoder)?;
        absorb_terminal(&mut trial, &terminal);
        *outer = trial;
        Ok(())
    }
}

fn absorb_terminal(parent: &mut Transcript, terminal: &Transcript) {
    parent.absorb(b"b6b-checked-tower-terminal", &terminal.state());
    parent.absorb_u64(b"b6b-checked-tower-draws", terminal.counter());
}

#[cfg(test)]
mod d101_fold_checks {
    use super::*;

    #[test]
    fn later_fold_tiles_match_the_original_loop_across_round_boundaries() {
        let fe = |i: usize| Fp2::new(
            crate::field::Fp::new((i as u64).wrapping_mul(0x9e37_79b1_85eb_ca87)),
            crate::field::Fp::new((i as u64).wrapping_mul(0xa781_a312_df8f_7939)),
        );
        let size = 8 * FOLD_TILE;
        let mut coefficient: Vec<_> = (0..size).map(|i| fe(2 * i + 1)).collect();
        let mut values: Vec<_> = (0..size).map(|i| fe(3 * i + 102)).collect();
        let (mut c_ref, mut v_ref) = (coefficient.clone(), values.clone());
        for round in 0..8 {
            let half = c_ref.len() / 2;
            let mut expected = [Fp2::ZERO; 3];
            for i in 0..half {
                let (c, v) = (c_ref[i], v_ref[i]);
                let dc = c_ref[i + half].sub(c);
                let dv = v_ref[i + half].sub(v);
                expected[0] = expected[0].add(c.mul(v));
                expected[1] = expected[1].add(dc.mul(v)).add(c.mul(dv));
                expected[2] = expected[2].add(dc.mul(dv));
            }
            assert_eq!(product_round(&coefficient, &values), expected, "round {round}");
            let r = fe(round + 1);
            shrink(&mut c_ref, r);
            shrink(&mut v_ref, r);
            shrink_later(&mut coefficient, r);
            shrink_later(&mut values, r);
            assert_eq!(coefficient, c_ref);
            assert_eq!(values, v_ref);
        }
    }
}
