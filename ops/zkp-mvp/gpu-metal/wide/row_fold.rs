//! The masked first B6b row fold and its code-switch arithmetic.
//!
//! Replay yields a *pending claim*. It is not an opening verifier. The
//! caller must bind the exact next commitment, check the old column
//! authentications, and prove the carried claim about the next commitment.

use super::{canonical, eq, Claim, ClaimKind, Layout, RowUnion};
use crate::field::{Fp, Fp2, P};

mod round_kernel;
pub mod switch;
#[cfg(feature = "native")]
pub mod native;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FoldError {
    Geometry,
    NonCanonical,
    DegenerateChallenge,
    ProverSum,
    ClaimSchedule,
    PadBudget,
}

/// Implemented by the eventual native, profile-tagged transcript. Callers
/// enter with the source schedule and BAT draws already bound.
pub trait Channel {
    fn absorb(&mut self, label: &[u8], words: &[u8]);
    fn draw(&mut self) -> Fp2;
}

#[derive(Clone, Copy)]
pub struct Published<'a> {
    pub claim: &'a Claim,
    pub value: Fp2,
    /// Source BAT draw, not supplied by the proof.
    pub weight: Fp2,
}

struct Weighted<'a> {
    row: usize,
    column: usize,
    point: Option<&'a [Fp2]>,
    len: usize,
    coefficient: Fp2,
}

pub struct Batch<'a> {
    union: RowUnion,
    extent: usize,
    width: usize,
    k: usize,
    targets: Fp2,
    terms: Vec<Weighted<'a>>,
    allow_zero: bool,
}

impl<'a> Batch<'a> {
    pub fn new(
        union: RowUnion,
        a: &[Published<'a>],
        h: &[Published<'a>],
    ) -> Result<Self, FoldError> {
        Self::with_zero_policy(union, a, h, false)
    }

    fn with_zero_policy(
        union: RowUnion,
        a: &[Published<'a>],
        h: &[Published<'a>],
        allow_zero: bool,
    ) -> Result<Self, FoldError> {
        if a.is_empty() || h.is_empty() {
            return Err(FoldError::Geometry);
        }
        audit_claims(union.a, a, false)?;
        audit_claims(union.h, h, true)?;
        let extent = union
            .rows
            .checked_next_power_of_two()
            .ok_or(FoldError::Geometry)?;
        let k = extent.trailing_zeros() as usize;
        let width = 1usize << union.a.width_log;
        if 1 + 2 * k > width || extent.checked_mul(width).is_none() {
            return Err(FoldError::Geometry);
        }
        let mut targets = Fp2::ZERO;
        let mut terms = Vec::new();
        for (shape, base, claims) in [(union.a, 0, a), (union.h, union.a.rows, h)] {
            for p in claims {
                if p.claim.layout != shape {
                    return Err(FoldError::Geometry);
                }
                if !(canonical(p.value) && canonical(p.weight)) {
                    return Err(FoldError::NonCanonical);
                }
                if !allow_zero && p.weight.is_zero() {
                    return Err(FoldError::DegenerateChallenge);
                }
                targets = targets.add(p.weight.mul(p.value));
                for t in &p.claim.terms {
                    terms.push(Weighted {
                        row: base + t.row,
                        column: t.column,
                        len: 1 << t.log,
                        point: t.point.as_deref(),
                        coefficient: p.weight.mul(t.coefficient),
                    });
                }
            }
        }
        Ok(Self {
            union,
            extent,
            width,
            k,
            targets,
            terms,
            allow_zero,
        })
    }

    /// Coefficients of <C(X),M(X)> summed over the remaining Boolean rows.
    /// Keep C sparse: a source term contributes only to its own dyadic
    /// columns and one row in the remaining domain. Never expand C into
    /// an A/H-sized field matrix.
    fn round(&self, prefix: &[Fp2], word: impl Fn(usize, usize) -> Fp2 + Sync) -> [Fp2; 3] {
        use round_kernel::{add_partials, round_tile, TERMS_PER_TILE};
        let half = self.extent >> (prefix.len() + 1);
        let n_tiles = self.terms.len().div_ceil(TERMS_PER_TILE);
        let body = |i: usize| {
            let start = i * TERMS_PER_TILE;
            let end = (start + TERMS_PER_TILE).min(self.terms.len());
            round_tile(&self.terms[start..end], prefix, half, &word)
        };
        #[cfg(feature = "native")]
        {
            zkp_core::kernel::launch_reduce(n_tiles, body, add_partials, [Fp2::ZERO; 3])
        }
        // The dependency-free algebra harness has no Rayon or prover. It
        // reads the same fixed tiles and uses the same arithmetic body.
        #[cfg(not(feature = "native"))]
        {
            (0..n_tiles).map(body).fold([Fp2::ZERO; 3], add_partials)
        }
    }

    /// Evaluate the terminal linear functional on a proposed carry.
    /// The carry is a private witness or belonging to a later *verified*
    /// commitment. Do not reveal it to replay or serialize it in the proof.
    pub fn evaluate_carry(
        &self,
        pending: &Pending,
        message: &[Fp2],
        mask: &[Fp2],
    ) -> Result<Fp2, FoldError> {
        if pending.point.len() != self.k || message.len() != self.width {
            return Err(FoldError::Geometry);
        }
        if message.iter().copied().any(|x| !canonical(x)) {
            return Err(FoldError::NonCanonical);
        }
        let u = Mask::new(self.k, mask)?;
        let mut c_dot = Fp2::ZERO;
        for t in &self.terms {
            let words = &message[t.column..t.column + t.len];
            let v = match t.point {
                Some(point) => mle_read(point, 0, &mut |i| words[i]),
                None => words.iter().fold(Fp2::ZERO, |s, &x| s.add(x)),
            };
            c_dot = c_dot.add(t.coefficient.mul(eq(&pending.point, t.row)).mul(v));
        }
        Ok(pending.epsilon.mul(c_dot).add(u.prefix(&pending.point)))
    }

    /// Decode each coordinate's sparse weight against a point, for a later
    /// switch BAT to combine with generator claims. This never includes
    /// source pads, since the original slot claims touch messages only.
    pub fn coefficient_at(&self, pending: &Pending, column: usize) -> Result<Fp2, FoldError> {
        if pending.point.len() != self.k || column >= self.width {
            return Err(FoldError::Geometry);
        }
        Ok(self
            .terms
            .iter()
            .fold(Fp2::ZERO, |sum, t| {
                if !(t.column..t.column + t.len).contains(&column) {
                    return sum;
                }
                let c = t
                    .point
                    .map_or(Fp2::ONE, |point| eq(point, column - t.column));
                sum.add(t.coefficient.mul(eq(&pending.point, t.row)).mul(c))
            })
            .mul(pending.epsilon))
    }

    /// Fold one A/H column after the caller has authenticated it against
    /// the old source roots at the verifier-selected common position.
    /// Every absent Boolean row contributes zero, never a proof word.
    pub fn fold_source_column(
        &self,
        pending: &Pending,
        a: &[Fp],
        h: &[Fp],
    ) -> Result<Fp2, FoldError> {
        if (a.len(), h.len(), pending.point.len()) != (self.union.a.rows, self.union.h.rows, self.k)
        {
            return Err(FoldError::Geometry);
        }
        if a.iter().chain(h).any(|v| v.0 >= P) {
            return Err(FoldError::NonCanonical);
        }
        Ok(a.iter().chain(h).enumerate().fold(Fp2::ZERO, |s, (i, &v)| {
            s.add(eq(&pending.point, i).mul_base(v))
        }))
    }
}

fn audit_claims(shape: Layout, claims: &[Published<'_>], h_balance: bool) -> Result<(), FoldError> {
    if Some(claims.len()) != shape.eval_sites.checked_add(usize::from(h_balance)) {
        return Err(FoldError::ClaimSchedule);
    }
    let mut sites = vec![false; shape.eval_sites];
    for (i, published) in claims.iter().enumerate() {
        if published.claim.layout != shape {
            return Err(FoldError::Geometry);
        }
        match published.claim.kind {
            ClaimKind::Site(site) if i < shape.eval_sites && site < shape.eval_sites => {
                if std::mem::replace(&mut sites[site], true) {
                    return Err(FoldError::ClaimSchedule);
                }
            }
            ClaimKind::Sum
                if h_balance && i == shape.eval_sites && published.value == Fp2::ZERO =>
            {
                ()
            }
            _ => return Err(FoldError::ClaimSchedule),
        }
    }
    Ok(())
}

fn mle_read(point: &[Fp2], base: usize, read: &mut dyn FnMut(usize) -> Fp2) -> Fp2 {
    match point.split_first() {
        None => read(base),
        Some((&x, tail)) => {
            let l = mle_read(tail, base, read);
            let r = mle_read(tail, base + (1 << tail.len()), read);
            l.add(x.mul(r.sub(l)))
        }
    }
}

fn p2(log: usize) -> Fp2 {
    Fp2::from_base(Fp::new(2).pow(log as u64))
}

/// U(x) = c + Σ (a_i x_i + b_i x_i²).  The caller samples exactly 2k+1
/// independent extension words and binds them in a fresh hiding oracle.
/// At fixed challenges the compressed mask messages and initial sum are
/// an invertible map of these words, proved by the triangular recovery.
struct Mask<'a> {
    k: usize,
    row: &'a [Fp2],
}

impl<'a> Mask<'a> {
    fn new(k: usize, row: &'a [Fp2]) -> Result<Self, FoldError> {
        if row.len() != 1 + 2 * k {
            return Err(FoldError::Geometry);
        }
        if row.iter().copied().any(|x| !canonical(x)) {
            return Err(FoldError::NonCanonical);
        }
        Ok(Self { k, row })
    }

    fn pair(&self, i: usize) -> (Fp2, Fp2) {
        (self.row[1 + 2 * i], self.row[2 + 2 * i])
    }

    fn prefix(&self, prefix: &[Fp2]) -> Fp2 {
        prefix.iter().enumerate().fold(self.row[0], |s, (i, &x)| {
            let (a, b) = self.pair(i);
            s.add(x.mul(a.add(b.mul(x))))
        })
    }

    fn boolean_tail(&self, from: usize) -> Fp2 {
        (from..self.k).fold(Fp2::ZERO, |s, i| {
            let (a, b) = self.pair(i);
            s.add(a).add(b)
        })
    }

    fn total(&self) -> Fp2 {
        p2(self.k).mul(self.row[0]).add(
            p2(self.k)
                .mul_base(Fp::new(2).inv())
                .mul(self.boolean_tail(0)),
        )
    }

    fn round(&self, prefix: &[Fp2]) -> [Fp2; 3] {
        let i = prefix.len();
        let scale = p2(self.k - i - 1);
        let constant = scale.mul(self.prefix(prefix)).add(
            scale
                .mul_base(Fp::new(2).inv())
                .mul(self.boolean_tail(i + 1)),
        );
        let (a, b) = self.pair(i);
        [constant, scale.mul(a), scale.mul(b)]
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FoldProof {
    pub mask_sum: Fp2,
    /// Constant and quadratic coefficients. The linear term is uniquely
    /// determined by the incoming sum, and is not sent.
    pub rounds: Vec<[Fp2; 2]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Pending {
    point: Vec<Fp2>,
    epsilon: Fp2,
    pub target: Fp2,
}

impl Pending {
    pub fn point(&self) -> &[Fp2] {
        &self.point
    }
}

pub struct FoldedSource {
    pub message: Vec<Fp2>,
    pub pads: Vec<Fp2>,
}

pub struct Source<'a> {
    pub a_message: &'a [Fp],
    pub h_message: &'a [Fp],
    pub a_pads: &'a [Fp],
    pub h_pads: &'a [Fp],
}

#[derive(Clone, Copy)]
pub struct Roots {
    pub a: [u8; 32],
    pub h: [u8; 32],
    pub mask: [u8; 32],
}

#[derive(Clone, Copy)]
pub struct PadPolicy {
    pub words_per_row: usize,
    pub sample_count: usize,
}

/// Goldilocks uses little-endian canonical base words, real then imaginary.
fn absorb_fields(tr: &mut impl Channel, label: &[u8], values: &[Fp2]) {
    let mut bytes = Vec::with_capacity(16 * values.len());
    for value in values {
        bytes.extend_from_slice(&value.c0.to_bytes());
        bytes.extend_from_slice(&value.c1.to_bytes());
    }
    tr.absorb(label, &bytes);
}

fn start(
    batch: &Batch<'_>,
    policy: PadPolicy,
    roots: Roots,
    sum: Fp2,
    tr: &mut impl Channel,
) -> Result<(Fp2, Fp2), FoldError> {
    let pad = policy.words_per_row;
    if policy.sample_count == 0 || policy.sample_count > pad || pad > batch.width {
        return Err(FoldError::PadBudget);
    }
    if !canonical(sum) {
        return Err(FoldError::NonCanonical);
    }
    let mut shape = [0u8; 40];
    for (slot, count) in shape.chunks_exact_mut(8).zip([
        batch.union.a.rows,
        batch.union.h.rows,
        batch.width,
        pad,
        policy.sample_count,
    ]) {
        slot.copy_from_slice(&(count as u64).to_le_bytes());
    }
    tr.absorb(b"b6b-source-fold-shape", &shape);
    tr.absorb(b"b6b-source-fold-a", &roots.a);
    tr.absorb(b"b6b-source-fold-h", &roots.h);
    tr.absorb(b"b6b-source-fold-mask", &roots.mask);
    absorb_fields(tr, b"b6b-source-fold-target", &[batch.targets]);
    absorb_fields(tr, b"b6b-source-fold-mask-sum", &[sum]);
    let epsilon = tr.draw();
    if !canonical(epsilon) {
        return Err(FoldError::NonCanonical);
    }
    if !batch.allow_zero && epsilon.is_zero() {
        return Err(FoldError::DegenerateChallenge);
    }
    Ok((epsilon, sum.add(epsilon.mul(batch.targets))))
}

fn advance(msg: [Fp2; 2], target: Fp2, tr: &mut impl Channel) -> Result<(Fp2, Fp2), FoldError> {
    if msg.iter().copied().any(|v| !canonical(v)) {
        return Err(FoldError::NonCanonical);
    }
    absorb_fields(tr, b"b6b-source-fold-round", &msg);
    let x = tr.draw();
    if !canonical(x) {
        return Err(FoldError::NonCanonical);
    }
    let [constant, quadratic] = msg;
    let linear = target.sub(constant.double()).sub(quadratic);
    Ok((x, constant.add(x.mul(linear.add(x.mul(quadratic))))))
}

fn source_word(a: &[Fp], h: &[Fp], a_shape: Layout, row: usize, col: usize, width: usize) -> Fp2 {
    let v = if row < a_shape.rows {
        a.get(row * width + col)
    } else {
        h.get((row - a_shape.rows) * width + col)
    };
    Fp2::from_base(v.copied().unwrap_or(Fp::ZERO))
}

fn first_fold(
    half_rows: usize,
    width: usize,
    point: Fp2,
    mut word: impl FnMut(usize, usize) -> Fp2,
) -> Vec<Fp2> {
    let mut out = Vec::with_capacity(half_rows * width);
    for i in 0..half_rows {
        for j in 0..width {
            let l = word(i, j);
            let r = word(i + half_rows, j);
            out.push(l.add(point.mul(r.sub(l))));
        }
    }
    out
}

fn shrink(values: &mut Vec<Fp2>, point: Fp2) {
    let half = values.len() / 2;
    let (a, b) = values.split_at_mut(half);
    for (l, r) in a.iter_mut().zip(b) {
        *l = l.add(point.mul(r.sub(*l)));
    }
    values.truncate(half);
}

pub fn prove(
    batch: &Batch<'_>,
    policy: PadPolicy,
    source: Source<'_>,
    roots: Roots,
    mask: &[Fp2],
    tr: &mut impl Channel,
) -> Result<(FoldProof, Pending, FoldedSource), FoldError> {
    let (a, h) = (batch.union.a, batch.union.h);
    let pad = policy.words_per_row;
    if batch.k == 0
        || source.a_message.len() != a.capacity_words
        || source.h_message.len() != h.capacity_words
        || a.rows.checked_mul(pad) != Some(source.a_pads.len())
        || h.rows.checked_mul(pad) != Some(source.h_pads.len())
    {
        return Err(FoldError::Geometry);
    }
    if [
        source.a_message,
        source.h_message,
        source.a_pads,
        source.h_pads,
    ]
    .into_iter()
    .flatten()
    .any(|v| v.0 >= P)
    {
        return Err(FoldError::NonCanonical);
    }
    let u = Mask::new(batch.k, mask)?;
    let sum = u.total();
    let (epsilon, mut target) = start(batch, policy, roots, sum, tr)?;
    let mut proof = FoldProof {
        mask_sum: sum,
        rounds: Vec::with_capacity(batch.k),
    };
    let mut point = Vec::with_capacity(batch.k);
    let source_m = |r, c| source_word(source.a_message, source.h_message, a, r, c, batch.width);
    let source_p = |r, c| source_word(source.a_pads, source.h_pads, a, r, c, pad);
    let (mut message, mut pads) = (Vec::new(), Vec::new());
    for round in 0..batch.k {
        let q = if round == 0 {
            batch.round(&point, source_m)
        } else {
            batch.round(&point, |r, c| message[r * batch.width + c])
        };
        let mask_q = u.round(&point);
        let [c, l, s] = std::array::from_fn(|i| epsilon.mul(q[i]).add(mask_q[i]));
        if c.double().add(l).add(s) != target {
            return Err(FoldError::ProverSum);
        }
        let msg = [c, s];
        let (x, next) = advance(msg, target, tr)?;
        if round == 0 {
            message = first_fold(batch.extent / 2, batch.width, x, source_m);
            pads = first_fold(batch.extent / 2, pad, x, source_p);
        } else {
            shrink(&mut message, x);
            shrink(&mut pads, x);
        }
        point.push(x);
        proof.rounds.push(msg);
        target = next;
    }
    let pending = Pending {
        point,
        epsilon,
        target,
    };
    Ok((proof, pending, FoldedSource { message, pads }))
}

pub fn replay(
    batch: &Batch<'_>,
    policy: PadPolicy,
    roots: Roots,
    proof: &FoldProof,
    tr: &mut impl Channel,
) -> Result<Pending, FoldError> {
    if proof.rounds.len() != batch.k {
        return Err(FoldError::Geometry);
    }
    let (epsilon, mut target) = start(batch, policy, roots, proof.mask_sum, tr)?;
    let mut point = Vec::with_capacity(batch.k);
    for &round in &proof.rounds {
        let (x, next) = advance(round, target, tr)?;
        point.push(x);
        target = next;
    }
    Ok(Pending {
        point,
        epsilon,
        target,
    })
}

/// The pinned coefficient-form source row at one D59 coset position.
/// Used to link folded source pads to the next code-switch claim.
pub fn generator_at(
    message: &[Fp2],
    pads: &[Fp2],
    code_log: u32,
    index: usize,
) -> Result<Fp2, FoldError> {
    let n = message.len();
    let positions = 1usize.checked_shl(code_log).ok_or(FoldError::Geometry)?;
    let k = n
        .checked_add(pads.len())
        .and_then(|k| k.checked_add(2))
        .ok_or(FoldError::Geometry)?;
    if !n.is_power_of_two()
        || pads.is_empty()
        || k > positions
        || index >= positions
        || code_log > crate::field::TWO_ADICITY
    {
        return Err(FoldError::Geometry);
    }
    if message.iter().chain(pads).copied().any(|x| !canonical(x)) {
        return Err(FoldError::NonCanonical);
    }
    let z = Fp::new(crate::field::GENERATOR).mul(Fp::two_adic_root(code_log).pow(index as u64));
    let horner = |v: &[Fp2]| v.iter().rev().fold(Fp2::ZERO, |x, &c| x.mul_base(z).add(c));
    Ok(horner(message).add(horner(pads).mul_base(z.pow(n as u64).sub(Fp::ONE))))
}

#[cfg(test)]
mod tests;
