//! Batch the authenticated first-rung targets into one W2 data relation.
//! This prepares the next masked fold; it does not attest that W2 satisfies it.

use super::{
    Error, Fp, Fp2, GeneratorTarget, NttTables, PendingSwitch, Shape, Transcript, GENERATOR,
};
use crate::{eq, row_fold::FoldError};

pub struct SwitchBatch {
    pub(super) rows: usize,
    pub(super) width: usize,
    pub(super) weights: Vec<Fp2>,
    pub(super) target: Fp2,
    pub(super) transcript: Transcript,
}

impl SwitchBatch {
    pub fn row_weights(&self, row: usize) -> Option<&[Fp2]> {
        if row >= self.rows {
            return None;
        }
        let i = row * self.width;
        Some(&self.weights[i..i + self.width])
    }

    pub fn target(&self) -> Fp2 {
        self.target
    }

    pub fn transcript(&self) -> Transcript {
        Transcript::clone_state(&self.transcript)
    }
}

pub(super) fn nonzero(tr: &mut Transcript) -> Result<Fp2, Error> {
    let w = tr.challenge_fp2();
    if w.is_zero() {
        return Err(FoldError::DegenerateChallenge.into());
    }
    Ok(w)
}

/// Add one tensor without walking its bit vector separately per word.
fn add_eq(dst: &mut [Fp2], point: &[Fp2], scale: Fp2) {
    if let Some((&x, sub)) = point.split_first() {
        let (l, r) = dst.split_at_mut(dst.len() / 2);
        add_eq(l, sub, scale.mul(Fp2::ONE.sub(x)));
        add_eq(r, sub, scale.mul(x));
    } else {
        dst[0] = dst[0].add(scale);
    }
}

fn add_powers(dst: &mut [Fp2], z: Fp, mut power: Fp2) {
    for word in dst {
        *word = word.add(power);
        power = power.mul_base(z);
    }
}

pub(super) struct Draws {
    pub(super) scalar: Fp2,
    pub(super) target: Fp2,
    pairs: Vec<(usize, Fp2, Fp2)>,
}

pub(super) fn draws(
    tr: &mut Transcript,
    label: &[u8],
    target: Fp2,
    generators: &[GeneratorTarget],
) -> Result<Draws, Error> {
    tr.absorb(label, b"scalar,ordered-source-and-u");
    let scalar = nonzero(tr)?;
    let mut target = target.mul(scalar);
    let mut pairs = Vec::with_capacity(generators.len());
    for check in generators {
        let a = nonzero(tr)?;
        let u = nonzero(tr)?;
        target = target.add(a.mul(check.folded_source)).add(u.mul(check.u));
        pairs.push((check.at, a, u));
    }
    Ok(Draws {
        scalar,
        target,
        pairs,
    })
}

pub(super) fn zero_words<T: Clone>(count: usize, fill: T) -> Result<Vec<T>, Error> {
    let mut out = Vec::new();
    out.try_reserve_exact(count)
        .map_err(|_| Error::Allocation)?;
    out.resize(count, fill);
    Ok(out)
}

pub(super) fn generator_weights(
    source: Shape,
    mask_words: usize,
    next: Shape,
    draws: &Draws,
    ntt: &NttTables,
) -> Result<Vec<Fp2>, Error> {
    let n = source.width;
    let u_base = n + source.pads;
    let u_end = u_base + mask_words;
    let cells = next.rows * next.width;
    if ntt.max_log < source.code_log
        || u_end + source.pads > cells
        || draws.pairs.iter().any(|&(at, _, _)| at >= source.domain())
    {
        return Err(Error::Geometry);
    }
    let mut weights = zero_words(cells, Fp2::ZERO)?;
    let mut scratch = zero_words(source.domain(), Fp::ZERO)?;
    let coset = Fp::new(GENERATOR);
    for lane in 0..2 {
        scratch.fill(Fp::ZERO);
        for &(at, a, _) in &draws.pairs {
            let v = if lane == 0 { a.c0 } else { a.c1 };
            scratch[at] = scratch[at].add(v);
        }
        ntt.forward(&mut scratch);
        let mut h = Fp::ONE;
        for (dst, &word) in weights[..n].iter_mut().zip(&scratch) {
            let c = word.mul(h);
            if lane == 0 {
                dst.c0 = c;
            } else {
                dst.c1 = c;
            }
            h = h.mul(coset);
        }
    }
    drop(scratch);
    let omega = Fp::two_adic_root(source.code_log);
    for &(at, a, u) in &draws.pairs {
        let z = coset.mul(omega.pow(at as u64));
        let divisor = z.pow(n as u64).sub(Fp::ONE);
        add_powers(&mut weights[n..u_base], z, a.mul_base(divisor));
        add_powers(&mut weights[u_base..u_end], z, u);
        add_powers(
            &mut weights[u_end..u_end + source.pads],
            z,
            u.mul_base(divisor),
        );
    }
    Ok(weights)
}

pub(super) fn add_mask_target(dst: &mut [Fp2], point: &[Fp2], scalar: Fp2) {
    dst[0] = dst[0].add(scalar);
    for (i, &x) in point.iter().enumerate() {
        dst[1 + 2 * i] = dst[1 + 2 * i].add(scalar.mul(x));
        dst[2 + 2 * i] = dst[2 + 2 * i].add(scalar.mul(x.mul(x)));
    }
}

impl PendingSwitch<'_, '_, '_> {
    /// Draw one independent scalar for the fold target and two per ordered
    /// sample, only after replay has authenticated the A/H columns and bound
    /// every target to W2. Repeated positions accumulate in the generator
    /// coefficient NTT, but still get distinct transcript draws.
    ///
    /// The large coefficient range is computed with two NTTs of the sparse
    /// vector of sample weights, not by evaluating every sampled generator
    /// separately at each message coordinate. Only the W2-sized coefficient
    /// matrix is allocated. W2's fresh RS pads have zero weight.
    pub fn batch_next(&self, ntt: &NttTables) -> Result<SwitchBatch, Error> {
        let g = self.geometry;
        let mut tr = self.transcript();
        let draws = draws(
            &mut tr,
            b"b6b-w2-bat-weights",
            self.scalar_target(),
            &self.generators,
        )?;
        let mut weights = generator_weights(g.a, g.mask_words, g.w2, &draws, ntt)?;
        let scale = draws.scalar.mul(self.scalar.epsilon);
        for t in &self.batch.terms {
            let range = &mut weights[t.column..t.column + t.len];
            let w = scale.mul(t.coefficient).mul(eq(&self.scalar.point, t.row));
            if let Some(point) = t.point {
                add_eq(range, point, w);
            } else {
                for cell in range {
                    *cell = cell.add(w);
                }
            }
        }
        let u_base = g.a.width + g.a.pads;
        add_mask_target(&mut weights[u_base..], &self.scalar.point, draws.scalar);
        Ok(SwitchBatch {
            rows: g.w2.rows,
            width: g.w2.width,
            weights,
            target: draws.target,
            transcript: tr,
        })
    }
}
