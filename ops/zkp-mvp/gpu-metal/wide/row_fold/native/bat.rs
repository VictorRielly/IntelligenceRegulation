//! Batch the authenticated first-rung targets into one W2 data relation.
//! This prepares the next masked fold; it does not attest that W2 satisfies it.

use super::{
    Error, Fp, Fp2, GeneratorTarget, NttTables, PendingSwitch, Shape,
    Transcript, WideRowEncoder, GENERATOR,
};
use crate::{eq, row_fold::FoldError};

#[path = "bat_kernel.rs"]
mod bat_kernel;

pub struct SwitchBatch {
    pub(super) rows: usize,
    pub(super) width: usize,
    pub(super) weights: Vec<Fp2>,
    pub(super) target: Fp2,
    pub(super) transcript: Transcript,
    pub(super) allow_zero: bool,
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

pub(super) fn draw_field(tr: &mut Transcript, allow_zero: bool) -> Result<Fp2, Error> {
    let w = tr.challenge_fp2();
    if !allow_zero && w.is_zero() {
        return Err(FoldError::DegenerateChallenge.into());
    }
    Ok(w)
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
    allow_zero: bool,
) -> Result<Draws, Error> {
    tr.absorb(label, b"scalar,ordered-source-and-u");
    let scalar = draw_field(tr, allow_zero)?;
    let mut target = target.mul(scalar);
    let mut pairs = Vec::with_capacity(generators.len());
    for check in generators {
        let a = draw_field(tr, allow_zero)?;
        let u = draw_field(tr, allow_zero)?;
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
    generator_weights_with(source, mask_words, next, draws, ntt, None)
}

pub(super) fn generator_weights_with(
    source: Shape,
    mask_words: usize,
    next: Shape,
    draws: &Draws,
    ntt: &NttTables,
    encoder: Option<&dyn WideRowEncoder>,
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
    let domain = source.domain();
    let mut scratch = zero_words(2 * domain, Fp::ZERO)?;
    let coset = Fp::new(GENERATOR);
    bat_kernel::generator_message_with(
        &mut weights[..n],
        &mut scratch,
        source.code_log,
        &draws.pairs,
        ntt,
        coset,
        encoder,
    )?;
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
        self.batch_next_using(ntt, None)
    }

    /// Same W2 batching relation as [`Self::batch_next`], executing the two
    /// `2^source.code_log` forward NTTs through an optional [`WideRowEncoder`].
    pub fn batch_next_with(
        &self,
        ntt: &NttTables,
        encoder: &dyn WideRowEncoder,
    ) -> Result<SwitchBatch, Error> {
        self.batch_next_using(ntt, Some(encoder))
    }

    pub(super) fn batch_next_using(
        &self,
        ntt: &NttTables,
        encoder: Option<&dyn WideRowEncoder>,
    ) -> Result<SwitchBatch, Error> {
        let g = self.geometry;
        let mut tr = self.transcript();
        let draws = draws(
            &mut tr,
            b"b6b-w2-bat-weights",
            self.scalar_target(),
            &self.generators,
            self.batch.allow_zero,
        )?;
        let mut weights = generator_weights_with(g.a, g.mask_words, g.w2, &draws, ntt, encoder)?;
        let scale = draws.scalar.mul(self.scalar.epsilon);
        let terms: Vec<_> = self.batch.terms.iter().map(|t| bat_kernel::Term {
            column: t.column,
            len: t.len,
            point: t.point,
            amount: scale.mul(t.coefficient).mul(eq(&self.scalar.point, t.row)),
        }).collect();
        let installed = (g.a.rows, g.h.rows, g.a.width, g.h.width, self.batch.extent, g.row_variables)
            == (36, 40, 1 << 20, 1 << 20, 128, 7);
        if !(installed && bat_kernel::try_add_grouped_terms(&mut weights[..g.a.width], &terms)) {
            bat_kernel::add_terms(&mut weights[..g.a.width], &terms);
        }
        let u_base = g.a.width + g.a.pads;
        add_mask_target(&mut weights[u_base..], &self.scalar.point, draws.scalar);
        Ok(SwitchBatch {
            rows: g.w2.rows,
            width: g.w2.width,
            weights,
            target: draws.target,
            transcript: tr,
            allow_zero: self.batch.allow_zero,
        })
    }
}

pub(super) fn batch_from_source(
    source: Shape, mask_words: usize, next: Shape, batch: &super::Batch<'_>,
    scalar: &super::Pending, generators: &[GeneratorTarget], mut tr: Transcript,
    label: &[u8], ntt: &NttTables,
) -> Result<SwitchBatch, Error> {
    let draws = draws(
        &mut tr,
        label,
        scalar.target,
        generators,
        batch.allow_zero,
    )?;
    let mut weights = generator_weights(source, mask_words, next, &draws, ntt)?;
    let scale = draws.scalar.mul(scalar.epsilon);
    let terms: Vec<_> = batch.terms.iter().map(|t| bat_kernel::Term {
        column: t.column,
        len: t.len,
        point: t.point,
        amount: scale.mul(t.coefficient).mul(eq(&scalar.point, t.row)),
    }).collect();
    bat_kernel::add_terms(&mut weights[..source.width], &terms);
    let u_base = source.width + source.pads;
    add_mask_target(&mut weights[u_base..], &scalar.point, draws.scalar);
    Ok(SwitchBatch {
        rows: next.rows,
        width: next.width,
        weights,
        target: draws.target,
        transcript: tr,
        allow_zero: batch.allow_zero,
    })
}


#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Geometry, PadPolicy, Role};
    use super::super::super::{Batch, Pending, Weighted};
    use crate::{Layout, RowUnion};

    #[test]
    fn t5_paired_off_geometry_and_later_source_dispatch_only_to_legacy() {
        let width = 1 << 12;
        let layout = Layout::new(12, width, 0).unwrap();
        let union = RowUnion::new(layout, layout).unwrap();
        let policy = PadPolicy { words_per_row: 1, sample_count: 1 };
        let geo = Geometry::from_layouts(union, policy, 13, width, policy, 13).unwrap();
        let suffix = [Fp2::ZERO; 8];
        let batch = Batch {
            union: Some(union), extent: 1 << geo.row_variables, width, k: geo.row_variables,
            targets: Fp2::ZERO, allow_zero: true,
            terms: (0..2).map(|_| Weighted {
                row: 0, column: 0, point: Some(&suffix), len: 256, coefficient: Fp2::ONE,
            }).collect(),
        };
        let tr = geo.transcript([41; 32]);
        let pending = PendingSwitch {
            geometry: &geo, batch: &batch, root: [7; 32], generators: vec![], transcript: tr,
            scalar: Pending { point: vec![Fp2::ZERO; batch.k], epsilon: Fp2::ONE, target: Fp2::ONE },
        };
        let ntt = NttTables::new(13);

        // Positive control with the same suffix geometry. Without the paired
        // profile check these terms would really use the grouped kernel.
        let terms = [0, 1].map(|_| bat_kernel::Term {
            column: 0, len: 256, point: Some(&suffix), amount: Fp2::ONE,
        });
        assert!(bat_kernel::try_add_grouped_terms(&mut vec![Fp2::ZERO; width], &terms));
        assert_eq!(bat_kernel::take_path_calls(), (0, 1));

        let off_geometry = pending.batch_next(&ntt).unwrap();
        assert_eq!(bat_kernel::take_path_calls(), (1, 0));

        let later_source = geo.w2;
        let next = Shape { rows: later_source.rows + 1, role: Role::W3, ..later_source };
        let later = batch_from_source(later_source, geo.mask_words, next, &batch,
            &pending.scalar, &[], pending.transcript(), b"b6b-w2-bat-weights", &ntt).unwrap();
        assert_eq!(bat_kernel::take_path_calls(), (1, 0));
        assert_eq!(later.row_weights(0), off_geometry.row_weights(0));
    }
}
