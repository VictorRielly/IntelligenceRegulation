//! Separate carried source pads from new RS pads at the first switch.
//!
//! A witness commits this oracle *after* the row fold, and the verifier
//! must bind that root before drawing old source positions. This module
//! constructs the payload and its public coordinate mapping only.

use super::{canonical, generator_at, Batch, FoldError, FoldedSource, PadPolicy, Pending};
use crate::field::{Fp, Fp2};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Geometry {
    source_width: usize,
    carried_source_pads: usize,
    auxiliary: usize,
    data_width: usize,
    own_pad_words: usize,
    checks: usize,
    rows: usize,
    data_len: usize,
    meaningful: usize,
}

impl Geometry {
    pub fn new(
        source_width: usize,
        carried_source_pads: usize,
        auxiliary: usize,
        next_data_width: usize,
        policy: PadPolicy,
    ) -> Result<Self, FoldError> {
        if !source_width.is_power_of_two()
            || !next_data_width.is_power_of_two()
            || source_width < 2
            || next_data_width < 2
            || carried_source_pads == 0
            || carried_source_pads > source_width
        {
            return Err(FoldError::Geometry);
        }
        if policy.sample_count == 0
            || policy.sample_count > policy.words_per_row
            || policy.words_per_row > next_data_width
        {
            return Err(FoldError::PadBudget);
        }
        let meaningful = source_width
            .checked_add(carried_source_pads)
            .and_then(|n| n.checked_add(auxiliary))
            .ok_or(FoldError::Geometry)?;
        let rows = meaningful.div_ceil(next_data_width);
        let data_len = rows
            .checked_mul(next_data_width)
            .ok_or(FoldError::Geometry)?;
        rows.checked_mul(policy.words_per_row)
            .ok_or(FoldError::Geometry)?;
        Ok(Self {
            source_width,
            carried_source_pads,
            auxiliary,
            data_width: next_data_width,
            own_pad_words: policy.words_per_row,
            checks: policy.sample_count,
            rows,
            data_len,
            meaningful,
        })
    }

    pub fn rows(self) -> usize {
        self.rows
    }

    /// Evaluate the old source generator coefficients on the next row's
    /// data coordinates. Auxiliary and unused cells get zero. Fresh pads
    /// have a separate buffer and are not coordinates of this function.
    pub fn source_generator_weight(
        self,
        old_code_log: u32,
        index: usize,
        row: usize,
        col: usize,
    ) -> Result<Fp, FoldError> {
        let n = 1usize
            .checked_shl(old_code_log)
            .ok_or(FoldError::Geometry)?;
        let need = self
            .source_width
            .checked_add(self.carried_source_pads)
            .and_then(|k| k.checked_add(2))
            .ok_or(FoldError::Geometry)?;
        if old_code_log > crate::field::TWO_ADICITY
            || index >= n
            || need > n
            || row >= self.rows
            || col >= self.data_width
        {
            return Err(FoldError::Geometry);
        }
        let at = row * self.data_width + col;
        let z =
            Fp::new(crate::field::GENERATOR).mul(Fp::two_adic_root(old_code_log).pow(index as u64));
        Ok(if at < self.source_width {
            z.pow(at as u64)
        } else if at < self.source_width + self.carried_source_pads {
            z.pow(self.source_width as u64)
                .sub(Fp::ONE)
                .mul(z.pow((at - self.source_width) as u64))
        } else {
            Fp::ZERO
        })
    }

    /// The scalar target from the first fold has zero weight on *both*
    /// generations of RS pads. It reads the old message and the initial
    /// 2k+1 coefficients of U in the auxiliary segment. Native code must
    /// bind that segment to the complete, separately committed U oracle.
    pub fn carried_target_weight(
        self,
        batch: &Batch<'_>,
        pending: &Pending,
        row: usize,
        col: usize,
    ) -> Result<Fp2, FoldError> {
        if self.source_width != batch.width
            || pending.point().len() != batch.k
            || self.auxiliary < 1 + 2 * batch.k
            || row >= self.rows
            || col >= self.data_width
        {
            return Err(FoldError::Geometry);
        }
        let offset = row * self.data_width + col;
        if offset < self.source_width {
            return batch.coefficient_at(pending, offset);
        }
        let aux_start = self.source_width + self.carried_source_pads;
        if offset < aux_start {
            return Ok(Fp2::ZERO);
        }
        match offset - aux_start {
            0 => Ok(Fp2::ONE),
            i if i <= 2 * batch.k => {
                let v = pending.point()[(i - 1) / 2];
                Ok(if i % 2 == 1 { v } else { v.mul(v) })
            }
            _ => Ok(Fp2::ZERO),
        }
    }

    /// Build the independent next oracle. All carry elements, including
    /// the old random tail, live in data cells. The auxiliary segment is
    /// supplied by the caller (for example the complete U oracle witness).
    /// The sampler is called for every unused data cell and only after
    /// that for every fresh RS pad. Bind the resulting codeword, not just
    /// the meaningful prefix. No zero fill or pad reuse is implicit.
    pub fn pack(
        self,
        source: FoldedSource,
        auxiliary: &[Fp2],
        mut uniform: impl FnMut() -> Fp2,
    ) -> Result<OracleWitness, FoldError> {
        let FoldedSource {
            message: mut data,
            pads: carried,
        } = source;
        if (data.len(), carried.len(), auxiliary.len())
            != (self.source_width, self.carried_source_pads, self.auxiliary)
        {
            return Err(FoldError::Geometry);
        }
        if data
            .iter()
            .chain(&carried)
            .chain(auxiliary)
            .copied()
            .any(|v| !canonical(v))
        {
            return Err(FoldError::NonCanonical);
        }
        let fresh_len = self.rows * self.own_pad_words;
        let mut pads = Vec::new();
        pads.try_reserve_exact(fresh_len)
            .map_err(|_| FoldError::Geometry)?;
        data.try_reserve_exact(self.data_len - self.source_width)
            .map_err(|_| FoldError::Geometry)?;
        data.extend(carried);
        data.extend_from_slice(auxiliary);
        for _ in self.meaningful..self.data_len {
            let v = uniform();
            if !canonical(v) {
                return Err(FoldError::NonCanonical);
            }
            data.push(v);
        }
        for _ in 0..fresh_len {
            let v = uniform();
            if !canonical(v) {
                return Err(FoldError::NonCanonical);
            }
            pads.push(v);
        }
        Ok(OracleWitness {
            shape: self,
            data,
            pads,
        })
    }
}

pub struct OracleWitness {
    shape: Geometry,
    data: Vec<Fp2>,
    pads: Vec<Fp2>,
}

impl OracleWitness {
    /// Each row owns its independent data and RS pad ranges.
    pub fn row(&self, i: usize) -> Result<(&[Fp2], &[Fp2]), FoldError> {
        if i >= self.shape.rows {
            return Err(FoldError::Geometry);
        }
        let (w, q) = (self.shape.data_width, self.shape.own_pad_words);
        Ok((
            &self.data[i * w..(i + 1) * w],
            &self.pads[i * q..(i + 1) * q],
        ))
    }

    /// Prover-side/fixture evaluation. The verifier builds this linear
    /// expression on the bound new data, instead of reading this witness.
    pub fn source_generator_value(&self, code_log: u32, index: usize) -> Result<Fp2, FoldError> {
        let m = self.shape.source_width;
        let p = self.shape.carried_source_pads;
        generator_at(&self.data[..m], &self.data[m..m + p], code_log, index)
    }
}
