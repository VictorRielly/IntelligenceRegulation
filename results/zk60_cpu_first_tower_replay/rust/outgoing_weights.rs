// Add the prepared source claims to the data cells, then bind the scalar mask target.
use crate::batch_claims::WeightedClaimTerm;
use crate::field::Fp2;
use crate::merged_terms::add_identical_terms;

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
    Term,
}

pub(crate) fn add_mask_target(dst: &mut [Fp2], point: &[Fp2], scalar: Fp2) {
    dst[0] = dst[0].add(scalar);
    let mut i = 0;
    while i < point.len() {
        let x = point[i];
        let linear = 1 + 2 * i;
        let quadratic = 2 + 2 * i;
        dst[linear] = dst[linear].add(scalar.mul(x));
        dst[quadratic] = dst[quadratic].add(scalar.mul(x.mul(x)));
        i += 1;
    }
}

pub fn apply_first_batch_targets(
    weights: &mut [Fp2], width: usize, pads: usize, point: &[Fp2],
    terms: &[WeightedClaimTerm], scalar: Fp2, epsilon: Fp2,
) -> Result<(), Refusal> {
    if point.len() > usize::BITS as usize {
        return Err(Refusal::Geometry);
    }
    let mask_start = width.checked_add(pads).ok_or(Refusal::Geometry)?;
    let mask_end = mask_start.checked_add(1 + 2 * point.len()).ok_or(Refusal::Geometry)?;
    if mask_end > weights.len() {
        return Err(Refusal::Geometry);
    }
    let scale = scalar.mul(epsilon);
    if let Err(_) = add_identical_terms(&mut weights[..width], terms, point, scale) {
        return Err(Refusal::Term);
    }
    add_mask_target(&mut weights[mask_start..mask_end], point, scalar);
    Ok(())
}
