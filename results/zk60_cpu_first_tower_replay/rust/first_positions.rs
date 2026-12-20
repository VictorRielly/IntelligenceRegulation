// The first child transcript, through the W2 bind and the ordered old positions.
use crate::first_fold::{replay_first_scalar, FirstGeometry, Refusal as FoldRefusal, ScalarFold, SourceBatch};
use crate::opening_indices;
use crate::{field::Fp2, Digest, StepHash, Transcript};

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Scalar(FoldRefusal),
    Geometry,
}

pub fn plan_old_columns<H: StepHash>(
    hash: &H, key: Digest, geometry: &FirstGeometry, batch: &SourceBatch,
    parent: Digest, a_root: Digest, h_root: Digest, w2_root: Digest,
    mask_sum: Fp2, rounds: &[(Fp2, Fp2)],
) -> Result<(ScalarFold, Vec<usize>, Transcript), Refusal> {
    let (fold, mut tr) = match replay_first_scalar(
        hash, key, geometry, batch, parent, a_root, h_root, mask_sum, rounds,
    ) {
        Ok(accepted) => accepted,
        Err(error) => return Err(Refusal::Scalar(error)),
    };
    if geometry.a.code_log >= usize::BITS as usize {
        return Err(Refusal::Geometry);
    }
    let domain = 1usize << geometry.a.code_log;
    tr.absorb(hash, b"b6b-bind-w2-before-old-positions", &w2_root);
    let positions = opening_indices::indices(&mut tr, hash, geometry.a.checks, domain);
    Ok((fold, positions, tr))
}
