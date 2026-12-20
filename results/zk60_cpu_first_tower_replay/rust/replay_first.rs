// Complete first rung following claim binding and tower decoding.
use cpu_merkle_authenticate::MerkleHash;

use crate::batch_claims::ClaimBatch;
use crate::field::Fp2;
use crate::first_bat::{self, BatchGeometry, OutgoingBatch};
use crate::first_fold::{FirstGeometry, ScalarFold, SourceBatch};
use crate::first_positions;
use crate::old_columns::{self, FirstShapes, OldPair};
use crate::{Digest, StepHash, Transcript};

pub struct DecodedFirst {
    pub w2_root: Digest,
    pub mask_sum: Fp2,
    pub rounds: Vec<(Fp2, Fp2)>,
    pub columns: Vec<OldPair>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Position,
    Columns,
    Batch,
}

pub fn replay_first<H: StepHash, M: MerkleHash>(
    hash: &H, merkle: &M, key: Digest, geometry: &FirstGeometry,
    authentication: &FirstShapes, bat: &BatchGeometry,
    batch: &ClaimBatch, parent: Digest, a_root: Digest, h_root: Digest, proof: &DecodedFirst,
) -> Result<OutgoingBatch, Refusal> {
    let scalar = SourceBatch {
        a_rows: geometry.a.rows,
        h_rows: geometry.h.rows,
        width: batch.width,
        rounds: batch.rounds,
        target: batch.target,
        allow_zero: batch.allow_zero,
    };
    let (fold, positions, tr) = match first_positions::plan_old_columns(
        hash, key, geometry, &scalar, parent, a_root, h_root, proof.w2_root,
        proof.mask_sum, &proof.rounds,
    ) {
        Ok(result) => result,
        Err(_) => return Err(Refusal::Position),
    };
    finish_planned(
        hash, merkle, authentication, bat, batch, a_root, h_root, proof, &fold, &positions, tr,
    )
}

fn finish_planned<H: StepHash, M: MerkleHash>(
    hash: &H, merkle: &M, authentication: &FirstShapes, bat: &BatchGeometry, batch: &ClaimBatch,
    a_root: Digest, h_root: Digest, proof: &DecodedFirst, fold: &ScalarFold, positions: &[usize],
    tr: Transcript,
) -> Result<OutgoingBatch, Refusal> {
    let old = match old_columns::read_old_columns(
        merkle, authentication, &a_root, &h_root, &fold.point, positions, &proof.columns,
    ) {
        Ok(old) => old,
        Err(_) => return Err(Refusal::Columns),
    };
    match first_bat::finish_first_batch(
        hash, tr, bat, fold.epsilon, &fold.point, fold.target, &batch.terms, &old, batch.allow_zero,
    ) {
        Ok(next) => Ok(next),
        Err(_) => Err(Refusal::Batch),
    }
}
