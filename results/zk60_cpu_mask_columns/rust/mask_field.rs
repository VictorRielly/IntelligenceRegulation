use crate::{accumulator::Functional, field::Fp2, mask_columns::{self, Column},
    mask_prefix, Digest, StepHash, Transcript};

#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    Prefix(mask_prefix::Refusal),
    Column(mask_columns::Refusal),
}

pub fn verify<H: StepHash>(
    tr: &mut Transcript, hash: &H, leaf_key: Option<Digest>, node_key: Option<Digest>,
    root: Digest, specs: &[(usize, usize)], functionals: &[Functional],
    q: &[Fp2], prox: &[Fp2], columns: &[Column],
) -> Result<(), Refusal> {
    let prefix = match mask_prefix::verify(tr, hash, specs, functionals, q, prox, columns.len()) {
        Ok(prefix) => prefix,
        Err(error) => return Err(Refusal::Prefix(error)),
    };
    match mask_columns::check(hash, leaf_key, node_key, root, &prefix.weights, q, prox,
        &prefix.proximity_draws, columns, &prefix.indices) {
        Some(error) => Err(Refusal::Column(error)),
        None => Ok(()),
    }
}
