use crate::{accumulator::Functional, field::{Fp, Fp2}, mask_weights, opening_indices, StepHash, Transcript};

#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    QLength,
    Sum,
    ProxLength,
    ColumnCount,
}

#[derive(Debug)]
pub struct Prefix {
    pub base_columns: usize,
    pub weights: Vec<Vec<Fp2>>,
    pub proximity_draws: Vec<Fp2>,
    pub indices: Vec<usize>,
}

pub fn challenge_vec<H: StepHash>(tr: &mut Transcript, hash: &H, count: usize) -> Vec<Fp2> {
    let mut values = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        values.push(tr.challenge_fp2(hash));
        i += 1;
    }
    values
}

// The caller supplies the original opening's column count. Column payloads
// remain untouched and are checked by the subsequent native column phase.
pub fn verify<H: StepHash>(
    tr: &mut Transcript, hash: &H, specs: &[(usize, usize)],
    functionals: &[Functional], q: &[Fp2], prox: &[Fp2], column_count: usize,
) -> Result<Prefix, Refusal> {
    let base_columns = 2 * specs.len() + 4;
    let theta = tr.challenge_fp2(hash);
    let (weights, value) = mask_weights::combined(specs, functionals, theta);
    if q.len() != 1024 { return Err(Refusal::QLength); }
    let got = q[0].add(q[512]).mul_base(Fp::new(512));
    if got != value { return Err(Refusal::Sum); }
    tr.absorb_fp2(hash, b"mask-q", q);
    let proximity_draws = challenge_vec(tr, hash, 2 * specs.len() + 2);
    if prox.len() != 1024 { return Err(Refusal::ProxLength); }
    tr.absorb_fp2(hash, b"mask-prox", prox);
    let indices = opening_indices::indices(tr, hash, 256, 4096);
    if column_count != indices.len() { return Err(Refusal::ColumnCount); }
    Ok(Prefix { base_columns, weights, proximity_draws, indices })
}
