// Fold the authenticated columns in the A-then-H order used by the source batch.
use crate::field::{Fp, Fp2, P};
use crate::{StepHash, Transcript};

pub struct Generator {
    pub at: usize,
    pub folded_source: Fp2,
    pub mask: Fp2,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
    NonCanonical,
}

pub fn row_weight(point: &[Fp2], row: usize) -> Fp2 {
    let mut result = Fp2::ONE;
    let mut i = 0;
    while i < point.len() {
        let x = point[i];
        let bit = (row >> (point.len() - i - 1)) & 1;
        result = result.mul(if bit == 0 { Fp2::ONE.sub(x) } else { x });
        i += 1;
    }
    result
}

fn canonical(words: &[Fp]) -> bool {
    let mut i = 0;
    while i < words.len() {
        if words[i].0 >= P {
            return false;
        }
        i += 1;
    }
    true
}

fn fold_rows(words: &[Fp], point: &[Fp2], row_base: usize, mut sum: Fp2) -> Fp2 {
    let mut i = 0;
    while i < words.len() {
        sum = sum.add(row_weight(point, row_base + i).mul_base(words[i]));
        i += 1;
    }
    sum
}

pub fn fold_authenticated(
    at: usize, a: &[Fp], h_rows: &[Fp], h_mask: Fp2, point: &[Fp2],
    a_rows: usize, h_row_count: usize, rounds: usize,
) -> Result<Generator, Refusal> {
    if a.len() != a_rows || h_rows.len() != h_row_count || point.len() != rounds {
        return Err(Refusal::Geometry);
    }
    if !canonical(a) || !canonical(h_rows) {
        return Err(Refusal::NonCanonical);
    }
    let sum_a = fold_rows(a, point, 0, Fp2::ZERO);
    let folded_source = fold_rows(h_rows, point, a.len(), sum_a);
    Ok(Generator { at, folded_source, mask: h_mask })
}

pub fn bind_generators<H: StepHash>(
    hash: &H, tr: &mut Transcript, target: Fp2, generators: &[Generator],
) {
    tr.absorb_fp2(hash, b"b6b-w2-scalar-target", &[target]);
    let mut i = 0;
    while i < generators.len() {
        let item = &generators[i];
        tr.absorb(hash, b"b6b-w2-old-index", &(item.at as u64).to_le_bytes());
        tr.absorb_fp2(hash, b"b6b-w2-old-targets", &[item.folded_source, item.mask]);
        i += 1;
    }
}
