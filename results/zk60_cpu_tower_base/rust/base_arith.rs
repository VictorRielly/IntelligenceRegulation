//! Serial iterator equivalents for the original BASE response arithmetic.
use crate::field::{Fp, Fp2, GENERATOR, P, TWO_ADICITY};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal { Geometry, NonCanonical }

pub fn canonical(words: &[Fp2]) -> bool {
    let mut i = 0;
    while i < words.len() {
        if words[i].c0.0 >= P || words[i].c1.0 >= P { return false; }
        i += 1;
    }
    true
}

pub fn dot(coefficients: &[Fp2], values: &[Fp2]) -> Fp2 {
    let mut sum = Fp2::ZERO;
    let mut i = 0;
    while i < coefficients.len() && i < values.len() {
        sum = sum.add(coefficients[i].mul(values[i]));
        i += 1;
    }
    sum
}

pub fn horner(words: &[Fp2], point: Fp) -> Fp2 {
    let mut value = Fp2::ZERO;
    let mut i = words.len();
    while i > 0 {
        i -= 1;
        value = value.mul_base(point).add(words[i]);
    }
    value
}

pub fn point(code_log: u32, index: usize) -> Fp {
    Fp::new(GENERATOR).mul(Fp::two_adic_root(code_log).pow(index as u64))
}

/// The `1usize.checked_shl` case, made explicit for extraction.
pub fn domain(code_log: u32) -> Option<usize> {
    if code_log >= usize::BITS { None } else { Some(1usize << code_log) }
}

pub fn generator_at(message: &[Fp2], pads: &[Fp2], code_log: u32, index: usize)
    -> Result<Fp2, Refusal>
{
    let n = message.len();
    let positions = match domain(code_log) {
        Some(value) => value,
        None => return Err(Refusal::Geometry),
    };
    let padded = match n.checked_add(pads.len()) {
        Some(value) => value,
        None => return Err(Refusal::Geometry),
    };
    let k = match padded.checked_add(2) {
        Some(value) => value,
        None => return Err(Refusal::Geometry),
    };
    if !n.is_power_of_two() || pads.is_empty() || k > positions || index >= positions
        || code_log > TWO_ADICITY {
        return Err(Refusal::Geometry);
    }
    if !canonical(message) || !canonical(pads) { return Err(Refusal::NonCanonical); }
    let z = point(code_log, index);
    Ok(horner(message, z).add(horner(pads, z).mul_base(z.pow(n as u64).sub(Fp::ONE))))
}
