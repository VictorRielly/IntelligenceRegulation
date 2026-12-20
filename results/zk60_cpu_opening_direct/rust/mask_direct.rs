//! Proposed direct evaluation of the executable model's opening formulas.
//! This module does not use the shipped transform schedule.
use crate::field::{Fp, Fp2, P};

/// The model's total inverse, including its defined value at zero.
pub fn inv_total(x: Fp) -> Fp {
    x.pow(P - 2)
}

pub fn pow_list(x: Fp, count: usize) -> Vec<Fp> {
    let mut out = Vec::with_capacity(count);
    let mut current = Fp::ONE;
    let mut i = 0;
    while i < count {
        out.push(current);
        current = current.mul(x);
        i += 1;
    }
    out
}

pub fn dot_b(values: &[Fp2], weights: &[Fp]) -> Fp2 {
    let mut acc = Fp2::ZERO;
    let mut i = 0;
    while i < values.len() && i < weights.len() {
        acc = acc.add(values[i].mul_base(weights[i]));
        i += 1;
    }
    acc
}

/// The model's suffix products, stored in reverse order.
pub fn reverse_suffix(values: &[Fp]) -> (Fp, Vec<Fp>) {
    let mut suffix = Vec::with_capacity(values.len());
    let mut product = Fp::ONE;
    let mut i = values.len();
    while i > 0 {
        i -= 1;
        suffix.push(product);
        product = values[i].mul(product);
    }
    (product, suffix)
}

pub fn batch_inv(values: &[Fp]) -> Vec<Fp> {
    let (product, suffix) = reverse_suffix(values);
    let mut acc = inv_total(product);
    let mut out = Vec::with_capacity(values.len());
    let mut i = 0;
    while i < values.len() {
        out.push(acc.mul(suffix[values.len() - 1 - i]));
        acc = acc.mul(values[i]);
        i += 1;
    }
    out
}

pub fn mul_pair(left: &[Fp], right: &[Fp]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(left.len());
    let mut i = 0;
    while i < left.len() && i < right.len() {
        out.push(left[i].mul(right[i]));
        i += 1;
    }
    out
}
