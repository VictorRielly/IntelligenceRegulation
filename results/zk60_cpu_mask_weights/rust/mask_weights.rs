use crate::{accumulator::Functional, field::Fp2};

pub fn add_prefix(row: &mut [Fp2], weights: &[Fp2], scale: Fp2) {
    let mut j = 0;
    while j < weights.len() {
        row[j] = row[j].add(scale.mul(weights[j]));
        j += 1;
    }
}

pub fn add_terms(rows: &mut [Vec<Fp2>], specs: &[(usize, usize)], terms: &[(usize, Vec<Fp2>)], scale: Fp2) {
    let mut i = 0;
    while i < terms.len() {
        let row = terms[i].0;
        let weights = &terms[i].1;
        let length = specs[row].0 * specs[row].1 + 2;
        assert_eq!(weights.len(), length);
        add_prefix(&mut rows[row], weights, scale);
        i += 1;
    }
}

pub fn zero_rows(count: usize) -> Vec<Vec<Fp2>> {
    let mut rows = Vec::new();
    let mut i = 0;
    while i < count {
        rows.push(vec![Fp2::ZERO; 512]);
        i += 1;
    }
    rows
}

pub fn combined(specs: &[(usize, usize)], functionals: &[Functional], theta: Fp2) -> (Vec<Vec<Fp2>>, Fp2) {
    let mut rows = zero_rows(specs.len());
    let mut value = Fp2::ZERO;
    let mut scale = theta;
    let mut i = 0;
    while i < functionals.len() {
        add_terms(&mut rows, specs, &functionals[i].weights, scale);
        value = value.add(scale.mul(functionals[i].value));
        scale = scale.mul(theta);
        i += 1;
    }
    (rows, value)
}
