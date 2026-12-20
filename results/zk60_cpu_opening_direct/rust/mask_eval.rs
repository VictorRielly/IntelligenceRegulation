//! Direct point evaluation, using root powers prepared once by the caller.
use crate::field::{Fp, Fp2};
use crate::mask_direct::{batch_inv, dot_b, inv_total, mul_pair, pow_list};

pub fn differences(powers: &[Fp], x: Fp) -> Vec<Fp> {
    let mut out = Vec::with_capacity(powers.len());
    let mut i = 0;
    while i < powers.len() {
        out.push(x.sub(powers[i]));
        i += 1;
    }
    out
}

pub fn bary_weights(powers: &[Fp], x: Fp) -> Vec<Fp> {
    let diff = differences(powers, x);
    let inverse = batch_inv(&diff);
    mul_pair(powers, &inverse)
}

pub fn bary_scale512(x: Fp) -> Fp {
    x.pow(512).sub(Fp::ONE).mul(inv_total(Fp::new(512)))
}

pub fn weight_values(weights: &[Vec<Fp2>], bary: &[Fp], scale: Fp) -> Vec<Fp2> {
    let mut out = Vec::with_capacity(weights.len());
    let mut i = 0;
    while i < weights.len() {
        out.push(dot_b(&weights[i], bary).mul_base(scale));
        i += 1;
    }
    out
}

pub fn m_enc(powers: &[Fp], weights: &[Vec<Fp2>], q: &[Fp2], prox: &[Fp2], x: Fp)
    -> (Vec<Fp2>, Fp2, Fp2)
{
    let bary = bary_weights(powers, x);
    let scale = bary_scale512(x);
    let point_powers = pow_list(x, 1024);
    (weight_values(weights, &bary, scale), dot_b(q, &point_powers), dot_b(prox, &point_powers))
}
