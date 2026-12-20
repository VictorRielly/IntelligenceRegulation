// Natural-order scatter and coset scaling surrounding the checked forward driver.
use crate::field::{Fp, Fp2};

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
}

pub struct MessageLanes {
    pub real: Vec<Fp>,
    pub imaginary: Vec<Fp>,
}

fn positions_fit(pairs: &[(usize, Fp2, Fp2)], domain: usize) -> bool {
    let mut i = 0;
    while i < pairs.len() {
        if pairs[i].0 >= domain {
            return false;
        }
        i += 1;
    }
    true
}

pub fn scatter_weights(
    pairs: &[(usize, Fp2, Fp2)], domain: usize,
) -> Result<MessageLanes, Refusal> {
    if !positions_fit(pairs, domain) {
        return Err(Refusal::Geometry);
    }
    let mut real = vec![Fp::ZERO; domain];
    let mut imaginary = vec![Fp::ZERO; domain];
    let mut i = 0;
    while i < pairs.len() {
        let (at, weight, _) = pairs[i];
        real[at] = real[at].add(weight.c0);
        imaginary[at] = imaginary[at].add(weight.c1);
        i += 1;
    }
    Ok(MessageLanes { real, imaginary })
}

pub fn scale_message(
    forward_real: &[Fp], forward_imaginary: &[Fp], width: usize, coset: Fp,
) -> Result<Vec<Fp2>, Refusal> {
    if forward_real.len() != forward_imaginary.len() || width > forward_real.len() {
        return Err(Refusal::Geometry);
    }
    let mut message = Vec::with_capacity(width);
    let mut i = 0;
    let mut scale = Fp::ONE;
    while i < width {
        message.push(Fp2::new(forward_real[i].mul(scale), forward_imaginary[i].mul(scale)));
        scale = scale.mul(coset);
        i += 1;
    }
    Ok(message)
}
