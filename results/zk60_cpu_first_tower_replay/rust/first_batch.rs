// Ordered BAT draws and the directly evaluated sections surrounding the first message transform.
use crate::field::{Fp, Fp2};
use crate::{StepHash, Transcript};

pub struct GeneratorTarget {
    pub position: usize,
    pub source: Fp2,
    pub mask: Fp2,
}

pub struct Draws {
    pub scalar: Fp2,
    pub target: Fp2,
    pub samples: Vec<(usize, Fp2, Fp2)>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
    DegenerateChallenge,
}

pub(crate) fn draw_field<H: StepHash>(
    hash: &H, tr: &mut Transcript, allow_zero: bool,
) -> Result<Fp2, Refusal> {
    let w = tr.challenge_fp2(hash);
    if !allow_zero && w.is_zero() {
        return Err(Refusal::DegenerateChallenge);
    }
    Ok(w)
}

fn draw_sample<H: StepHash>(
    hash: &H, tr: &mut Transcript, item: &GeneratorTarget, target: Fp2, allow_zero: bool,
) -> Result<((usize, Fp2, Fp2), Fp2), Refusal> {
    let a = draw_field(hash, tr, allow_zero)?;
    let u = draw_field(hash, tr, allow_zero)?;
    let target = target.add(a.mul(item.source)).add(u.mul(item.mask));
    Ok(((item.position, a, u), target))
}

pub fn draw_targets<H: StepHash>(
    hash: &H, tr: &mut Transcript, label: &[u8], target: Fp2,
    generators: &[GeneratorTarget], allow_zero: bool,
) -> Result<Draws, Refusal> {
    tr.absorb(hash, label, b"scalar,ordered-source-and-u");
    let scalar = draw_field(hash, tr, allow_zero)?;
    let mut target = target.mul(scalar);
    let mut samples = Vec::with_capacity(generators.len());
    let mut i = 0;
    while i < generators.len() {
        let (sample, next) = draw_sample(hash, tr, &generators[i], target, allow_zero)?;
        samples.push(sample);
        target = next;
        i += 1;
    }
    Ok(Draws { scalar, target, samples })
}

pub(crate) fn add_powers(weights: &mut [Fp2], z: Fp, mut power: Fp2) {
    let mut i = 0;
    while i < weights.len() {
        weights[i] = weights[i].add(power);
        power = power.mul_base(z);
        i += 1;
    }
}

pub struct DirectSections {
    pub source_pad: Vec<Fp2>,
    pub mask_words: Vec<Fp2>,
    pub mask_pad: Vec<Fp2>,
}

fn add_sample(
    sections: &mut DirectSections, omega: Fp, width: usize, at: usize, a: Fp2, u: Fp2,
) {
    let z = Fp::new(crate::field::GENERATOR).mul(omega.pow(at as u64));
    let vanishing = z.pow(width as u64).sub(Fp::ONE);
    add_powers(&mut sections.source_pad, z, a.mul_base(vanishing));
    add_powers(&mut sections.mask_words, z, u);
    add_powers(&mut sections.mask_pad, z, u.mul_base(vanishing));
}

/// The non-message portions of the first BAT. Source positions are tested before entry.
pub fn direct_sections(
    samples: &[(usize, Fp2, Fp2)], width: usize, pad: usize, mask_words: usize,
    code_log: u32, max_log: u32,
) -> Result<DirectSections, Refusal> {
    if code_log > max_log || code_log > 32 {
        return Err(Refusal::Geometry);
    }
    let mut sections = DirectSections {
        source_pad: vec![Fp2::ZERO; pad],
        mask_words: vec![Fp2::ZERO; mask_words],
        mask_pad: vec![Fp2::ZERO; pad],
    };
    let omega = Fp::two_adic_root(code_log);
    let mut i = 0;
    while i < samples.len() {
        let (at, a, u) = samples[i];
        add_sample(&mut sections, omega, width, at, a, u);
        i += 1;
    }
    Ok(sections)
}

/// Assemble the three direct sections after the forward-transform message.
pub fn append_sections(
    mut message: Vec<Fp2>, mut sections: DirectSections, cells: usize,
) -> Result<Vec<Fp2>, Refusal> {
    let source_end = message.len().checked_add(sections.source_pad.len()).ok_or(Refusal::Geometry)?;
    let mask_end = source_end.checked_add(sections.mask_words.len()).ok_or(Refusal::Geometry)?;
    let used = mask_end.checked_add(sections.mask_pad.len()).ok_or(Refusal::Geometry)?;
    if used > cells {
        return Err(Refusal::Geometry);
    }
    let mut zeros = vec![Fp2::ZERO; cells - used];
    message.append(&mut sections.source_pad);
    message.append(&mut sections.mask_words);
    message.append(&mut sections.mask_pad);
    message.append(&mut zeros);
    Ok(message)
}
