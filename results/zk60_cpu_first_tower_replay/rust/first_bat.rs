// Complete the first BAT with the verified forward driver and directly evaluated padding.
use crate::batch_claims::WeightedClaimTerm;
use crate::field::{Fp, Fp2};
use crate::first_batch::{self, GeneratorTarget};
use crate::first_column::{self, Generator};
use crate::generator_message;
use crate::outgoing_weights;
use crate::{StepHash, Transcript};

pub struct BatchGeometry {
    pub domain: usize,
    pub code_log: u32,
    pub max_log: u32,
    pub source_width: usize,
    pub source_pad: usize,
    pub mask_words: usize,
    pub next_rows: usize,
    pub next_width: usize,
}

pub struct OutgoingBatch {
    pub rows: usize,
    pub width: usize,
    pub weights: Vec<Fp2>,
    pub target: Fp2,
    pub tr: Transcript,
    pub allow_zero: bool,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
    Draw,
    Terms,
}

pub(crate) fn generator_targets(generators: &[Generator]) -> Vec<GeneratorTarget> {
    let mut result = Vec::with_capacity(generators.len());
    let mut i = 0;
    while i < generators.len() {
        let item = &generators[i];
        result.push(GeneratorTarget {
            position: item.at,
            source: item.folded_source,
            mask: item.mask,
        });
        i += 1;
    }
    result
}

fn driver_input(input: &[Fp]) -> Vec<cpu_ntt_driver::Fp> {
    let mut result = Vec::with_capacity(input.len());
    let mut i = 0;
    while i < input.len() {
        result.push(cpu_ntt_driver::Fp(input[i].0));
        i += 1;
    }
    result
}

fn driver_output(input: &[cpu_ntt_driver::Fp]) -> Vec<Fp> {
    let mut result = Vec::with_capacity(input.len());
    let mut i = 0;
    while i < input.len() {
        result.push(Fp(input[i].0));
        i += 1;
    }
    result
}

fn forward_message(
    samples: &[(usize, Fp2, Fp2)], geometry: &BatchGeometry,
) -> Result<Vec<Fp2>, Refusal> {
    let lanes = match generator_message::scatter_weights(samples, geometry.domain) {
        Ok(lanes) => lanes,
        Err(_) => return Err(Refusal::Geometry),
    };
    let real = driver_input(&lanes.real);
    let imaginary = driver_input(&lanes.imaginary);
    let forward_real = cpu_ntt_driver::proposed_forward(&real, geometry.code_log, geometry.max_log);
    let forward_imaginary =
        cpu_ntt_driver::proposed_forward(&imaginary, geometry.code_log, geometry.max_log);
    match generator_message::scale_message(
        &driver_output(&forward_real), &driver_output(&forward_imaginary), geometry.source_width, Fp(7),
    ) {
        Ok(message) => Ok(message),
        Err(_) => Err(Refusal::Geometry),
    }
}

fn checked_cells(geometry: &BatchGeometry) -> Result<usize, Refusal> {
    if geometry.code_log > geometry.max_log || geometry.max_log > 32
        || geometry.max_log >= usize::BITS || geometry.domain != 1usize << geometry.code_log
        || geometry.source_width > geometry.domain
    {
        return Err(Refusal::Geometry);
    }
    geometry.next_rows.checked_mul(geometry.next_width).ok_or(Refusal::Geometry)
}

fn finish_after_draws(
    geometry: &BatchGeometry, cells: usize, epsilon: Fp2, point: &[Fp2],
    terms: &[WeightedClaimTerm], draws: first_batch::Draws, tr: Transcript, allow_zero: bool,
) -> Result<OutgoingBatch, Refusal> {
    let message = forward_message(&draws.samples, geometry)?;
    let sections = match first_batch::direct_sections(
        &draws.samples, geometry.source_width, geometry.source_pad, geometry.mask_words,
        geometry.code_log, geometry.max_log,
    ) {
        Ok(sections) => sections,
        Err(_) => return Err(Refusal::Geometry),
    };
    let mut weights = match first_batch::append_sections(message, sections, cells) {
        Ok(weights) => weights,
        Err(_) => return Err(Refusal::Geometry),
    };
    if let Err(_) = outgoing_weights::apply_first_batch_targets(
        &mut weights, geometry.source_width, geometry.source_pad,
        point, terms, draws.scalar, epsilon,
    ) {
        return Err(Refusal::Terms);
    }
    Ok(OutgoingBatch {
        rows: geometry.next_rows,
        width: geometry.next_width,
        weights,
        target: draws.target,
        tr,
        allow_zero,
    })
}

pub fn finish_first_batch<H: StepHash>(
    hash: &H, mut tr: Transcript, geometry: &BatchGeometry, epsilon: Fp2, point: &[Fp2],
    target: Fp2, terms: &[WeightedClaimTerm], generators: &[Generator], allow_zero: bool,
) -> Result<OutgoingBatch, Refusal> {
    let cells = checked_cells(geometry)?;
    first_column::bind_generators(hash, &mut tr, target, generators);
    let targets = generator_targets(generators);
    let draws = match first_batch::draw_targets(
        hash, &mut tr, b"b6b-w2-bat-weights", target, &targets, allow_zero,
    ) {
        Ok(draws) => draws,
        Err(_) => return Err(Refusal::Draw),
    };
    finish_after_draws(geometry, cells, epsilon, point, terms, draws, tr, allow_zero)
}
