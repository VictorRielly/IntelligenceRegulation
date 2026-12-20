// W2 and W3 use the same transition with directly evaluated generator weights.
use cpu_merkle_authenticate::{proposed_authenticate, MerkleHash};

use crate::field::{Fp, Fp2};
use crate::first_batch::{self, add_powers};
use crate::first_bat::{generator_targets, OutgoingBatch};
use crate::first_column::{row_weight, Generator};
use crate::first_fold::{absorb_shape, advance, canonical, Shape};
use crate::old_columns::{AuthShape, Column};
use crate::{opening_indices, outgoing_weights, Digest, StepHash, Transcript};

pub struct Opened {
    pub at: usize,
    pub column: Column,
}

pub struct DecodedLater {
    pub next_root: Digest,
    pub mask_sum: Fp2,
    pub rounds: Vec<(Fp2, Fp2)>,
    pub columns: Vec<Opened>,
}

pub struct Transition {
    pub source: Shape,
    pub next: Shape,
    pub auth: AuthShape,
    pub row_vars: usize,
    pub max_log: u32,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
    Fold,
    Column,
    Draw,
}

fn shrink(values: &[Fp2], x: Fp2) -> Vec<Fp2> {
    let half = values.len() / 2;
    let mut projected = Vec::with_capacity(half);
    let mut i = 0;
    while i < half {
        let low = values[i];
        let high = values[half + i];
        projected.push(low.add(x.mul(high.sub(low))));
        i += 1;
    }
    projected
}

fn fold_later<H: StepHash>(
    hash: &H, tr: &mut Transcript, rounds: &[(Fp2, Fp2)], mut target: Fp2, mut coefficients: Vec<Fp2>,
) -> Result<(Vec<Fp2>, Fp2, Vec<Fp2>), Refusal> {
    let mut point = Vec::with_capacity(rounds.len());
    let mut i = 0;
    while i < rounds.len() {
        let (constant, quadratic) = rounds[i];
        let (x, next) = match advance(hash, tr, constant, quadratic, target) {
            Ok(next) => next,
            Err(_) => return Err(Refusal::Fold),
        };
        point.push(x);
        target = next;
        coefficients = shrink(&coefficients, x);
        i += 1;
    }
    Ok((point, target, coefficients))
}

fn read_column<M: MerkleHash>(
    hash: &M, geometry: &AuthShape, root: &Digest, rows: usize, point: &[Fp2], at: usize, opened: &Opened,
) -> Result<Generator, Refusal> {
    if at != opened.at {
        return Err(Refusal::Column);
    }
    let data_words = rows.checked_mul(2).ok_or(Refusal::Geometry)?;
    let lanes = data_words.checked_add(2).ok_or(Refusal::Geometry)?;
    let col = &opened.column;
    if let Err(_) = proposed_authenticate(
        hash, geometry.domain, lanes, geometry.depth, Some(geometry.leaf), geometry.node,
        root, at, &col.words, col.salt, &col.path,
    ) {
        return Err(Refusal::Column);
    }
    let mut i = 0;
    let mut folded_source = Fp2::ZERO;
    while i < rows {
        let real = Fp(col.words[2 * i]);
        let imaginary = Fp(col.words[2 * i + 1]);
        let data = Fp2::new(real, imaginary);
        folded_source = folded_source.add(row_weight(point, i).mul(data));
        i += 1;
    }
    let mask = Fp2::new(Fp(col.words[data_words]), Fp(col.words[data_words + 1]));
    Ok(Generator { at, folded_source, mask })
}

fn read_columns<M: MerkleHash>(
    hash: &M, config: &Transition, root: &Digest, point: &[Fp2], positions: &[usize], opened: &[Opened],
) -> Result<Vec<Generator>, Refusal> {
    if positions.len() != opened.len() {
        return Err(Refusal::Geometry);
    }
    let mut out = Vec::with_capacity(positions.len());
    let mut i = 0;
    while i < positions.len() {
        out.push(read_column(hash, &config.auth, root, config.source.rows, point, positions[i], &opened[i])?);
        i += 1;
    }
    Ok(out)
}

fn bind_generators<H: StepHash>(hash: &H, tr: &mut Transcript, target: Fp2, old: &[Generator]) {
    tr.absorb_fp2(hash, b"b6b-later-scalar-target", &[target]);
    let mut i = 0;
    while i < old.len() {
        let opened = &old[i];
        tr.absorb(hash, b"b6b-later-old-index", &(opened.at as u64).to_le_bytes());
        tr.absorb_fp2(hash, b"b6b-later-old-targets", &[opened.folded_source, opened.mask]);
        i += 1;
    }
}

fn direct_message(samples: &[(usize, Fp2, Fp2)], width: usize, code_log: u32) -> Vec<Fp2> {
    let mut message = vec![Fp2::ZERO; width];
    let omega = Fp::two_adic_root(code_log);
    let mut i = 0;
    while i < samples.len() {
        let (at, amount, _) = samples[i];
        let z = Fp::new(crate::field::GENERATOR).mul(omega.pow(at as u64));
        add_powers(&mut message, z, amount);
        i += 1;
    }
    message
}

fn update_weights(
    weights: &mut [Fp2], coefficients: &[Fp2], point: &[Fp2], width: usize, pads: usize,
    scalar: Fp2, epsilon: Fp2,
) -> Result<(), Refusal> {
    if coefficients.len() != width || point.len() >= usize::BITS as usize {
        return Err(Refusal::Geometry);
    }
    let mask_start = width.checked_add(pads).ok_or(Refusal::Geometry)?;
    let mask_end = mask_start.checked_add(1 + 2 * point.len()).ok_or(Refusal::Geometry)?;
    if mask_end > weights.len() {
        return Err(Refusal::Geometry);
    }
    let amount = scalar.mul(epsilon);
    let mut i = 0;
    while i < coefficients.len() {
        weights[i] = weights[i].add(coefficients[i].mul(amount));
        i += 1;
    }
    outgoing_weights::add_mask_target(&mut weights[mask_start..mask_end], point, scalar);
    Ok(())
}

fn start_later<H: StepHash>(
    hash: &H, tr: &mut Transcript, source: &Shape, next: &Shape, root: Digest,
    target: Fp2, mask_sum: Fp2, allow_zero: bool,
) -> Result<Fp2, Refusal> {
    if !canonical(mask_sum) {
        return Err(Refusal::Geometry);
    }
    absorb_shape(hash, tr, b"b6b-later-fold-source", source);
    absorb_shape(hash, tr, b"b6b-later-fold-destination", next);
    tr.absorb(hash, b"b6b-later-fold-data-and-u-root", &root);
    tr.absorb_fp2(hash, b"b6b-later-fold-batched-target", &[target]);
    tr.absorb_fp2(hash, b"b6b-later-fold-u-sum", &[mask_sum]);
    match first_batch::draw_field(hash, tr, allow_zero) {
        Ok(epsilon) => Ok(epsilon),
        Err(_) => Err(Refusal::Draw),
    }
}

fn pad_coefficients(mut weights: Vec<Fp2>, source: &Shape, row_vars: usize) -> Result<Vec<Fp2>, Refusal> {
    let cells = source.rows.checked_mul(source.width).ok_or(Refusal::Geometry)?;
    let padded = (1usize << row_vars).checked_mul(source.width).ok_or(Refusal::Geometry)?;
    if weights.len() != cells || padded < cells {
        return Err(Refusal::Geometry);
    }
    let mut zeros = vec![Fp2::ZERO; padded - cells];
    weights.append(&mut zeros);
    Ok(weights)
}

fn later_positions<H: StepHash>(
    hash: &H, tr: &mut Transcript, source: &Shape, next_root: Digest,
) -> Vec<usize> {
    tr.absorb(hash, b"b6b-later-bind-next-before-old-positions", &next_root);
    opening_indices::indices(tr, hash, source.checks, 1usize << source.code_log)
}

struct PlannedLater {
    epsilon: Fp2,
    point: Vec<Fp2>,
    target: Fp2,
    folded: Vec<Fp2>,
    positions: Vec<usize>,
    tr: Transcript,
}

fn later_geometry_ok(config: &Transition, batch: &OutgoingBatch, proof: &DecodedLater) -> bool {
    proof.rounds.len() == config.row_vars
        && config.row_vars < usize::BITS as usize
        && batch.rows == config.source.rows
        && batch.width == config.source.width
        && config.source.code_log <= config.max_log as usize
        && config.max_log <= 32
        && config.source.code_log < usize::BITS as usize
}

fn plan_later<H: StepHash>(
    hash: &H, config: &Transition, root: Digest, batch: OutgoingBatch, proof: &DecodedLater,
) -> Result<PlannedLater, Refusal> {
    if !later_geometry_ok(config, &batch, proof) {
        return Err(Refusal::Geometry);
    }
    let source = &config.source;
    let next = &config.next;
    let mut tr = batch.tr;
    let epsilon = start_later(hash, &mut tr, source, next, root, batch.target, proof.mask_sum, batch.allow_zero)?;
    let coefficients = pad_coefficients(batch.weights, source, config.row_vars)?;
    let (point, target, folded) = fold_later(
        hash, &mut tr, &proof.rounds, proof.mask_sum.add(epsilon.mul(batch.target)), coefficients,
    )?;
    let positions = later_positions(hash, &mut tr, source, proof.next_root);
    Ok(PlannedLater { epsilon, point, target, folded, positions, tr })
}

fn finish_later_batch(
    config: &Transition, point: &[Fp2], folded: &[Fp2], epsilon: Fp2,
    draws: first_batch::Draws, tr: Transcript, allow_zero: bool,
) -> Result<OutgoingBatch, Refusal> {
    let source = &config.source;
    let next = &config.next;
    let code_log = source.code_log as u32;
    let message = direct_message(&draws.samples, source.width, code_log);
    let sections = match first_batch::direct_sections(
        &draws.samples, source.width, source.pads, 1 + 2 * config.row_vars, code_log, config.max_log,
    ) {
        Ok(sections) => sections,
        Err(_) => return Err(Refusal::Geometry),
    };
    let next_cells = next.rows.checked_mul(next.width).ok_or(Refusal::Geometry)?;
    let mut weights = match first_batch::append_sections(message, sections, next_cells) {
        Ok(weights) => weights,
        Err(_) => return Err(Refusal::Geometry),
    };
    update_weights(&mut weights, folded, point, source.width, source.pads, draws.scalar, epsilon)?;
    Ok(OutgoingBatch {
        rows: next.rows,
        width: next.width,
        weights,
        target: draws.target,
        tr,
        allow_zero,
    })
}

pub fn replay_later<H: StepHash, M: MerkleHash>(
    hash: &H, merkle: &M, config: &Transition, root: Digest, batch: OutgoingBatch, proof: &DecodedLater,
) -> Result<OutgoingBatch, Refusal> {
    let allow_zero = batch.allow_zero;
    let plan = plan_later(hash, config, root, batch, proof)?;
    let mut tr = plan.tr;
    let old = read_columns(merkle, config, &root, &plan.point, &plan.positions, &proof.columns)?;
    bind_generators(hash, &mut tr, plan.target, &old);
    let targets = generator_targets(&old);
    let draws = match first_batch::draw_targets(
        hash, &mut tr, b"b6b-later-bat-weights", plan.target, &targets, allow_zero,
    ) {
        Ok(draws) => draws,
        Err(_) => return Err(Refusal::Draw),
    };
    finish_later_batch(config, &plan.point, &plan.folded, plan.epsilon, draws, tr, allow_zero)
}

pub fn replay_to_base<H: StepHash, M: MerkleHash>(
    hash: &H,
    merkle: &M,
    w2: &Transition,
    w3: &Transition,
    w2_root: Digest,
    batch: OutgoingBatch,
    second: &DecodedLater,
    third: &DecodedLater,
) -> Result<OutgoingBatch, Refusal> {
    let batch = replay_later(hash, merkle, w2, w2_root, batch, second)?;
    replay_later(hash, merkle, w3, second.next_root, batch, third)
}
