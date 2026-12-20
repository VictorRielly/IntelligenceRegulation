// Serial extraction slice of Geometry::transcript and row_fold::replay.
use crate::field::{Fp2, P};
use crate::{Digest, StepHash, Transcript};

pub struct Shape {
    pub rows: usize,
    pub width: usize,
    pub pads: usize,
    pub checks: usize,
    pub code_log: usize,
}

pub struct FirstGeometry {
    pub a: Shape,
    pub h: Shape,
    pub w2: Shape,
    pub rounds: usize,
    pub mask_words: usize,
    pub pad_words: usize,
    pub samples: usize,
}

// Scalar and layout fields of the paired source batch that the fold reads.
pub struct SourceBatch {
    pub a_rows: usize,
    pub h_rows: usize,
    pub width: usize,
    pub rounds: usize,
    pub target: Fp2,
    pub allow_zero: bool,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
    PadBudget,
    NonCanonical,
    DegenerateChallenge,
}

pub struct ScalarFold {
    pub epsilon: Fp2,
    pub point: Vec<Fp2>,
    pub target: Fp2,
}

fn canonical(value: Fp2) -> bool {
    value.c0.0 < P && value.c1.0 < P
}

fn five_words(a: usize, b: usize, c: usize, d: usize, e: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&(a as u64).to_le_bytes());
    bytes.extend_from_slice(&(b as u64).to_le_bytes());
    bytes.extend_from_slice(&(c as u64).to_le_bytes());
    bytes.extend_from_slice(&(d as u64).to_le_bytes());
    bytes.extend_from_slice(&(e as u64).to_le_bytes());
    bytes
}

fn absorb_shape<H: StepHash>(hash: &H, tr: &mut Transcript, label: &[u8], shape: &Shape) {
    let bytes = five_words(shape.rows, shape.width, shape.pads, shape.checks, shape.code_log);
    tr.absorb(hash, label, &bytes);
}

fn first_transcript<H: StepHash>(
    hash: &H, key: Digest, geometry: &FirstGeometry, parent: Digest,
) -> Transcript {
    let mut tr = Transcript {
        state: hash.digest(
            Some(key),
            b"hashline-v1/hashline-zk-mr1/b6b-wide-opening-dev-only/1",
        ),
        counter: 0,
        key: Some(key),
    };
    tr.absorb(hash, b"b6b-native-rung-parent", &parent);
    absorb_shape(hash, &mut tr, b"b6b-a-geometry", &geometry.a);
    absorb_shape(hash, &mut tr, b"b6b-h-geometry", &geometry.h);
    tr.absorb(hash, b"b6b-u-coefficients-in-h", &(geometry.mask_words as u64).to_le_bytes());
    absorb_shape(hash, &mut tr, b"b6b-w2-geometry", &geometry.w2);
    tr
}

fn start<H: StepHash>(
    hash: &H, tr: &mut Transcript, batch: &SourceBatch, pad: usize, samples: usize,
    a_root: Digest, h_root: Digest, mask_sum: Fp2,
) -> Result<(Fp2, Fp2), Refusal> {
    if samples == 0 || samples > pad || pad > batch.width {
        return Err(Refusal::PadBudget);
    }
    if !canonical(mask_sum) {
        return Err(Refusal::NonCanonical);
    }
    let shape = five_words(batch.a_rows, batch.h_rows, batch.width, pad, samples);
    tr.absorb(hash, b"b6b-source-fold-shape", &shape);
    tr.absorb(hash, b"b6b-source-fold-a", &a_root);
    tr.absorb(hash, b"b6b-source-fold-h", &h_root);
    tr.absorb(hash, b"b6b-source-fold-mask", &h_root);
    tr.absorb_fp2(hash, b"b6b-source-fold-target", &[batch.target]);
    tr.absorb_fp2(hash, b"b6b-source-fold-mask-sum", &[mask_sum]);
    let epsilon = tr.challenge_fp2(hash);
    if !canonical(epsilon) {
        return Err(Refusal::NonCanonical);
    }
    if !batch.allow_zero && epsilon.is_zero() {
        return Err(Refusal::DegenerateChallenge);
    }
    Ok((epsilon, mask_sum.add(epsilon.mul(batch.target))))
}

fn advance<H: StepHash>(
    hash: &H, tr: &mut Transcript, constant: Fp2, quadratic: Fp2, target: Fp2,
) -> Result<(Fp2, Fp2), Refusal> {
    if !canonical(constant) || !canonical(quadratic) {
        return Err(Refusal::NonCanonical);
    }
    tr.absorb_fp2(hash, b"b6b-source-fold-round", &[constant, quadratic]);
    let x = tr.challenge_fp2(hash);
    if !canonical(x) {
        return Err(Refusal::NonCanonical);
    }
    let linear = target.sub(constant.double()).sub(quadratic);
    Ok((x, constant.add(x.mul(linear.add(x.mul(quadratic))))))
}

fn replay_rounds<H: StepHash>(
    hash: &H, tr: &mut Transcript, rounds: &[(Fp2, Fp2)], mut target: Fp2,
) -> Result<(Vec<Fp2>, Fp2), Refusal> {
    let mut point = Vec::with_capacity(rounds.len());
    let mut i = 0;
    while i < rounds.len() {
        let (constant, quadratic) = rounds[i];
        let (x, next) = advance(hash, tr, constant, quadratic, target)?;
        point.push(x);
        target = next;
        i += 1;
    }
    Ok((point, target))
}

/// The opening-rung transcript through the row-fold scalar.
pub fn replay_first_scalar<H: StepHash>(
    hash: &H, key: Digest, geometry: &FirstGeometry, batch: &SourceBatch,
    parent: Digest, a_root: Digest, h_root: Digest, mask_sum: Fp2, rounds: &[(Fp2, Fp2)],
) -> Result<(ScalarFold, Transcript), Refusal> {
    if geometry.a.rows != batch.a_rows || geometry.h.rows != batch.h_rows
        || geometry.a.width != batch.width || geometry.rounds != batch.rounds
    {
        return Err(Refusal::Geometry);
    }
    let mut tr = first_transcript(hash, key, geometry, parent);
    if rounds.len() != batch.rounds {
        return Err(Refusal::Geometry);
    }
    let (epsilon, target) = start(hash, &mut tr, batch, geometry.pad_words, geometry.samples,
        a_root, h_root, mask_sum)?;
    let (point, target) = replay_rounds(hash, &mut tr, rounds, target)?;
    Ok((ScalarFold { epsilon, point, target }, tr))
}
