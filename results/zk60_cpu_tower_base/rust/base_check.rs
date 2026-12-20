//! Serial BASE continuation. Geometry and keys come from the verifier configuration.
use crate::field::{Fp, Fp2, P};
use crate::{base_arith, mask_path, opening_indices, Digest, StepHash, Transcript};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role { A, H, Joint, W2, W3, W4, BaseMask }

#[derive(Clone, Copy)]
pub struct Shape {
    pub role: Role,
    pub rows: usize,
    pub width: usize,
    pub pads: usize,
    pub checks: usize,
    pub code_log: u32,
}

pub struct Batch {
    pub rows: usize,
    pub width: usize,
    pub weights: Vec<Fp2>,
    pub target: Fp2,
    pub transcript: Transcript,
    pub allow_zero: bool,
}

pub struct Column {
    pub words: Vec<Fp>,
    pub salt: Digest,
    pub path: Vec<Digest>,
}

pub struct Opened {
    pub position: usize,
    pub data: Column,
    pub mask: Column,
}

pub struct Proof {
    pub mask_root: Digest,
    pub mask_target: Fp2,
    pub message: Vec<Fp2>,
    pub pads: Vec<Fp2>,
    pub columns: Vec<Opened>,
}

pub struct Keys {
    pub leaf: Digest,
    pub node: Option<Digest>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal { Geometry, NonCanonical, Authentication, Terminal, DegenerateChallenge }

pub fn shape_bytes(shape: &Shape) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(40);
    bytes.extend_from_slice(&(shape.rows as u64).to_le_bytes());
    bytes.extend_from_slice(&(shape.width as u64).to_le_bytes());
    bytes.extend_from_slice(&(shape.pads as u64).to_le_bytes());
    bytes.extend_from_slice(&(shape.checks as u64).to_le_bytes());
    bytes.extend_from_slice(&(shape.code_log as u64).to_le_bytes());
    bytes
}

pub fn draw_field<H: StepHash>(hash: &H, tr: &mut Transcript, allow_zero: bool)
    -> Result<Fp2, Refusal>
{
    let word = tr.challenge_fp2(hash);
    if !allow_zero && word.is_zero() { return Err(Refusal::DegenerateChallenge); }
    Ok(word)
}

pub fn start<H: StepHash>(hash: &H, shape: &Shape, batch: &Batch,
    root: &Digest, mask_root: &Digest, mask_target: Fp2)
    -> Result<(Transcript, Fp2), Refusal>
{
    if shape.role != Role::W4 || shape.rows != 1 || batch.rows != 1
        || batch.width != shape.width || batch.weights.len() != shape.width {
        return Err(Refusal::Geometry);
    }
    if mask_target.c0.0 >= P || mask_target.c1.0 >= P {
        return Err(Refusal::NonCanonical);
    }
    let mut tr = Transcript {
        state: batch.transcript.state,
        counter: batch.transcript.counter,
        key: batch.transcript.key,
    };
    tr.absorb(hash, b"b6b-base-geometry", &shape_bytes(shape));
    tr.absorb(hash, b"b6b-base-data-root", root);
    tr.absorb(hash, b"b6b-base-independent-mask-root", mask_root);
    tr.absorb_fp2(hash, b"b6b-base-targets", &[batch.target, mask_target]);
    let lambda = draw_field(hash, &mut tr, batch.allow_zero)?;
    Ok((tr, lambda))
}

pub fn positions<H: StepHash>(hash: &H, tr: &mut Transcript, shape: &Shape,
    message: &[Fp2], pads: &[Fp2]) -> Result<Vec<usize>, Refusal>
{
    if message.len() != shape.width || pads.len() != shape.pads {
        return Err(Refusal::Geometry);
    }
    if !base_arith::canonical(message) || !base_arith::canonical(pads) {
        return Err(Refusal::NonCanonical);
    }
    let domain = match base_arith::domain(shape.code_log) {
        Some(value) => value,
        None => return Err(Refusal::Geometry),
    };
    tr.absorb_fp2(hash, b"b6b-base-masked-message", message);
    tr.absorb_fp2(hash, b"b6b-base-masked-pads", pads);
    Ok(opening_indices::indices(tr, hash, shape.checks, domain))
}

pub fn canonical_words(words: &[Fp]) -> bool {
    let mut i = 0;
    while i < words.len() {
        if words[i].0 >= P { return false; }
        i += 1;
    }
    true
}

/// The caller has already checked W4 and its single logical row.
pub fn authenticate_pair<H: StepHash>(hash: &H, keys: &Keys, domain: usize,
    depth: usize, root: Digest, at: usize, column: &Column) -> Result<(), Refusal>
{
    if at >= domain || column.words.len() != 2 || column.path.len() != depth {
        return Err(Refusal::Geometry);
    }
    if !canonical_words(&column.words) { return Err(Refusal::NonCanonical); }
    if mask_path::rejected(hash, Some(keys.leaf), keys.node, root, at,
        &column.words, column.salt, &column.path) {
        return Err(Refusal::Authentication);
    }
    Ok(())
}

pub fn check_column<H: StepHash>(hash: &H, data_keys: &Keys, mask_keys: &Keys,
    shape: &Shape, domain: usize, root: Digest, proof: &Proof, lambda: Fp2,
    wanted: usize, column: &Opened) -> Result<(), Refusal>
{
    if wanted != column.position { return Err(Refusal::Authentication); }
    authenticate_pair(hash, data_keys, domain, shape.code_log as usize,
        root, wanted, &column.data)?;
    authenticate_pair(hash, mask_keys, domain, shape.code_log as usize,
        proof.mask_root, wanted, &column.mask)?;
    let data = Fp2::new(column.data.words[0], column.data.words[1]);
    let mask = Fp2::new(column.mask.words[0], column.mask.words[1]);
    let result = match base_arith::generator_at(&proof.message, &proof.pads, shape.code_log, wanted) {
        Ok(value) => value,
        Err(base_arith::Refusal::Geometry) => return Err(Refusal::Geometry),
        Err(base_arith::Refusal::NonCanonical) => return Err(Refusal::NonCanonical),
    };
    if data.mul(lambda).add(mask) != result { return Err(Refusal::Terminal); }
    Ok(())
}

pub fn check_columns<H: StepHash>(hash: &H, data_keys: &Keys, mask_keys: &Keys,
    shape: &Shape, domain: usize, root: Digest, proof: &Proof, lambda: Fp2,
    positions: &[usize]) -> Result<(), Refusal>
{
    if positions.len() != proof.columns.len() { return Err(Refusal::Geometry); }
    let mut i = 0;
    while i < positions.len() {
        check_column(hash, data_keys, mask_keys, shape, domain, root, proof, lambda,
            positions[i], &proof.columns[i])?;
        i += 1;
    }
    Ok(())
}

pub fn verify<H: StepHash>(hash: &H, data_keys: &Keys, mask_keys: &Keys,
    shape: &Shape, root: Digest, batch: &Batch, proof: &Proof) -> Result<Transcript, Refusal>
{
    let (mut tr, lambda) = start(hash, shape, batch, &root, &proof.mask_root, proof.mask_target)?;
    let positions = positions(hash, &mut tr, shape, &proof.message, &proof.pads)?;
    if positions.len() != proof.columns.len() { return Err(Refusal::Geometry); }
    let expected = proof.mask_target.add(batch.target.mul(lambda));
    if expected != base_arith::dot(&batch.weights, &proof.message) {
        return Err(Refusal::Terminal);
    }
    let domain = match base_arith::domain(shape.code_log) {
        Some(value) => value,
        None => return Err(Refusal::Geometry),
    };
    check_columns(hash, data_keys, mask_keys, shape, domain, root, proof, lambda, &positions)?;
    Ok(tr)
}
