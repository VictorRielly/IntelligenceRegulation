// Ordered A/H openings for the first rung, using the published column authenticator.
use crate::field::{Fp, Fp2};
use crate::first_column::{fold_authenticated, Generator};
use crate::Digest;
use cpu_merkle_authenticate::{proposed_authenticate, MerkleHash};

pub struct Column {
    pub words: Vec<u64>,
    pub salt: Digest,
    pub path: Vec<Digest>,
}

pub struct OldPair {
    pub position: usize,
    pub a: Column,
    pub h: Column,
}

pub struct AuthShape {
    pub domain: usize,
    pub rows: usize,
    pub depth: usize,
    pub leaf: Digest,
    pub node: Option<Digest>,
}

pub struct FirstShapes {
    pub a: AuthShape,
    pub h: AuthShape,
    pub rounds: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
    Position,
    Column,
    Fold,
}

fn a_words(words: &[u64]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(words.len());
    let mut i = 0;
    while i < words.len() {
        out.push(Fp(words[i]));
        i += 1;
    }
    out
}

fn read_pair<B: MerkleHash>(
    backend: &B, shapes: &FirstShapes, a_root: &Digest, h_root: &Digest,
    point: &[Fp2], at: usize, opened: &OldPair,
) -> Result<Generator, Refusal> {
    if at != opened.position {
        return Err(Refusal::Position);
    }
    let a = &shapes.a;
    let h = &shapes.h;
    let h_lanes = h.rows.checked_add(2).ok_or(Refusal::Geometry)?;
    if let Err(_) = proposed_authenticate(backend, a.domain, a.rows, a.depth, Some(a.leaf),
        a.node, a_root, at, &opened.a.words, opened.a.salt, &opened.a.path)
    {
        return Err(Refusal::Column);
    }
    if let Err(_) = proposed_authenticate(backend, h.domain, h_lanes, h.depth, Some(h.leaf),
        h.node, h_root, at, &opened.h.words, opened.h.salt, &opened.h.path)
    {
        return Err(Refusal::Column);
    }
    let data_a = a_words(&opened.a.words);
    let (h_data, h_mask) = opened.h.words.split_at(h.rows);
    let data_h = a_words(h_data);
    let mask = Fp2::new(Fp(h_mask[0]), Fp(h_mask[1]));
    match fold_authenticated(at, &data_a, &data_h, mask, point, a.rows, h.rows, shapes.rounds) {
        Ok(target) => Ok(target),
        Err(_) => Err(Refusal::Fold),
    }
}

pub fn read_old_columns<B: MerkleHash>(
    backend: &B, shapes: &FirstShapes, a_root: &Digest, h_root: &Digest,
    point: &[Fp2], positions: &[usize], opened: &[OldPair],
) -> Result<Vec<Generator>, Refusal> {
    if positions.len() != opened.len() {
        return Err(Refusal::Geometry);
    }
    let mut out = Vec::with_capacity(positions.len());
    let mut i = 0;
    while i < positions.len() {
        let target = read_pair(backend, shapes, a_root, h_root, point, positions[i], &opened[i])?;
        out.push(target);
        i += 1;
    }
    Ok(out)
}
