// Source slice for the verifier's publication and weighted-claim loops.

use crate::field::{Fp2, P};
use crate::{Digest, StepHash, Transcript};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ClaimLayout {
    pub width_log: u32,
    pub message_words: usize,
    pub eval_sites: usize,
    pub rows: usize,
    pub capacity_words: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClaimKind {
    UnmaskedEval,
    Site(usize),
    Sum,
}

pub struct ClaimTerm {
    pub row: usize,
    pub column: usize,
    pub log: u32,
    pub coefficient: Fp2,
    pub point: Option<Vec<Fp2>>,
}

pub struct SourceClaim {
    pub layout: ClaimLayout,
    pub kind: ClaimKind,
    pub value: Fp2,
    pub terms: Vec<ClaimTerm>,
}

pub struct WeightedClaimTerm {
    pub row: usize,
    pub column: usize,
    pub len: usize,
    pub coefficient: Fp2,
    pub point: Option<Vec<Fp2>>,
}

pub struct ClaimBatch {
    pub extent: usize,
    pub width: usize,
    pub rounds: usize,
    pub target: Fp2,
    pub terms: Vec<WeightedClaimTerm>,
    pub allow_zero: bool,
}

#[derive(Debug, Eq, PartialEq)]
pub enum ClaimRefusal {
    Geometry,
    ClaimSchedule,
    NonCanonical,
    DegenerateChallenge,
}

fn canonical(x: Fp2) -> bool {
    x.c0.0 < P && x.c1.0 < P
}

fn audit_claims(
    layout: ClaimLayout, claims: &[SourceClaim], h_balance: bool,
) -> Result<(), ClaimRefusal> {
    if Some(claims.len()) != layout.eval_sites.checked_add(usize::from(h_balance)) {
        return Err(ClaimRefusal::ClaimSchedule);
    }
    let mut sites = vec![false; layout.eval_sites];
    let mut i = 0;
    while i < claims.len() {
        let claim = &claims[i];
        if claim.layout != layout {
            return Err(ClaimRefusal::Geometry);
        }
        match claim.kind {
            ClaimKind::Site(site) if i < layout.eval_sites && site < layout.eval_sites => {
                if sites[site] {
                    return Err(ClaimRefusal::ClaimSchedule);
                }
                sites[site] = true;
            }
            ClaimKind::Sum if h_balance && i == layout.eval_sites && claim.value == Fp2::ZERO => {}
            _ => return Err(ClaimRefusal::ClaimSchedule),
        }
        i += 1;
    }
    Ok(())
}

fn copy_point(point: &Option<Vec<Fp2>>) -> Option<Vec<Fp2>> {
    let source = match point {
        Some(source) => source,
        None => return None,
    };
    let mut copy = Vec::with_capacity(source.len());
    let mut i = 0;
    while i < source.len() {
        copy.push(source[i]);
        i += 1;
    }
    Some(copy)
}

fn weighted_claims(
    batch: &mut ClaimBatch, layout: ClaimLayout, base: usize, claims: &[SourceClaim],
    weights: &[Fp2],
) -> Result<(), ClaimRefusal> {
    // Publications have exactly one draw for each ordered claim.
    let mut i = 0;
    while i < claims.len() {
        let claim = &claims[i];
        let weight = weights[i];
        if claim.layout != layout {
            return Err(ClaimRefusal::Geometry);
        }
        if !(canonical(claim.value) && canonical(weight)) {
            return Err(ClaimRefusal::NonCanonical);
        }
        if !batch.allow_zero && weight.is_zero() {
            return Err(ClaimRefusal::DegenerateChallenge);
        }
        batch.target = batch.target.add(weight.mul(claim.value));
        let mut j = 0;
        while j < claim.terms.len() {
            let term = &claim.terms[j];
            batch.terms.push(WeightedClaimTerm {
                row: base + term.row,
                column: term.column,
                len: 1 << term.log,
                coefficient: weight.mul(term.coefficient),
                point: copy_point(&term.point),
            });
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

fn from_weighted(
    a_layout: ClaimLayout, h_layout: ClaimLayout,
    a: &[SourceClaim], h: &[SourceClaim], a_weights: &[Fp2], h_weights: &[Fp2],
    allow_zero: bool,
) -> Result<ClaimBatch, ClaimRefusal> {
    if a.is_empty() || h.is_empty() {
        return Err(ClaimRefusal::Geometry);
    }
    audit_claims(a_layout, a, false)?;
    audit_claims(h_layout, h, true)?;
    let rows = a_layout.rows.checked_add(h_layout.rows).ok_or(ClaimRefusal::Geometry)?;
    let extent = rows.checked_next_power_of_two().ok_or(ClaimRefusal::Geometry)?;
    let rounds = extent.trailing_zeros() as usize;
    let width = 1usize << a_layout.width_log;
    if 1 + 2 * rounds > width || extent.checked_mul(width).is_none() {
        return Err(ClaimRefusal::Geometry);
    }
    let mut batch = ClaimBatch {
        extent, width, rounds, target: Fp2::ZERO, terms: Vec::new(), allow_zero,
    };
    weighted_claims(&mut batch, a_layout, 0, a, a_weights)?;
    weighted_claims(&mut batch, h_layout, a_layout.rows, h, h_weights)?;
    Ok(batch)
}

fn values(claims: &[SourceClaim]) -> Vec<Fp2> {
    let mut out = Vec::with_capacity(claims.len());
    let mut i = 0;
    while i < claims.len() {
        out.push(claims[i].value);
        i += 1;
    }
    out
}

fn draw_weights<H: StepHash>(
    hash: &H, tr: &mut Transcript, count: usize, allow_zero: bool,
) -> Result<Vec<Fp2>, ClaimRefusal> {
    let mut weights = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        let weight = tr.challenge_fp2(hash);
        if !allow_zero && weight.is_zero() {
            return Err(ClaimRefusal::DegenerateChallenge);
        }
        weights.push(weight);
        i += 1;
    }
    Ok(weights)
}

fn source_anchor<H: StepHash>(
    hash: &H, opening_key: Digest, profile_key: Digest, tr: &Transcript,
) -> Digest {
    let mut parent = Transcript {
        state: hash.digest(
            Some(opening_key),
            b"hashline-v1/b6b-source-bat-outer-anchor",
        ),
        counter: 0,
        key: Some(opening_key),
    };
    parent.absorb(hash, b"b6b-outer-profile-key", &profile_key);
    parent.absorb(hash, b"b6b-outer-state", &tr.state);
    parent.absorb(hash, b"b6b-outer-counter", &tr.counter.to_le_bytes());
    parent.state
}

/// Read the A and H claims in the verifier's order. This slice starts after
/// the verifier has constructed a paired layout and its admitted source terms.
pub fn bind_claims<H: StepHash>(
    hash: &H, outer: &Transcript, opening_key: Digest, a_root: Digest, h_root: Digest,
    a_layout: ClaimLayout, h_layout: ClaimLayout, a: &[SourceClaim], h: &[SourceClaim],
    allow_zero: bool,
) -> Result<(Transcript, Digest, ClaimBatch), ClaimRefusal> {
    let profile_key = outer.key.ok_or(ClaimRefusal::Geometry)?;
    let mut trial = Transcript { state: outer.state, counter: outer.counter, key: outer.key };
    trial.absorb(hash, b"b6b-source-bat-a-root", &a_root);
    trial.absorb(hash, b"b6b-source-bat-h-root", &h_root);
    trial.absorb_fp2(hash, b"b6b-source-bat-a-values", &values(a));
    trial.absorb_fp2(hash, b"b6b-source-bat-h-values", &values(h));
    let a_weights = draw_weights(hash, &mut trial, a.len(), allow_zero)?;
    let h_weights = draw_weights(hash, &mut trial, h.len(), allow_zero)?;
    let batch = from_weighted(a_layout, h_layout, a, h, &a_weights, &h_weights, allow_zero)?;
    let parent = source_anchor(hash, opening_key, profile_key, &trial);
    Ok((trial, parent, batch))
}
