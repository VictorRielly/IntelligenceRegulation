// First-BAT term application. Equal (column, span, point) keys share one dyadic expansion.
use crate::batch_claims::WeightedClaimTerm;
use crate::field::Fp2;
use crate::first_column::row_weight;

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
}

struct PreparedTerm {
    column: usize,
    len: usize,
    point: Option<Vec<Fp2>>,
    amount: Fp2,
}

fn same_coordinates(a: &[Fp2], b: &[Fp2]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_key(a: &PreparedTerm, b: &PreparedTerm) -> bool {
    if a.column != b.column || a.len != b.len {
        return false;
    }
    match (&a.point, &b.point) {
        (None, None) => true,
        (Some(x), Some(y)) => same_coordinates(x, y),
        _ => false,
    }
}

fn insert(terms: &mut Vec<PreparedTerm>, term: PreparedTerm) {
    let mut i = 0;
    while i < terms.len() && !matches_key(&terms[i], &term) {
        i += 1;
    }
    if i < terms.len() {
        let amount = terms[i].amount.add(term.amount);
        terms[i].amount = amount;
    } else {
        terms.push(term);
    }
}

fn copy_point(coordinates: &[Fp2]) -> Vec<Fp2> {
    let mut out = Vec::with_capacity(coordinates.len());
    let mut i = 0;
    while i < coordinates.len() {
        out.push(coordinates[i]);
        i += 1;
    }
    out
}

fn prepare(
    t: &WeightedClaimTerm, width: usize, fold_point: &[Fp2], scale: Fp2,
) -> Result<PreparedTerm, Refusal> {
    let end = t.column.checked_add(t.len).ok_or(Refusal::Geometry)?;
    if end > width {
        return Err(Refusal::Geometry);
    }
    let point = match &t.point {
        Some(coordinates) => {
            if coordinates.len() >= usize::BITS as usize || t.len != 1usize << coordinates.len() {
                return Err(Refusal::Geometry);
            }
            Some(copy_point(coordinates))
        }
        None => None,
    };
    let amount = scale.mul(t.coefficient).mul(row_weight(fold_point, t.row));
    Ok(PreparedTerm { column: t.column, len: t.len, point, amount })
}

fn expand_point(dst: &mut [Fp2], point: &[Fp2], amount: Fp2) {
    if point.is_empty() {
        dst[0] = dst[0].add(amount);
    } else {
        let right_amount = amount.mul(point[0]);
        let left_amount = amount.sub(right_amount);
        let (left, right) = dst.split_at_mut(dst.len() / 2);
        expand_point(left, &point[1..], left_amount);
        expand_point(right, &point[1..], right_amount);
    }
}

fn add_constant(dst: &mut [Fp2], amount: Fp2) {
    let mut i = 0;
    while i < dst.len() {
        dst[i] = dst[i].add(amount);
        i += 1;
    }
}

fn add_term(weights: &mut [Fp2], term: &PreparedTerm) {
    match &term.point {
        Some(point) => expand_point(&mut weights[term.column..term.column + term.len], point, term.amount),
        None => add_constant(&mut weights[term.column..term.column + term.len], term.amount),
    }
}

fn prepare_terms(
    terms: &[WeightedClaimTerm], width: usize, fold_point: &[Fp2], scale: Fp2,
) -> Result<Vec<PreparedTerm>, Refusal> {
    let mut prepared = Vec::with_capacity(terms.len());
    let mut i = 0;
    while i < terms.len() {
        let term = prepare(&terms[i], width, fold_point, scale)?;
        insert(&mut prepared, term);
        i += 1;
    }
    Ok(prepared)
}

fn apply_terms(weights: &mut [Fp2], prepared: &[PreparedTerm]) {
    let mut i = 0;
    while i < prepared.len() {
        add_term(weights, &prepared[i]);
        i += 1;
    }
}

/// Validate the whole term list, then update only the outgoing data section.
pub fn add_identical_terms(
    weights: &mut [Fp2], terms: &[WeightedClaimTerm], fold_point: &[Fp2], scale: Fp2,
) -> Result<(), Refusal> {
    if fold_point.len() > usize::BITS as usize {
        return Err(Refusal::Geometry);
    }
    let prepared = prepare_terms(terms, weights.len(), fold_point, scale)?;
    apply_terms(weights, &prepared);
    Ok(())
}
