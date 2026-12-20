use crate::field::Fp2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Commitment {
    A,
    H,
    Input,
    Output,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coordinate {
    Challenge(usize),
    Complement(usize),
    Fixed(Fp2),
}

pub struct PrivateTable {
    pub commitment: Commitment,
    pub slices: Vec<(usize, Fp2)>,
    pub log_size: usize,
    pub point: Vec<Coordinate>,
    pub mask_row: usize,
    pub extension_round: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Part {
    pub offset: usize,
    pub log_size: usize,
    pub coefficient: Fp2,
    pub point: Vec<Fp2>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Claim {
    pub parts: Vec<Part>,
    pub value: Fp2,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Claims {
    pub a: Vec<Claim>,
    pub h: Vec<Claim>,
    pub input: Vec<Claim>,
    pub output: Vec<Claim>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Functional {
    pub weights: Vec<(usize, Vec<Fp2>)>,
    pub value: Fp2,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Accumulator {
    pub challenges: Vec<Fp2>,
    pub scalars: Vec<Fp2>,
    pub claims: Claims,
    pub functionals: Vec<Functional>,
    pub host_functionals: Vec<Functional>,
}

#[derive(Clone, Copy)]
pub enum Kind {
    Private,
    Standalone,
    Host,
}

#[derive(Clone, Copy)]
pub struct SlotShape {
    pub main: usize,
    pub extension: usize,
    pub degree: usize,
}

pub struct Schedule {
    pub shape: Vec<SlotShape>,
    pub log_columns: usize,
    pub endpoint_log: usize,
}

fn copy_tail(point: &[Fp2], start: usize) -> Vec<Fp2> {
    let mut result = Vec::new();
    let mut i = start;
    while i < point.len() {
        result.push(point[i]);
        i += 1;
    }
    result
}

fn claim_point(table: &PrivateTable, rho: &[Fp2]) -> Vec<Fp2> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < table.point.len() {
        let value = match table.point[i] {
            Coordinate::Challenge(index) => rho[index],
            Coordinate::Complement(index) => Fp2::ONE.sub(rho[index]),
            Coordinate::Fixed(value) => value,
        };
        result.push(value);
        i += 1;
    }
    result
}

fn build_claim(
    table: &PrivateTable,
    row_log: usize,
    point: &[Fp2],
    cd: Fp2,
    cm: Fp2,
    value: Fp2,
) -> Claim {
    let width = 1usize << row_log;
    let log_mask = if table.log_size < row_log { table.log_size } else { row_log };
    let column = if table.log_size < row_log { table.slices[0].0 % width } else { 0 };
    let tail = table.log_size - log_mask;
    let mut parts = Vec::new();
    let mut i = 0;
    while i < table.slices.len() {
        let (offset, coefficient) = table.slices[i];
        parts.push(Part {
            offset,
            log_size: table.log_size,
            coefficient: coefficient.mul(cd),
            point: copy_tail(point, 0),
        });
        i += 1;
    }
    parts.push(Part {
        offset: table.mask_row * width + column,
        log_size: log_mask,
        coefficient: cm.mul(Fp2::ONE),
        point: copy_tail(point, tail),
    });
    parts.push(Part {
        offset: (table.mask_row + 1) * width + column,
        log_size: log_mask,
        coefficient: cm.mul(Fp2::U),
        point: copy_tail(point, tail),
    });
    Claim { parts, value }
}

fn push_claim(claims: &mut Claims, commitment: Commitment, claim: Claim) {
    match commitment {
        Commitment::A => claims.a.push(claim),
        Commitment::H => claims.h.push(claim),
        Commitment::Input => claims.input.push(claim),
        Commitment::Output => claims.output.push(claim),
    }
}

fn append_claims(
    claims: &mut Claims,
    schedule: &Schedule,
    tables: &[PrivateTable],
    rho: &[Fp2],
    extension: &[Fp2],
    terms: &[Fp2],
) {
    let cd = crate::selector(extension, 0);
    let mut i = 0;
    while i < tables.len() {
        let table = &tables[i];
        let round = table.extension_round;
        let mut cm = extension[round];
        let mut j = round + 1;
        while j < extension.len() {
            cm = cm.mul(Fp2::ONE.sub(extension[j]));
            j += 1;
        }
        let row_log = match table.commitment {
            Commitment::A | Commitment::H => schedule.log_columns,
            Commitment::Input | Commitment::Output => schedule.endpoint_log,
        };
        let point = claim_point(table, rho);
        let claim = build_claim(table, row_log, &point, cd, cm, terms[i]);
        push_claim(claims, table.commitment, claim);
        i += 1;
    }
}

fn scaled_sum_weights(shape: SlotShape, scale: Fp2) -> Vec<Fp2> {
    let rounds = shape.main + shape.extension;
    let count = rounds * shape.degree;
    let mut weights = Vec::new();
    weights.push(Fp2::from_u64(1u64 << rounds).mul(scale));
    weights.push(Fp2::ONE.mul(scale));
    let remaining = Fp2::from_u64(1u64 << (rounds - 1)).mul(scale);
    let mut i = 0;
    while i < count {
        weights.push(remaining);
        i += 1;
    }
    weights
}

fn eval_weights(challenges: &[Fp2], degree: usize) -> Vec<Fp2> {
    let mut product = Fp2::ONE;
    let mut i = 0;
    while i < challenges.len() {
        product = product.mul(challenges[i]);
        i += 1;
    }
    let mut weights = Vec::new();
    weights.push(Fp2::ONE);
    weights.push(product);
    let mut j = 0;
    while j < challenges.len() {
        let mut power = Fp2::ONE;
        let mut e = 0;
        while e < degree {
            power = power.mul(challenges[j]);
            weights.push(power);
            e += 1;
        }
        j += 1;
    }
    weights
}

fn evaluation(slot: usize, challenges: &[Fp2], degree: usize, value: Fp2) -> Functional {
    let mut weights = Vec::new();
    weights.push((slot, eval_weights(challenges, degree)));
    Functional { weights, value }
}

fn append_functionals(
    acc: &mut Accumulator,
    schedule: &Schedule,
    slot: usize,
    kind: Kind,
    hosted: &[(usize, Fp2)],
    c: Fp2,
    scalar: Fp2,
    full: &[Fp2],
    mask_value: Fp2,
) {
    let shape = schedule.shape[slot];
    match kind {
        Kind::Standalone => {
            let mut weights = Vec::new();
            weights.push((slot, scaled_sum_weights(shape, c)));
            acc.functionals.push(Functional { weights, value: scalar });
        }
        Kind::Host => {
            let mut weights = Vec::new();
            weights.push((slot, scaled_sum_weights(shape, c)));
            let mut i = 0;
            while i < hosted.len() {
                let (position, coefficient) = hosted[i];
                let scale = coefficient.mul(acc.challenges[position]).neg();
                weights.push((position, scaled_sum_weights(schedule.shape[position], scale)));
                i += 1;
            }
            acc.host_functionals.push(Functional { weights, value: scalar });
        }
        Kind::Private => {}
    }
    acc.functionals.push(evaluation(slot, full, shape.degree, mask_value));
}

/// Apply the shared verifier effects after the slot's last absorb.
/// Tables are the ordered private subsequence of the checked definition.
pub fn apply_slot(
    acc: &mut Accumulator,
    schedule: &Schedule,
    slot: usize,
    kind: Kind,
    tables: &[PrivateTable],
    hosted: &[(usize, Fp2)],
    c: Fp2,
    scalar: Fp2,
    full: &[Fp2],
    terms: &[Fp2],
    mask_value: Fp2,
) {
    let main = schedule.shape[slot].main;
    append_claims(&mut acc.claims, schedule, tables, &full[..main], &full[main..], terms);
    append_functionals(acc, schedule, slot, kind, hosted, c, scalar, full, mask_value);
    acc.challenges.push(c);
    acc.scalars.push(scalar);
}
