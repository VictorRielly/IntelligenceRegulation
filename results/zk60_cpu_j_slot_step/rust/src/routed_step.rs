use crate::accumulator::{
    append_functionals, build_claim, claim_point, push_claim, Accumulator, Claims, Commitment, PrivateTable,
    Schedule,
};
use crate::field::Fp2;
use crate::slot_step::{
    definition_draws, entry_checks, Accepted, DefinitionBuilder, Entry, StepRefusal,
};
use crate::{selector, verify, Proof, StepHash, Transcript, Verified};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lane {
    Input,
    Output,
}

#[derive(Clone, Copy)]
pub struct Routes {
    pub input: bool,
    pub output: bool,
}

pub struct TermClaim {
    pub offset: usize,
    pub log_size: u32,
    pub coefficient: Fp2,
    pub point: Vec<Fp2>,
    pub mask: Fp2,
    pub value: Fp2,
}

pub enum RoutedRefusal {
    Step(StepRefusal),
    TerminalLayout,
    TerminalRecord,
}

fn selected(routes: Routes, slot: usize) -> Option<Lane> {
    match slot {
        21 if routes.input => Some(Lane::Input),
        22 if routes.output => Some(Lane::Output),
        _ => None,
    }
}

fn lane_of(commitment: Commitment) -> Option<Lane> {
    match commitment {
        Commitment::Input => Some(Lane::Input),
        Commitment::Output => Some(Lane::Output),
        Commitment::A | Commitment::H => None,
    }
}

fn same_lane(a: Lane, b: Lane) -> bool {
    matches!((a, b), (Lane::Input, Lane::Input) | (Lane::Output, Lane::Output))
}

fn count_route(lane: Lane, commitment: Commitment, hits: usize, other: bool) -> (usize, bool) {
    match lane_of(commitment) {
        Some(found) if same_lane(found, lane) => (hits + 1, other),
        Some(_) => (hits, true),
        None => (hits, other),
    }
}

fn route_ok(lane: Lane, tables: &[PrivateTable]) -> bool {
    let mut hits = 0usize;
    let mut other = false;
    let mut i = 0;
    while i < tables.len() {
        (hits, other) = count_route(lane, tables[i].commitment, hits, other);
        i += 1;
    }
    hits == 1 && !other
}

fn route_checks(lane: Option<Lane>, tables: &[PrivateTable]) -> bool {
    match lane {
        Some(chosen) => route_ok(chosen, tables),
        None => true,
    }
}

fn record(
    table: &PrivateTable,
    point: Vec<Fp2>,
    data_coefficient: Fp2,
    mask: Fp2,
    value: Fp2,
) -> Option<TermClaim> {
    if table.slices.len() != 1 || table.log_size as u64 > u32::MAX as u64 {
        return None;
    }
    let (offset, coefficient) = table.slices[0];
    Some(TermClaim {
        offset,
        log_size: table.log_size as u32,
        coefficient: coefficient.mul(data_coefficient),
        point,
        mask,
        value,
    })
}

fn route_table(lane: Option<Lane>, commitment: Commitment) -> Option<Lane> {
    match (lane, lane_of(commitment)) {
        (Some(chosen), Some(found)) if same_lane(chosen, found) => Some(chosen),
        _ => None,
    }
}

fn emit_claim(
    claims: &mut Claims,
    records: &mut Vec<(Lane, TermClaim)>,
    schedule: &Schedule,
    route: Option<Lane>,
    table: &PrivateTable,
    point: Vec<Fp2>,
    data_coefficient: Fp2,
    mask: Fp2,
    value: Fp2,
) -> bool {
    match route {
        Some(chosen) => match record(table, point, data_coefficient, mask, value) {
            Some(item) => {
                records.push((chosen, item));
                true
            }
            None => false,
        },
        None => {
            let row_log = match table.commitment {
                Commitment::A | Commitment::H => schedule.log_columns,
                Commitment::Input | Commitment::Output => schedule.endpoint_log,
            };
            let claim = build_claim(table, row_log, &point, data_coefficient, mask, value);
            push_claim(claims, table.commitment, claim);
            true
        }
    }
}

fn routed_claims(
    claims: &mut Claims,
    schedule: &Schedule,
    lane: Option<Lane>,
    tables: &[PrivateTable],
    rho: &[Fp2],
    extension: &[Fp2],
    terms: &[Fp2],
) -> Result<Vec<(Lane, TermClaim)>, RoutedRefusal> {
    let data_coefficient = selector(extension, 0);
    let mut records = Vec::new();
    let mut valid = true;
    let mut i = 0;
    while i < tables.len() && valid {
        let table = &tables[i];
        let round = table.extension_round;
        let mut mask = extension[round];
        let mut j = round + 1;
        while j < extension.len() {
            mask = mask.mul(Fp2::ONE.sub(extension[j]));
            j += 1;
        }
        let point = claim_point(table, rho);
        let route = route_table(lane, table.commitment);
        valid = emit_claim(claims, &mut records, schedule, route, table, point, data_coefficient, mask, terms[i]);
        i += 1;
    }
    if valid {
        Ok(records)
    } else {
        Err(RoutedRefusal::TerminalRecord)
    }
}

fn finish_routed(
    acc: &mut Accumulator,
    schedule: &Schedule,
    entry: &Entry,
    definition: &crate::slot_step::DefinitionData,
    route: Option<Lane>,
    proof: &Proof,
    draws: Vec<Fp2>,
    verified: Verified,
) -> Result<(Accepted, Vec<(Lane, TermClaim)>), RoutedRefusal> {
    let main = schedule.shape[entry.slot].main;
    let records = match routed_claims(
        &mut acc.claims,
        schedule,
        route,
        &definition.private_tables,
        &verified.challenges[..main],
        &verified.challenges[main..],
        &proof.terminals,
    ) {
        Ok(records) => records,
        Err(reason) => return Err(reason),
    };
    append_functionals(
        acc,
        schedule,
        entry.slot,
        definition.kind,
        &definition.core.hosted,
        verified.c,
        proof.scalar,
        &verified.challenges,
        verified.mask_value,
    );
    acc.challenges.push(verified.c);
    acc.scalars.push(proof.scalar);
    Ok((Accepted { draws, verified }, records))
}

fn checked_routed<H: StepHash>(
    tr: &mut Transcript,
    hash: &H,
    acc: &mut Accumulator,
    schedule: &Schedule,
    entry: &Entry,
    definition: &crate::slot_step::DefinitionData,
    route: Option<Lane>,
    proof: &Proof,
    draws: Vec<Fp2>,
) -> Result<(Accepted, Vec<(Lane, TermClaim)>), RoutedRefusal> {
    if let Err(reason) = entry_checks(entry, acc, definition) {
        return Err(RoutedRefusal::Step(reason));
    }
    let verified = match verify(hash, tr, &definition.core, &acc.scalars, proof) {
        Ok(value) => value,
        Err(reason) => return Err(RoutedRefusal::Step(StepRefusal::Verification(reason))),
    };
    finish_routed(acc, schedule, entry, definition, route, proof, draws, verified)
}

/// Shared verifier phases followed by the selected record and ordinary claims.
/// The census consumes the returned records at the existing stage interface.
pub fn step<H: StepHash, D: DefinitionBuilder>(
    tr: &mut Transcript,
    hash: &H,
    builder: &D,
    schedule: &Schedule,
    entry: &Entry,
    routes: Routes,
    proof: &Proof,
    acc: &mut Accumulator,
) -> Result<(Accepted, Vec<(Lane, TermClaim)>), RoutedRefusal> {
    let draws = definition_draws(tr, hash, entry.draw_count);
    let definition = match builder.define(entry.slot, &draws) {
        Ok(value) => value,
        Err(reason) => return Err(RoutedRefusal::Step(StepRefusal::Definition(reason))),
    };
    let route = selected(routes, entry.slot);
    if !route_checks(route, &definition.private_tables) {
        return Err(RoutedRefusal::TerminalLayout);
    }
    checked_routed(tr, hash, acc, schedule, entry, &definition, route, proof, draws)
}
