use crate::accumulator::{apply_slot, Accumulator, Kind, PrivateTable, Schedule};
use crate::field::Fp2;
use crate::{verify, Proof, Slot, SlotRefusal, StepHash, Table, Transcript, Verified};

pub struct DefinitionData {
    pub core: Slot,
    pub private_tables: Vec<PrivateTable>,
    pub kind: Kind,
}

/// The adapter owns the public statement context and the previous definitions' history.
pub trait DefinitionBuilder {
    fn define(&self, slot: usize, draws: &[Fp2]) -> Result<DefinitionData, u32>;
}

pub struct Entry {
    pub slot: usize,
    pub draw_count: usize,
    pub expected_terms: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum StepRefusal {
    Definition(u32),
    Schedule,
    PrivateShape,
    PublicLength,
    Verification(SlotRefusal),
}

pub struct Accepted {
    pub draws: Vec<Fp2>,
    pub verified: Verified,
}

fn private_shape_ok(tables: &[PrivateTable], extension_rounds: usize) -> bool {
    let mut valid = true;
    let mut index = 0;
    while index < tables.len() && valid {
        let table = &tables[index];
        valid = table.extension_round < extension_rounds && table.point.len() == table.log_size;
        index += 1;
    }
    valid
}

fn public_lengths_ok(tables: &[Table], main_rounds: usize) -> bool {
    let mut valid = true;
    let mut index = 0;
    while index < tables.len() && valid {
        if let Table::Public(values) = &tables[index] {
            valid = values.len() == 1usize << main_rounds;
        }
        index += 1;
    }
    valid
}

fn entry_checks(
    entry: &Entry,
    acc: &Accumulator,
    definition: &DefinitionData,
) -> Result<(), StepRefusal> {
    let core = &definition.core;
    let host = matches!(definition.kind, Kind::Host);
    if core.ordinal != entry.slot as u64
        || entry.slot != acc.challenges.len()
        || definition.private_tables.len() != entry.expected_terms
        || host == core.hosted.is_empty()
    {
        return Err(StepRefusal::Schedule);
    }
    if !private_shape_ok(&definition.private_tables, core.extension_rounds) {
        return Err(StepRefusal::PrivateShape);
    }
    if !public_lengths_ok(&core.tables, core.main_rounds) {
        return Err(StepRefusal::PublicLength);
    }
    Ok(())
}

fn definition_draws<H: StepHash>(tr: &mut Transcript, hash: &H, count: usize) -> Vec<Fp2> {
    let mut draws = Vec::new();
    let mut i = 0;
    while i < count {
        draws.push(tr.challenge_fp2(hash));
        i += 1;
    }
    draws
}

pub fn step<H: StepHash, D: DefinitionBuilder>(
    tr: &mut Transcript,
    hash: &H,
    builder: &D,
    schedule: &Schedule,
    entry: &Entry,
    proof: &Proof,
    acc: &mut Accumulator,
) -> Result<Accepted, StepRefusal> {
    let draws = definition_draws(tr, hash, entry.draw_count);
    let definition = match builder.define(entry.slot, &draws) {
        Ok(value) => value,
        Err(reason) => return Err(StepRefusal::Definition(reason)),
    };
    entry_checks(entry, acc, &definition)?;
    let verified = match verify(hash, tr, &definition.core, &acc.scalars, proof) {
        Ok(value) => value,
        Err(reason) => return Err(StepRefusal::Verification(reason)),
    };
    apply_slot(
        acc,
        schedule,
        entry.slot,
        definition.kind,
        &definition.private_tables,
        &definition.core.hosted,
        verified.c,
        proof.scalar,
        &verified.challenges,
        &proof.terminals,
        verified.mask_value,
    );
    Ok(Accepted { draws, verified })
}
