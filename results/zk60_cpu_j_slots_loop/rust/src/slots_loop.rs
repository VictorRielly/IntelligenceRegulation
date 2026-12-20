use crate::accumulator::{copy_tail, Accumulator, Schedule};
use crate::field::Fp2;
use crate::routed_step::{self, Lane, RoutedRefusal, Routes, TermClaim};
use crate::slot_step::{Accepted, DefinitionBuilder, DefinitionData, Entry};
use crate::{Proof, StepHash, Transcript};

pub struct History {
    pub beta: Fp2,
    pub gamma: Fp2,
    pub alpha: Fp2,
    pub draws: Vec<Vec<Fp2>>,
}

pub trait BlockDefinitionBuilder {
    fn define(&self, slot: usize, history: &History, draws: &[Fp2]) -> Result<DefinitionData, u32>;
}

struct AtHistory<'a, B> {
    builder: &'a B,
    history: &'a History,
}

impl<B: BlockDefinitionBuilder> DefinitionBuilder for AtHistory<'_, B> {
    fn define(&self, slot: usize, draws: &[Fp2]) -> Result<DefinitionData, u32> {
        self.builder.define(slot, self.history, draws)
    }
}

pub struct CompletedSlot {
    pub accepted: Accepted,
    pub records: Vec<(Lane, TermClaim)>,
}

pub struct LoopRefusal {
    pub slot: usize,
    pub reason: RoutedRefusal,
}

/// The caller supplies the checked frame's proof and schedule vectors of equal
/// length. The history is extended only after the current slot accepts.
pub fn run<H: StepHash, B: BlockDefinitionBuilder>(
    tr: &mut Transcript,
    hash: &H,
    builder: &B,
    schedule: &Schedule,
    entries: &[Entry],
    routes: Routes,
    proofs: &[Proof],
    acc: &mut Accumulator,
    history: &mut History,
) -> Result<Vec<CompletedSlot>, LoopRefusal> {
    let mut completed = Vec::new();
    let mut refusal = None;
    let mut i = 0;
    while i < proofs.len() && refusal.is_none() {
        let entry = &entries[i];
        let binding = AtHistory { builder, history };
        match routed_step::step(tr, hash, &binding, schedule, entry, routes, &proofs[i], acc) {
            Ok((accepted, records)) => {
                history.draws.push(copy_tail(&accepted.draws, 0));
                completed.push(CompletedSlot { accepted, records });
            }
            Err(reason) => refusal = Some(LoopRefusal { slot: entry.slot, reason }),
        }
        i += 1;
    }
    match refusal {
        Some(first) => Err(first),
        None => Ok(completed),
    }
}
