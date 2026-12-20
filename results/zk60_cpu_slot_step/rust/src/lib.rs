pub mod field;
use field::{Fp, Fp2};

include!("rs_sumcheck.rs");
include!("rs_terminals.rs");
include!("rs_ir.rs");

pub struct Slot {
    pub ordinal: u64,
    pub main_rounds: usize,
    pub extension_rounds: usize,
    pub degree: usize,
    pub tables: Vec<Table>,
    pub hosted: Vec<(usize, Fp2)>,
    pub ir: SlotIr,
}

pub struct Proof {
    pub scalar: Fp2,
    pub rounds: Vec<Vec<Fp2>>,
    pub terminals: Vec<Fp2>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum SlotRefusal {
    ZeroC,
    TerminalCount,
    Sumcheck(Refusal),
    DegenerateExtension,
}

#[derive(Debug, Eq, PartialEq)]
pub struct Verified {
    pub c: Fp2,
    pub claimed: Fp2,
    pub final_claim: Fp2,
    pub challenges: Vec<Fp2>,
    pub table_values: Vec<Fp2>,
    pub polynomial: Fp2,
    pub mask_value: Fp2,
}

fn private_count(tables: &[Table]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < tables.len() {
        if matches!(tables[i], Table::Private) {
            count += 1;
        }
        i += 1;
    }
    count
}

fn claimed_sum(scalar: Fp2, hosted: &[(usize, Fp2)], prior: &[Fp2]) -> Fp2 {
    let mut claim = scalar;
    let mut i = 0;
    while i < hosted.len() {
        let (index, coef) = hosted[i];
        claim = claim.add(coef.mul(prior[index]));
        i += 1;
    }
    claim
}

fn degenerate(challenges: &[Fp2], main: usize) -> bool {
    let mut i = main;
    while i < challenges.len() {
        let challenge = challenges[i];
        if challenge.is_zero() || challenge == Fp2::ONE {
            return true;
        }
        i += 1;
    }
    false
}

/// The scheduled verifier arm through its last transcript absorb. The caller
/// supplies checked geometry, hosted indices, a decoded proof, and a valid IR.
pub fn verify<H: StepHash>(
    hash: &H,
    tr: &mut Transcript,
    slot: &Slot,
    prior: &[Fp2],
    proof: &Proof,
) -> Result<Verified, SlotRefusal> {
    tr.absorb(hash, b"pb-slot", &slot.ordinal.to_le_bytes());
    let c = tr.challenge_fp2(hash);
    if c.is_zero() {
        return Err(SlotRefusal::ZeroC);
    }
    if proof.terminals.len() != private_count(&slot.tables) {
        return Err(SlotRefusal::TerminalCount);
    }
    tr.absorb_fp2(hash, b"pb-scalar", &[proof.scalar]);
    let claimed = claimed_sum(proof.scalar, &slot.hosted, prior);
    let count = slot.main_rounds + slot.extension_rounds;
    let (final_claim, challenges) =
        match sumcheck(hash, tr, claimed, slot.degree, count, &proof.rounds) {
            Ok(accepted) => accepted,
            Err(reason) => return Err(SlotRefusal::Sumcheck(reason)),
        };
    let table_values = terminal_values(
        &slot.tables,
        &proof.terminals,
        &challenges,
        slot.main_rounds,
    );
    let polynomial = evaluate(&slot.ir, &table_values);
    let mask_value = final_claim.sub(polynomial).mul(c.inv());
    if degenerate(&challenges, slot.main_rounds) {
        return Err(SlotRefusal::DegenerateExtension);
    }
    tr.absorb_fp2(hash, b"pb-term", &proof.terminals);
    Ok(Verified {
        c,
        claimed,
        final_claim,
        challenges,
        table_values,
        polynomial,
        mask_value,
    })
}
