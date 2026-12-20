use std::cell::RefCell;

use slot_ir_eval::accumulator::{Accumulator, Kind, Schedule, SlotShape};
use slot_ir_eval::field::Fp2;
use slot_ir_eval::slot_step::{step, DefinitionBuilder, DefinitionData, Entry, StepRefusal};
use slot_ir_eval::{Digest, Proof, Slot, SlotIr, SlotRefusal, StepHash, Table, Transcript};

fn w(n: u64) -> Fp2 {
    Fp2::from_u64(n)
}

#[derive(Default)]
struct Hash {
    calls: RefCell<Vec<Vec<u8>>>,
}

impl StepHash for Hash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        self.calls.borrow_mut().push(bytes[32..].to_vec());
        if bytes[32..].starts_with(b"squeeze") {
            let counter = u64::from_le_bytes(bytes[39..47].try_into().unwrap());
            let mut result = [0; 32];
            result[..8].copy_from_slice(&(counter + 5).to_le_bytes());
            result
        } else {
            *blake3::keyed_hash(&key.unwrap(), bytes).as_bytes()
        }
    }
}

enum Builder {
    Ordinary,
    DefinitionRefusal,
    PublicLength,
}

impl DefinitionBuilder for Builder {
    fn define(&self, slot: usize, draws: &[Fp2]) -> Result<DefinitionData, u32> {
        assert_eq!(slot, 0);
        assert_eq!(draws, [w(5), w(6)]);
        let tables = match self {
            Self::Ordinary => vec![],
            Self::DefinitionRefusal => return Err(37),
            Self::PublicLength => vec![Table::Public(vec![w(1), w(2)])],
        };
        Ok(DefinitionData {
            core: Slot { ordinal: slot as u64, main_rounds: 0, extension_rounds: 1, degree: 1,
                tables, hosted: vec![], ir: SlotIr { nodes: vec![], terms: vec![] } },
            private_tables: vec![],
            kind: Kind::Standalone,
        })
    }
}

fn fixture() -> (Transcript, Hash, Proof, Schedule, Entry) {
    (
        Transcript { state: [9; 32], counter: 0, key: Some([3; 32]) },
        Hash::default(),
        Proof { scalar: w(7), rounds: vec![vec![w(3), w(4)]], terminals: vec![] },
        Schedule { shape: vec![SlotShape { main: 0, extension: 1, degree: 1 }],
            log_columns: 14, endpoint_log: 12 },
        Entry { slot: 0, draw_count: 2, expected_terms: 0 },
    )
}

fn tags(hash: &Hash) -> Vec<Vec<u8>> {
    hash.calls.borrow().iter().map(|preimage| {
        if preimage.starts_with(b"squeeze") {
            b"squeeze".to_vec()
        } else {
            let size = u64::from_le_bytes(preimage[..8].try_into().unwrap()) as usize;
            preimage[8..8 + size].to_vec()
        }
    }).collect()
}

#[test]
fn accepting_slot_draws_defines_verifies_and_updates() {
    let (mut tr, hash, proof, schedule, entry) = fixture();
    let mut acc = Accumulator::default();
    let out = step(&mut tr, &hash, &Builder::Ordinary, &schedule, &entry, &proof, &mut acc).unwrap();
    assert_eq!(out.draws, vec![w(5), w(6)]);
    assert_eq!(out.verified.c, w(7));
    assert_eq!(out.verified.challenges, vec![w(8)]);
    assert_eq!(acc.challenges, vec![w(7)]);
    assert_eq!(acc.scalars, vec![w(7)]);
    assert_eq!(acc.functionals.len(), 2);
    assert_eq!(tr.counter, 4);
    assert_eq!(tags(&hash), [b"squeeze".as_slice(), b"squeeze", b"pb-slot", b"squeeze",
        b"pb-scalar", b"sc-round", b"squeeze", b"pb-term"]);
}

#[test]
fn definition_and_shape_refusals_stop_before_core_verification() {
    for (builder, expected) in [
        (Builder::DefinitionRefusal, StepRefusal::Definition(37)),
        (Builder::PublicLength, StepRefusal::PublicLength),
    ] {
        let (mut tr, hash, proof, schedule, entry) = fixture();
        let mut acc = Accumulator::default();
        let got = step(&mut tr, &hash, &builder, &schedule, &entry, &proof, &mut acc);
        assert_eq!(got.err(), Some(expected));
        assert_eq!(tags(&hash), [b"squeeze".as_slice(), b"squeeze"]);
        assert_eq!(acc, Accumulator::default());
    }
}

#[test]
fn core_refusal_stops_before_the_accumulator() {
    let (mut tr, hash, mut proof, schedule, entry) = fixture();
    proof.terminals.push(w(42));
    let mut acc = Accumulator::default();
    let got = step(&mut tr, &hash, &Builder::Ordinary, &schedule, &entry, &proof, &mut acc);
    assert_eq!(got.err(), Some(StepRefusal::Verification(SlotRefusal::TerminalCount)));
    assert_eq!(tags(&hash), [b"squeeze".as_slice(), b"squeeze", b"pb-slot", b"squeeze"]);
    assert_eq!(acc, Accumulator::default());
}
