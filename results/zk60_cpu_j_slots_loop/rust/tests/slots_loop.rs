use std::cell::Cell;

use slot_ir_eval::accumulator::{Accumulator, Commitment, Kind, PrivateTable, Schedule, SlotShape};
use slot_ir_eval::field::Fp2;
use slot_ir_eval::routed_step::{Lane, RoutedRefusal, Routes};
use slot_ir_eval::slot_step::{DefinitionData, Entry, StepRefusal};
use slot_ir_eval::slots_loop::{run, BlockDefinitionBuilder, History};
use slot_ir_eval::{Digest, Proof, Slot, SlotIr, SlotRefusal, StepHash, Table, Transcript};

fn w(value: u64) -> Fp2 {
    Fp2::from_u64(value)
}

struct Hash;

impl StepHash for Hash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        if bytes[32..].starts_with(b"squeeze") {
            let counter = u64::from_le_bytes(bytes[39..47].try_into().unwrap());
            let mut digest = [0; 32];
            digest[..8].copy_from_slice(&(counter + 5).to_le_bytes());
            digest
        } else {
            *blake3::keyed_hash(&key.unwrap(), bytes).as_bytes()
        }
    }
}

#[derive(Default)]
struct Builder {
    next: Cell<usize>,
}

impl BlockDefinitionBuilder for Builder {
    fn define(&self, slot: usize, history: &History, draws: &[Fp2]) -> Result<DefinitionData, u32> {
        assert_eq!(slot, self.next.get());
        assert_eq!(history.draws.len(), slot);
        assert_eq!((history.beta, history.gamma, history.alpha), (w(1), w(2), w(3)));
        for (i, previous) in history.draws.iter().enumerate() {
            assert_eq!(previous, &[w(5 + 3 * i as u64)]);
        }
        assert_eq!(draws, [w(5 + 3 * slot as u64)]);
        self.next.set(slot + 1);
        let commitment = match slot {
            21 => Commitment::Input,
            22 => Commitment::Output,
            _ => Commitment::A,
        };
        Ok(DefinitionData {
            core: Slot {
                ordinal: slot as u64,
                main_rounds: 0,
                extension_rounds: 1,
                degree: 1,
                tables: vec![Table::Private],
                hosted: vec![],
                ir: SlotIr { nodes: vec![], terms: vec![] },
            },
            private_tables: vec![PrivateTable {
                commitment,
                slices: vec![(0, w(1))],
                log_size: 0,
                point: vec![],
                mask_row: 2,
                extension_round: 0,
            }],
            kind: Kind::Private,
        })
    }
}

fn fixture() -> (Transcript, Schedule, Vec<Entry>, Vec<Proof>, History) {
    (
        Transcript { state: [9; 32], counter: 0, key: Some([3; 32]) },
        Schedule {
            shape: vec![SlotShape { main: 0, extension: 1, degree: 1 }; 23],
            log_columns: 14,
            endpoint_log: 12,
        },
        (0..23).map(|slot| Entry { slot, draw_count: 1, expected_terms: 1 }).collect(),
        (0..23).map(|slot| Proof {
            scalar: w(7),
            rounds: vec![vec![w(3), w(4)]],
            terminals: vec![w(101 + slot)],
        }).collect(),
        History { beta: w(1), gamma: w(2), alpha: w(3), draws: vec![] },
    )
}

#[test]
fn all_23_slots_extend_history_and_emit_input_then_output() {
    let (mut tr, schedule, entries, proofs, mut history) = fixture();
    let builder = Builder::default();
    let routes = Routes { input: true, output: true };
    let mut acc = Accumulator::default();
    let Ok(completed) = run(&mut tr, &Hash, &builder, &schedule, &entries, routes, &proofs, &mut acc, &mut history) else {
        panic!("ordered slots refused");
    };
    assert_eq!(completed.len(), 23);
    assert_eq!(history.draws.len(), 23);
    assert_eq!(acc.challenges.len(), 23);
    assert_eq!(acc.scalars.len(), 23);
    assert_eq!(acc.claims.a.len(), 21);
    assert!(acc.claims.input.is_empty() && acc.claims.output.is_empty());
    let census: Vec<_> = completed.iter().flat_map(|slot| slot.records.iter()).collect();
    let [(Lane::Input, first), (Lane::Output, second)] = census.as_slice() else {
        panic!("one input record followed by one output record required");
    };
    assert_eq!(first.value, w(122));
    assert_eq!(second.value, w(123));
    assert_eq!(builder.next.get(), 23);
}

#[test]
fn first_refusal_stops_the_builder_and_does_not_extend_history() {
    let (mut tr, schedule, entries, mut proofs, mut history) = fixture();
    let builder = Builder::default();
    let routes = Routes { input: true, output: true };
    let mut acc = Accumulator::default();
    proofs[4].scalar = w(8);
    proofs[5].scalar = w(12);
    let Err(refusal) = run(&mut tr, &Hash, &builder, &schedule, &entries, routes, &proofs, &mut acc, &mut history) else {
        panic!("malformed sumcheck accepted");
    };
    assert_eq!(refusal.slot, 4);
    assert!(matches!(refusal.reason, RoutedRefusal::Step(StepRefusal::Verification(SlotRefusal::Sumcheck(_)))));
    assert_eq!(builder.next.get(), 5);
    assert_eq!(history.draws.len(), 4);
    assert_eq!(acc.challenges.len(), 4);
    assert_eq!(acc.scalars.len(), 4);
}
