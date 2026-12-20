use slot_ir_eval::accumulator::{Accumulator, Commitment, Kind, PrivateTable, Schedule, SlotShape};
use slot_ir_eval::field::Fp2;
use slot_ir_eval::routed_step::{step, Lane, RoutedRefusal, Routes};
use slot_ir_eval::slot_step::{DefinitionBuilder, DefinitionData, Entry};
use slot_ir_eval::{Digest, Proof, Slot, SlotIr, StepHash, Table, Transcript};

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

struct Builder {
    commitment: Commitment,
    slices: Vec<(usize, Fp2)>,
}

impl DefinitionBuilder for Builder {
    fn define(&self, slot: usize, draws: &[Fp2]) -> Result<DefinitionData, u32> {
        assert!(draws.is_empty());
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
                commitment: self.commitment,
                slices: self.slices.clone(),
                log_size: 0,
                point: vec![],
                mask_row: 2,
                extension_round: 0,
            }],
            kind: Kind::Private,
        })
    }
}

fn fixture() -> (Transcript, Schedule, Entry, Proof, Accumulator) {
    let shape = SlotShape { main: 0, extension: 1, degree: 1 };
    (
        Transcript { state: [9; 32], counter: 0, key: Some([3; 32]) },
        Schedule { shape: vec![shape; 23], log_columns: 14, endpoint_log: 12 },
        Entry { slot: 21, draw_count: 0, expected_terms: 1 },
        Proof { scalar: w(7), rounds: vec![vec![w(3), w(4)]], terminals: vec![w(9)] },
        Accumulator {
            challenges: vec![Fp2::ONE; 21],
            scalars: vec![Fp2::ONE; 21],
            ..Accumulator::default()
        },
    )
}

#[test]
fn selected_input_records_once_and_skips_ordinary_claim() {
    let (mut tr, schedule, entry, proof, mut acc) = fixture();
    let routes = Routes { input: true, output: true };
    let builder = Builder { commitment: Commitment::Input, slices: vec![(0, w(1))] };
    let Ok((accepted, records)) = step(&mut tr, &Hash, &builder, &schedule, &entry, routes, &proof, &mut acc) else {
        panic!("routed slot refused");
    };
    let [(Lane::Input, record)] = records.as_slice() else { panic!("one input record required") };
    assert_eq!(record.offset, 0);
    assert_eq!(record.log_size, 0);
    assert_eq!(record.coefficient, Fp2::ONE.sub(accepted.verified.challenges[0]));
    assert_eq!(record.mask, accepted.verified.challenges[0]);
    assert_eq!(record.value, w(9));
    assert!(record.point.is_empty());
    assert!(acc.claims.input.is_empty());
    assert_eq!(acc.challenges.len(), 22);
    assert_eq!(acc.functionals.len(), 1);
}

#[test]
fn nonselected_slot_uses_the_ordinary_claim_path() {
    let (mut tr, schedule, mut entry, proof, mut acc) = fixture();
    entry.slot = 20;
    acc.challenges.truncate(20);
    acc.scalars.truncate(20);
    let routes = Routes { input: true, output: true };
    let builder = Builder { commitment: Commitment::A, slices: vec![(0, w(1))] };
    let Ok((_, records)) = step(&mut tr, &Hash, &builder, &schedule, &entry, routes, &proof, &mut acc) else {
        panic!("ordinary slot refused");
    };
    assert!(records.is_empty());
    assert_eq!(acc.claims.a.len(), 1);
    assert_eq!(acc.claims.a[0].parts.len(), 3);
    assert_eq!(acc.challenges.len(), 21);
}

#[test]
fn wrong_lane_stops_before_schedule_and_record_shape_stops_after_verification() {
    let (mut tr, schedule, mut entry, proof, mut acc) = fixture();
    let routes = Routes { input: true, output: true };
    let other_lane = Builder { commitment: Commitment::Output, slices: vec![(0, w(1))] };
    entry.expected_terms = 0;
    assert!(matches!(
        step(&mut tr, &Hash, &other_lane, &schedule, &entry, routes, &proof, &mut acc),
        Err(RoutedRefusal::TerminalLayout)
    ));
    assert_eq!(tr.counter, 0);
    assert_eq!(acc.challenges.len(), 21);

    let extra_slice = Builder { commitment: Commitment::Input, slices: vec![(0, w(1)), (1, w(1))] };
    entry.expected_terms = 1;
    assert!(matches!(
        step(&mut tr, &Hash, &extra_slice, &schedule, &entry, routes, &proof, &mut acc),
        Err(RoutedRefusal::TerminalRecord)
    ));
    assert_eq!(tr.counter, 2);
    assert_eq!(acc.challenges.len(), 21);
    assert!(acc.claims.input.is_empty());
}
