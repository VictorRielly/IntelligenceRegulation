use slot_ir_eval::block_definition::draw_buffer;
use slot_ir_eval::field::Fp2;
use slot_ir_eval::table_builder::definition::BuildError;

#[test]
fn keeps_draws_in_their_own_rows() {
    let prior = [vec![Fp2::from_u64(7); 64]];
    let current = [Fp2::from_u64(23), Fp2::from_u64(29)];
    let made = draw_buffer(2, &prior, &current).ok().unwrap();

    assert_eq!(made.len(), 23 * 64);
    assert_eq!(&made[..64], &prior[0]);
    assert_eq!(&made[64..128], &[Fp2::ZERO; 64]);
    assert_eq!(&made[128..130], &current);
    assert!(made[130..].iter().all(|value| *value == Fp2::ZERO));
}

#[test]
fn rejects_out_of_range_slots_and_overlong_rows() {
    let overlong = vec![Fp2::ONE; 65];
    let historical = [overlong.clone()];
    let unexpected_history = [vec![]];

    for result in [
        draw_buffer(23, &[], &[]),
        draw_buffer(0, &unexpected_history, &[]),
        draw_buffer(1, &historical, &[]),
        draw_buffer(22, &[], &overlong),
    ] {
        assert!(matches!(result, Err(BuildError::MalformedTable)));
    }
}

use slot_ir_eval::accumulator::{Kind, SlotShape};
use slot_ir_eval::block_definition::{
    PublicTableProvider, StageDefinition, MALFORMED_TABLE, ZERO_BATCHING_CHALLENGE,
};
use slot_ir_eval::slots_loop::{BlockDefinitionBuilder, History};
use slot_ir_eval::table_builder::definition::Layout;

struct AbsentPublicTables;

impl PublicTableProvider for AbsentPublicTables {
    fn tables(&self, _: usize, _: &History, _: &[Fp2]) -> Vec<Option<Vec<Fp2>>> {
        Vec::new()
    }
}

#[test]
fn reports_distinct_definition_refusals_through_the_trait() {
    let builder = StageDefinition {
        cn_a: 7,
        cn_m: 7,
        rows: Layout { incoming_row: 128, outgoing_row: 128 },
        slots: vec![(SlotShape { main: 0, extension: 0, degree: 0 }, Kind::Private); 23],
        provider: AbsentPublicTables,
    };
    let mut history = History { alpha: Fp2::ONE, beta: Fp2::ONE, gamma: Fp2::ONE, draws: vec![] };
    assert!(matches!(builder.define(0, &history, &[Fp2::ONE; 7]), Err(MALFORMED_TABLE)));

    history.draws = vec![vec![Fp2::ZERO; 7]; 2];
    assert!(matches!(builder.define(2, &history, &[Fp2::ZERO; 15]), Err(ZERO_BATCHING_CHALLENGE)));
}
