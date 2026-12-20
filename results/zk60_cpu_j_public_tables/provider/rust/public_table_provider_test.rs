use slot_ir_eval::block_definition::PublicTableProvider;
use slot_ir_eval::field::{Fp, Fp2};
use slot_ir_eval::public_table_provider::{InstalledPublicTables, WeightTableInputs};
use slot_ir_eval::slots_loop::History;

fn provider<'a>(exp: &'a [Fp], activation: &'a [Fp]) -> InstalledPublicTables<'a> {
    let empty = || WeightTableInputs { matrix: &[], multipliers: &[] };
    InstalledPublicTables {
        q: empty(), k: empty(), v: empty(), output: empty(), gate: empty(), up: empty(), down: empty(),
        gamma_a: &[], gamma_m: &[], cosine: &[], sine: &[], group_ids: &[],
        exp, activation, groups: 1,
    }
}

fn history(beta: u64, gamma: u64) -> History {
    History { beta: Fp2::from_u64(beta), gamma: Fp2::from_u64(gamma), alpha: Fp2::ONE, draws: vec![] }
}

#[test]
fn dispatches_all_47_ordinals_and_keeps_missing_sources_explicit() {
    let p = provider(&[], &[]);
    let h = history(2, 3);
    let counts = [1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 3, 2, 2, 1, 2, 25, 1, 0, 0];
    assert_eq!(counts.iter().sum::<usize>(), 47);
    for (slot, count) in counts.into_iter().enumerate() {
        assert_eq!(p.tables(slot, &h, &[]).len(), count, "slot {slot}");
    }
    let gains = p.tables(14, &h, &[]);
    assert!(gains[0].is_none() && gains[1].is_none());
    assert!(gains[2].is_some());
}

#[test]
fn uses_history_for_lookup_and_preserves_vector_order() {
    let exp = [Fp(5); 256];
    let act = [Fp::ZERO; 4096];
    let tables = provider(&exp, &act).tables(19, &history(2, 3), &[Fp2::from_u64(99)]);
    assert_eq!(tables[0].as_ref().unwrap()[0], Fp2::from_u64(3 * 133));
    assert_eq!(tables[1].as_ref().unwrap()[0], Fp2::from_u64(3 * 129 + 2 * 5));
    assert_eq!(tables[2].as_ref().unwrap()[0], Fp2::from_u64(3 * 134));
    assert_eq!(tables[16].as_ref().unwrap()[256], Fp2::ZERO);
    assert_eq!(tables[17].as_ref().unwrap()[256], Fp2::ONE);
}
