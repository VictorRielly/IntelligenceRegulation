use slot_weight_fold::field::{Fp, Fp2};
use slot_weight_fold::host_tables::TableError;
use slot_weight_fold::lookup_tables::{lookup_table, LookupInputs};

fn inputs<'a>(exp: &'a [Fp], activation: &'a [Fp]) -> LookupInputs<'a> {
    LookupInputs {
        exp,
        activation,
        groups: 3,
        beta: Fp2::new(Fp(2), Fp(1)),
        gamma: Fp2::from_u64(3),
    }
}

#[test]
fn value_tables_use_their_tags_group_terms_and_padding() {
    let mut exp = vec![Fp::ZERO; 256];
    exp[17] = Fp(13);
    let mut act = vec![Fp::ZERO; 3 * 4_096];
    act[4_096 + 15] = Fp(11);
    let input = inputs(&exp, &act);
    let byte = lookup_table(input, 0).unwrap();
    assert_eq!(byte[273], Fp2::from_u64(17 + 3 * 133));
    let exponential = lookup_table(input, 1).unwrap();
    assert_eq!(
        exponential[273],
        Fp2::from_u64(17 + 3 * 129).add(input.beta.mul(Fp2::from_u64(13))),
    );
    let activation = lookup_table(input, 2).unwrap();
    assert_eq!(
        activation[4_096 + 15],
        Fp2::from_u64(15 + 3 * 134).add(input.beta.mul(Fp2::from_u64(11))).add(input.beta.mul(input.beta)),
    );
    assert_eq!(activation[3 * 4_096], Fp2::from_u64(2_048 + 3 * 134));
}

#[test]
fn range_planes_and_gates_use_the_installed_addresses() {
    let exp = vec![Fp::ZERO; 256];
    let act = vec![Fp::ZERO; 3 * 4_096];
    let input = inputs(&exp, &act);
    let narrow = lookup_table(input, 3).unwrap();
    assert_eq!(narrow[9], Fp2::from_u64(1 + 3 * 203));
    let last = lookup_table(input, 15).unwrap();
    assert_eq!(last[16_383], Fp2::from_u64(65_535 + 3 * 216));
    for (table, bound) in [256, 12_288, 8, 16, 32, 64, 128, 4_096, 8_192].into_iter().enumerate() {
        let gate = lookup_table(input, 16 + table).unwrap();
        assert_eq!(gate[bound - 1], Fp2::ONE);
        assert_eq!(gate[bound], Fp2::ZERO);
    }
}

#[test]
fn rejects_bad_activation_centers_sizes_and_table_indices() {
    let exp = vec![Fp::ZERO; 256];
    let mut act = vec![Fp::ZERO; 3 * 4_096];
    act[4_096 + 2_048] = Fp(7);
    assert_eq!(lookup_table(inputs(&exp, &act), 2), Err(TableError::ActivationZero));
    assert_eq!(lookup_table(inputs(&exp, &act[..4_096]), 2), Err(TableError::Shape));
    assert_eq!(lookup_table(inputs(&exp, &act), 25), Err(TableError::Index));
}
