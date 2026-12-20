use crate::batch_claims::WeightedClaimTerm;
use crate::field::{Fp, Fp2, P};
use crate::merged_terms::{add_identical_terms, Refusal};

fn real(value: u64) -> Fp2 {
    Fp2::new(Fp(value), Fp(0))
}

fn term(row: usize, column: usize, len: usize, coefficient: u64, point: Option<u64>) -> WeightedClaimTerm {
    WeightedClaimTerm { row, column, len, coefficient: real(coefficient), point: point.map(|x| vec![real(x)]) }
}

#[test]
fn identical_keys_merge_after_row_scaling_and_distinct_keys_keep_their_range() {
    let terms = [
        term(0, 0, 2, 3, Some(2)),
        term(1, 0, 2, 5, Some(2)),
        term(0, 0, 2, 1, Some(0)),
        term(1, 1, 2, 4, None),
    ];
    let mut weights = [real(1), real(2), real(3), real(4)];
    add_identical_terms(&mut weights, &terms, &[real(2)], real(1)).expect("well-formed terms");
    assert_eq!(weights, [real(P - 7), real(24), real(11), real(4)]);
}

#[test]
fn malformed_later_term_refuses_before_updating_the_output() {
    let terms = [term(0, 0, 2, 3, Some(2)), term(1, 4, 1, 5, None)];
    let original = [real(1), real(2), real(3), real(4)];
    let mut weights = original;
    assert!(matches!(
        add_identical_terms(&mut weights, &terms, &[real(2)], real(1)),
        Err(Refusal::Geometry)
    ));
    assert_eq!(weights, original);
}
