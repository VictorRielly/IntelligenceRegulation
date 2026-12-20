use slot_weight_fold::field::{Fp, Fp2};
use slot_weight_fold::row_tables::{slot10_table, slot5_table, slot7_table};
use slot_weight_fold::weight_fold::FoldError;

#[test]
fn slots_five_and_ten_use_only_draws_seven_through_eighteen() {
    let mut matrix = vec![0; 4_096 * 4_096];
    let mut coefficients = vec![0; 4_096];
    let mut draws = vec![Fp2::ONE; 20];
    draws[7..19].fill(Fp2::ZERO);
    matrix[37] = 2;
    coefficients[0] = 3;
    let mut expected = vec![Fp2::ZERO; 4_096];
    expected[37] = Fp2::new(Fp(6), Fp::ZERO);
    assert_eq!(slot5_table(&matrix, &coefficients, &draws).unwrap(), expected);
    assert_eq!(slot10_table(&matrix, &coefficients, &draws).unwrap(), expected);
}

#[test]
fn slot_seven_uses_its_ten_current_draws() {
    let mut matrix = vec![0; 1_024 * 4_096];
    let mut coefficients = vec![0; 1_024];
    matrix[1_023 * 4_096 + 13] = -2;
    coefficients[1_023] = 3;
    let mut expected = vec![Fp2::ZERO; 4_096];
    expected[13] = Fp2::new(Fp::from_i64(-6), Fp::ZERO);
    assert_eq!(slot7_table(&matrix, &coefficients, &[Fp2::ONE; 10]).unwrap(), expected);
}

#[test]
fn rejects_short_draw_segments() {
    assert_eq!(slot5_table(&[], &[], &[Fp2::ONE; 18]), Err(FoldError::Shape));
    assert_eq!(slot10_table(&[], &[], &[Fp2::ONE; 18]), Err(FoldError::Shape));
    assert_eq!(slot7_table(&[], &[], &[Fp2::ONE; 9]), Err(FoldError::Shape));
}
