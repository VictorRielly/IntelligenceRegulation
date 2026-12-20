use slot_weight_fold::field::{Fp, Fp2};
use slot_weight_fold::weight_fold::column_tables::{
    fold_weight_columns, slot11_table, slot12_table, slot13_table,
};
use slot_weight_fold::weight_fold::FoldError;

#[test]
fn column_fold_matches_direct_field_arithmetic() {
    let matrix = [-5, 4, 2, -1, 6, 7, 9, -3];
    let coefficients = [7, 11];
    let point = [Fp2::new(Fp(3), Fp(5))];
    let first = Fp2::ONE.sub(point[0]).mul_base(Fp(7));
    let second = point[0].mul_base(Fp(11));
    let expected: Vec<_> = matrix
        .chunks_exact(2)
        .map(|row| {
            first
                .mul_base(Fp::from_i64(i64::from(row[0])))
                .add(second.mul_base(Fp::from_i64(i64::from(row[1]))))
        })
        .collect();
    assert_eq!(fold_weight_columns(&matrix, 4, 2, &coefficients, &point).unwrap(), expected);
}

#[test]
fn gate_and_up_read_their_distinct_draw_windows() {
    let mut matrix = vec![0; 4_096 * 16_384];
    let mut coefficients = vec![0; 16_384];
    let mut gate_draws = vec![Fp2::ONE; 22];
    gate_draws[7..21].fill(Fp2::ZERO);
    let mut up_draws = vec![Fp2::ONE; 15];
    up_draws[..14].fill(Fp2::ZERO);
    matrix[42 * 16_384] = -3;
    coefficients[0] = 7;
    let mut expected = vec![Fp2::ZERO; 4_096];
    expected[42] = Fp2::new(Fp::from_i64(-21), Fp::ZERO);
    assert_eq!(slot11_table(&matrix, &coefficients, &gate_draws).unwrap(), expected);
    assert_eq!(slot12_table(&matrix, &coefficients, &up_draws).unwrap(), expected);
}

#[test]
fn down_uses_the_narrower_width_and_its_own_draw_window() {
    let mut matrix = vec![0; 16_384 * 4_096];
    let mut coefficients = vec![0; 4_096];
    let mut draws = vec![Fp2::ZERO; 20];
    draws[7..19].fill(Fp2::ONE);
    matrix[16_383 * 4_096 + 4_095] = 2;
    coefficients[4_095] = 5;
    let mut expected = vec![Fp2::ZERO; 16_384];
    expected[16_383] = Fp2::new(Fp(10), Fp::ZERO);
    assert_eq!(slot13_table(&matrix, &coefficients, &draws).unwrap(), expected);
}

#[test]
fn rejects_bad_geometry_weight_multiplier_and_draw_window() {
    assert_eq!(fold_weight_columns(&[1], 2, 1, &[0], &[]), Err(FoldError::Shape));
    assert_eq!(fold_weight_columns(&[i8::MIN], 1, 1, &[0], &[]), Err(FoldError::Weight));
    assert_eq!(fold_weight_columns(&[1], 1, 1, &[(1 << 14) + 1], &[]), Err(FoldError::Coefficient));
    assert_eq!(slot11_table(&[], &[], &[Fp2::ONE; 20]), Err(FoldError::Shape));
    assert_eq!(slot12_table(&[], &[], &[Fp2::ONE; 13]), Err(FoldError::Shape));
    assert_eq!(slot13_table(&[], &[], &[Fp2::ONE; 18]), Err(FoldError::Shape));
}
