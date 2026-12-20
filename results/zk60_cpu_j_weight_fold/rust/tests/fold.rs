use slot_weight_fold::field::{Fp, Fp2};
use slot_weight_fold::weight_fold::{fold_weight_rows, slot6_table, FoldError};

fn expected(matrix: &[i8], rows: usize, cols: usize, multipliers: &[u64], point: &[Fp2]) -> Vec<Fp2> {
    let weights: Vec<_> = (0..rows)
        .map(|row| {
            let eq = point.iter().enumerate().fold(Fp2::ONE, |acc, (index, &draw)| {
                let bit = (row >> (point.len() - 1 - index)) & 1;
                acc.mul(if bit == 1 { draw } else { Fp2::ONE.sub(draw) })
            });
            eq.mul_base(Fp::new(multipliers[row]))
        })
        .collect();
    (0..cols)
        .map(|column| {
            (0..rows).fold(Fp2::ZERO, |acc, row| {
                acc.add(weights[row].mul_base(Fp::from_i64(matrix[row * cols + column] as i64)))
            })
        })
        .collect()
}

#[test]
fn signed_fold_matches_field_reference() {
    let matrix = [-4, 127, 3, -127, -1, -1, 0, 0, 8, 0, -11, 7, 0, -1, 2, 0];
    let multipliers = [1, 1 << 14, 0, 3];
    let draws = [Fp2::new(Fp(3), Fp(2)), Fp2::new(Fp(5), Fp(11))];
    assert_eq!(
        fold_weight_rows(&matrix, 4, 4, &multipliers, &draws).unwrap(),
        expected(&matrix, 4, 4, &multipliers, &draws),
    );
}

#[test]
fn slot6_matches_field_reference_at_installed_geometry() {
    let (rows, cols) = (1024, 4096);
    let mut matrix = vec![0; rows * cols];
    for row in 0..rows {
        let column = (17 * row + 5) % cols;
        matrix[row * cols + column] = ((row % 255) as i16 - 127) as i8;
    }
    let multipliers: Vec<_> = (0..rows).map(|row| (row % 251) as u64).collect();
    let draws: Vec<_> = (0..10).map(|i| Fp2::new(Fp(3 + i), Fp(13 + i))).collect();
    assert_eq!(
        slot6_table(&matrix, &multipliers, &draws).unwrap(),
        expected(&matrix, rows, cols, &multipliers, &draws),
    );
}

#[test]
fn rejects_invalid_shape_weight_and_multiplier() {
    assert_eq!(fold_weight_rows(&[1], 1, 2, &[1], &[]), Err(FoldError::Shape));
    assert_eq!(fold_weight_rows(&[i8::MIN], 1, 1, &[0], &[]), Err(FoldError::Weight));
    assert_eq!(fold_weight_rows(&[1], 1, 1, &[(1 << 14) + 1], &[]), Err(FoldError::Coefficient));
}
