use crate::field::Fp2;
use crate::weight_fold::{fold_weight_rows, FoldError};

fn fold_wide_rows(
    matrix: &[i8],
    coefficients: &[u64],
    draws: &[Fp2],
) -> Result<Vec<Fp2>, FoldError> {
    match draws.get(7..19) {
        Some(point) => fold_weight_rows(matrix, 4_096, 4_096, coefficients, point),
        None => Err(FoldError::Shape),
    }
}

pub fn slot5_table(
    matrix: &[i8],
    coefficients: &[u64],
    draws: &[Fp2],
) -> Result<Vec<Fp2>, FoldError> {
    fold_wide_rows(matrix, coefficients, draws)
}

pub fn slot7_table(
    matrix: &[i8],
    coefficients: &[u64],
    draws: &[Fp2],
) -> Result<Vec<Fp2>, FoldError> {
    fold_weight_rows(matrix, 1_024, 4_096, coefficients, draws)
}

pub fn slot10_table(
    matrix: &[i8],
    coefficients: &[u64],
    draws: &[Fp2],
) -> Result<Vec<Fp2>, FoldError> {
    fold_wide_rows(matrix, coefficients, draws)
}
