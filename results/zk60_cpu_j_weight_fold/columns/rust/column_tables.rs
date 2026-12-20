use super::{eq_weights_msb, fold_column, FoldError, MAX_DEFERRED_ROWS, MAX_MULTIPLIER};
use crate::field::{Fp, Fp2};

pub fn fold_weight_columns(
    matrix: &[i8],
    rows: usize,
    cols: usize,
    coefficients: &[u64],
    point: &[Fp2],
) -> Result<Vec<Fp2>, FoldError> {
    let Some(matrix_len) = rows.checked_mul(cols) else {
        return Err(FoldError::Shape);
    };
    if point.len() >= usize::BITS as usize
        || cols != 1usize << point.len()
        || !rows.is_power_of_two()
        || matrix_len != matrix.len()
        || coefficients.len() != cols
    {
        return Err(FoldError::Shape);
    }
    if cols as u128 > MAX_DEFERRED_ROWS {
        return Err(FoldError::Accumulator);
    }
    let mut index = 0;
    let mut weights_valid = true;
    while index < matrix.len() && weights_valid {
        weights_valid = matrix[index] != i8::MIN;
        index += 1;
    }
    if !weights_valid {
        return Err(FoldError::Weight);
    }
    let mut index = 0;
    let mut coefficients_valid = true;
    while index < coefficients.len() && coefficients_valid {
        coefficients_valid = coefficients[index] <= MAX_MULTIPLIER;
        index += 1;
    }
    if !coefficients_valid {
        return Err(FoldError::Coefficient);
    }
    let table = eq_weights_msb(point);
    let mut weights = Vec::with_capacity(cols);
    let mut column = 0;
    while column < cols {
        let coefficient = coefficients[column];
        weights.push(table[column].mul_base(Fp::new(coefficient)));
        column += 1;
    }
    let mut result = Vec::with_capacity(rows);
    let mut row = 0;
    while row < rows {
        let start = row * cols;
        let end = start + cols;
        result.push(fold_column(&matrix[start..end], 1, &weights, 0));
        row += 1;
    }
    Ok(result)
}

fn fold_segment(
    matrix: &[i8],
    rows: usize,
    cols: usize,
    coefficients: &[u64],
    draws: &[Fp2],
    start: usize,
    end: usize,
) -> Result<Vec<Fp2>, FoldError> {
    match draws.get(start..end) {
        Some(point) => fold_weight_columns(matrix, rows, cols, coefficients, point),
        None => Err(FoldError::Shape),
    }
}

pub fn slot11_table(matrix: &[i8], coefficients: &[u64], draws: &[Fp2]) -> Result<Vec<Fp2>, FoldError> {
    fold_segment(matrix, 4_096, 16_384, coefficients, draws, 7, 21)
}

pub fn slot12_table(matrix: &[i8], coefficients: &[u64], draws: &[Fp2]) -> Result<Vec<Fp2>, FoldError> {
    fold_segment(matrix, 4_096, 16_384, coefficients, draws, 0, 14)
}

pub fn slot13_table(matrix: &[i8], coefficients: &[u64], draws: &[Fp2]) -> Result<Vec<Fp2>, FoldError> {
    fold_segment(matrix, 16_384, 4_096, coefficients, draws, 7, 19)
}
