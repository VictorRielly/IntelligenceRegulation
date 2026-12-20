use crate::field::{Fp, Fp2};

const MAX_MULTIPLIER: u64 = 16_384;
// i128::MAX divided by the largest absolute product of a weight and a field word.
const MAX_DEFERRED_ROWS: u128 = 72_057_594_037_927_936;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FoldError {
    Shape,
    Coefficient,
    Weight,
    Accumulator,
}

fn eq_weights_msb(point: &[Fp2]) -> Vec<Fp2> {
    let mut table = Vec::new();
    table.push(Fp2::ONE);
    let mut left = point.len();
    while left != 0 {
        left -= 1;
        let r = point[left];
        let complement = Fp2::ONE.sub(r);
        let mut low = Vec::with_capacity(2 * table.len());
        let mut high = Vec::with_capacity(table.len());
        let mut index = 0;
        while index < table.len() {
            let value = table[index];
            low.push(value.mul(complement));
            high.push(value.mul(r));
            index += 1;
        }
        low.extend_from_slice(&high);
        table = low;
    }
    table
}

fn reduce_signed(total: i128) -> Fp {
    if total == 0 {
        return Fp::ZERO;
    }
    if total < 0 {
        let magnitude = (-(total + 1)) as u128 + 1;
        Fp::ZERO.sub(Fp::from_u128(magnitude))
    } else {
        Fp::from_u128(total as u128)
    }
}

fn fold_column(matrix: &[i8], cols: usize, weights: &[Fp2], column: usize) -> Fp2 {
    let mut first = 0i128;
    let mut second = 0i128;
    let mut row = 0;
    while row < weights.len() {
        let value = matrix[row * cols + column] as i128;
        let weight = weights[row];
        first += (weight.c0.0 as i128) * value;
        second += (weight.c1.0 as i128) * value;
        row += 1;
    }
    Fp2::new(reduce_signed(first), reduce_signed(second))
}

pub fn fold_weight_rows(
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
        || rows != 1usize << point.len()
        || !cols.is_power_of_two()
        || matrix_len != matrix.len()
        || coefficients.len() != rows
    {
        return Err(FoldError::Shape);
    }
    if rows as u128 > MAX_DEFERRED_ROWS {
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
    let mut weights = Vec::with_capacity(rows);
    let mut row = 0;
    while row < rows {
        let coefficient = coefficients[row];
        weights.push(table[row].mul_base(Fp::new(coefficient)));
        row += 1;
    }
    let mut result = Vec::with_capacity(cols);
    let mut column = 0;
    while column < cols {
        result.push(fold_column(matrix, cols, &weights, column));
        column += 1;
    }
    Ok(result)
}

pub fn slot6_table(matrix: &[i8], coefficients: &[u64], draws: &[Fp2]) -> Result<Vec<Fp2>, FoldError> {
    fold_weight_rows(matrix, 1_024, 4_096, coefficients, draws)
}
