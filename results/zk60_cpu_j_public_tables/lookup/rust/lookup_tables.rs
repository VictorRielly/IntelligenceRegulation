use crate::field::{Fp, Fp2};
use crate::host_tables::TableError;

// Width, active entries, and the first integer of each range sub-plane.
const RANGES: [(u64, usize, u64); 13] = [
    (3, 8, 0),
    (4, 16, 0),
    (5, 32, 0),
    (6, 64, 0),
    (7, 128, 0),
    (12, 4_096, 0),
    (13, 8_192, 0),
    (15, 16_384, 0),
    (15, 16_384, 16_384),
    (16, 16_384, 0),
    (16, 16_384, 16_384),
    (16, 16_384, 32_768),
    (16, 16_384, 49_152),
];

#[derive(Clone, Copy)]
pub struct LookupInputs<'a> {
    pub exp: &'a [Fp],
    pub activation: &'a [Fp],
    pub groups: usize,
    pub beta: Fp2,
    pub gamma: Fp2,
}

fn compressed(x: u64, tag: u64, y: Fp, group: u64, beta: Fp2, beta2: Fp2, gamma: Fp2) -> Fp2 {
    Fp2::from_u64(x)
        .add(gamma.mul(Fp2::from_u64(tag)))
        .add(beta.mul(Fp2::from_base(y)))
        .add(beta2.mul(Fp2::from_u64(group)))
}

fn gate_bound(entries: usize, table: usize) -> usize {
    match table {
        16 => 256,
        17 => entries,
        _ => RANGES[table - 18].1,
    }
}

fn value_tuple(input: LookupInputs<'_>, entries: usize, table: usize, index: usize) -> (u64, u64, Fp, u64) {
    match table {
        0 => ((index % 256) as u64, 133, Fp::ZERO, 0),
        1 => {
            let i = index % 256;
            (i as u64, 129, input.exp[i], 0)
        }
        2 => {
            if index < entries {
                ((index % 4_096) as u64, 134, input.activation[index], (index / 4_096) as u64)
            } else {
                (2_048, 134, Fp::ZERO, 0)
            }
        }
        _ => {
            let (width, support, base) = RANGES[table - 3];
            (base + (index % support) as u64, 200 + width, Fp::ZERO, 0)
        }
    }
}

fn lookup_entry(input: LookupInputs<'_>, entries: usize, table: usize, index: usize, beta2: Fp2) -> Fp2 {
    if table >= 16 {
        let bound = gate_bound(entries, table);
        return if index < bound { Fp2::ONE } else { Fp2::ZERO };
    }
    let (x, tag, y, group) = value_tuple(input, entries, table, index);
    compressed(x, tag, y, group, input.beta, beta2, input.gamma)
}

pub fn lookup_table(input: LookupInputs<'_>, table: usize) -> Result<Vec<Fp2>, TableError> {
    if table >= 25 {
        return Err(TableError::Index);
    }
    if input.groups == 0 || input.groups > 4 || input.exp.len() != 256 {
        return Err(TableError::Shape);
    }
    let entries = input.groups * 4_096;
    if input.activation.len() != entries {
        return Err(TableError::Shape);
    }
    let mut group = 0;
    let mut valid = true;
    while group < input.groups && valid {
        valid = input.activation[group * 4_096 + 2_048].0 == 0;
        group += 1;
    }
    if !valid {
        return Err(TableError::ActivationZero);
    }

    let beta2 = input.beta.mul(input.beta);
    let mut output = Vec::with_capacity(16_384);
    let mut index = 0;
    while index < 16_384 {
        output.push(lookup_entry(input, entries, table, index, beta2));
        index += 1;
    }
    Ok(output)
}
