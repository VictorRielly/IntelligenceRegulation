use crate::field::{Fp, Fp2};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HostTable {
    SupportD,
    SupportL,
    SupportF,
    CausalMask,
    Gamma,
    Group,
    QueryCosine,
    QuerySine,
    KeyCosine,
    KeySine,
    Ones,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TableError {
    Shape,
    Index,
    ActivationZero,
}

fn host_len(table: HostTable) -> usize {
    match table {
        HostTable::SupportD | HostTable::CausalMask | HostTable::Gamma
        | HostTable::QueryCosine | HostTable::QuerySine => 524_288,
        HostTable::KeyCosine | HostTable::KeySine => 131_072,
        HostTable::SupportF | HostTable::Group => 2_097_152,
        HostTable::SupportL | HostTable::Ones => 16_384,
    }
}

fn host_input_len(table: HostTable) -> usize {
    match table {
        HostTable::Gamma => 3_072,
        HostTable::Group => 9_216,
        HostTable::QueryCosine | HostTable::QuerySine | HostTable::KeyCosine | HostTable::KeySine => 8_192,
        _ => 0,
    }
}

fn indicator(live: bool) -> Fp {
    if live { Fp::ONE } else { Fp::ZERO }
}

fn padded_value(values: &[Fp], column: usize, width: usize) -> Fp {
    if column < width { values[column] } else { Fp::ZERO }
}

fn rotary_value(values: &[Fp], index: usize, token_stride: usize, sine: bool) -> Fp {
    let dimension = index % 128;
    let value = values[(index / token_stride) * 64 + dimension % 64];
    if sine && dimension < 64 { Fp::ZERO.sub(value) } else { value }
}

fn host_entry(table: HostTable, values: &[Fp], index: usize) -> Fp2 {
    let value = match table {
        HostTable::SupportD => indicator(index % 4_096 < 3_072),
        HostTable::SupportL => indicator(index / 128 < 9),
        HostTable::SupportF => indicator(index % 16_384 < 9_216),
        HostTable::CausalMask => indicator(index % 128 <= (index / 128) % 128),
        HostTable::Gamma => padded_value(values, index % 4_096, 3_072),
        HostTable::Group => padded_value(values, index % 16_384, 9_216),
        HostTable::QueryCosine => rotary_value(values, index, 4_096, false),
        HostTable::QuerySine => rotary_value(values, index, 4_096, true),
        HostTable::KeyCosine => rotary_value(values, index, 1_024, false),
        HostTable::KeySine => rotary_value(values, index, 1_024, true),
        HostTable::Ones => Fp::ONE,
    };
    Fp2::from_base(value)
}

pub fn host_table(table: HostTable, values: &[Fp]) -> Result<Vec<Fp2>, TableError> {
    if values.len() < host_input_len(table) {
        return Err(TableError::Shape);
    }
    let len = host_len(table);
    let mut output = Vec::with_capacity(len);
    let mut index = 0;
    while index < len {
        output.push(host_entry(table, values, index));
        index += 1;
    }
    Ok(output)
}
