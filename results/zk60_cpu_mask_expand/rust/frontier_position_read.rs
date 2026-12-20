use crate::frontier_read::{self as read, Refusal};

/// Called after the original geometry check has established depth <= 30.
pub fn position(wire: &[u8], depth: usize) -> Result<(usize, &[u8]), Refusal> {
    let (value, rest) = read::word(wire)?;
    let domain = 1_u64 << depth;
    if value >= domain {
        return Err(Refusal::Position);
    }
    Ok((value as usize, rest))
}

pub fn positions(mut wire: &[u8], count: usize, depth: usize)
    -> Result<(Vec<usize>, &[u8]), Refusal>
{
    let mut out = Vec::new();
    let mut i = 0;
    while i < count {
        let (value, rest) = position(wire, depth)?;
        out.push(value);
        wire = rest;
        i += 1;
    }
    Ok((out, wire))
}
