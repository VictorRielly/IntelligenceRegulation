//! Compact-column geometry and byte reads, in the original refusal order.
use crate::Digest;

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Refusal {
    Geometry,
    ColumnTooLarge,
    OpeningTooLarge,
    Truncated,
    WireTruncated,
    Noncanonical,
    PayloadExtent,
    Position,
    MissingNode,
    MissingColumn,
    RootOrExtent,
}

/// Payload and complete restored extent on the installed 64-bit target.
pub fn geometry(count: usize, rows: usize, depth: usize) -> Result<(usize, usize), Refusal> {
    if count == 0 || rows == 0 || depth > 30 {
        return Err(Refusal::Geometry);
    }
    let words = match rows.checked_mul(8) {
        Some(n) => n,
        None => return Err(Refusal::ColumnTooLarge),
    };
    let payload = match words.checked_add(32) {
        Some(n) => n,
        None => return Err(Refusal::ColumnTooLarge),
    };
    let overhead = 8 + 32 * depth;
    let record = match payload.checked_add(overhead) {
        Some(n) => n,
        None => return Err(Refusal::OpeningTooLarge),
    };
    let total = match count.checked_mul(record) {
        Some(n) => n,
        None => return Err(Refusal::OpeningTooLarge),
    };
    Ok((payload, total))
}

pub fn take(wire: &[u8], len: usize) -> Result<(&[u8], &[u8]), Refusal> {
    if len > wire.len() {
        return Err(Refusal::Truncated);
    }
    Ok(wire.split_at(len))
}

pub fn digest(wire: &[u8]) -> Result<(Digest, &[u8]), Refusal> {
    let (head, rest) = take(wire, 32)?;
    let value = match head.try_into() {
        Ok(value) => value,
        Err(_) => return Err(Refusal::Truncated),
    };
    Ok((value, rest))
}

pub fn word(wire: &[u8]) -> Result<(u64, &[u8]), Refusal> {
    let (head, rest) = take(wire, 8)?;
    let bytes = match head.try_into() {
        Ok(value) => value,
        Err(_) => return Err(Refusal::Truncated),
    };
    Ok((u64::from_le_bytes(bytes), rest))
}
