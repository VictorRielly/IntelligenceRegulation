//! Original canonical-word check followed by the v2 salt-first leaf call.
use crate::{Digest, StepHash};
use crate::field::P;
use crate::frontier_read::{self as read, Refusal};

pub fn canonical_words(mut wire: &[u8], rows: usize) -> Result<&[u8], Refusal> {
    let mut i = 0;
    while i < rows {
        let (value, rest) = match read::word(wire) {
            Ok(pair) => pair,
            Err(_) => return Err(Refusal::WireTruncated),
        };
        if value >= P {
            return Err(Refusal::Noncanonical);
        }
        wire = rest;
        i += 1;
    }
    Ok(wire)
}

pub fn salt_input(salt: Digest, words: &[u8]) -> Vec<u8> {
    let mut input = Vec::new();
    input.extend_from_slice(&salt);
    input.extend_from_slice(words);
    input
}

pub fn leaf<H: StepHash>(hash: &H, leaf_key: Option<Digest>, rows: usize,
    payload: &[u8]) -> Result<Digest, Refusal>
{
    let after_words = canonical_words(payload, rows)?;
    let (salt, ending) = read::digest(after_words)?;
    if !ending.is_empty() {
        return Err(Refusal::PayloadExtent);
    }
    let word_bytes = rows * 8;
    let input = salt_input(salt, &payload[..word_bytes]);
    Ok(hash.digest(leaf_key, &input))
}
