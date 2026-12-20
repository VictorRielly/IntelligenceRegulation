//! The original main-opening envelope and ordered later-rung suffix.
use crate::{Digest, StepHash};
use crate::frontier_read::{self as bytes, Refusal};
use crate::tower_read::{self as read, Columns, Later, Base};
use crate::tower_first::{self as first, First};

pub struct LaterGeometry {
    pub w2: Columns, pub w3: Columns, pub w4: Columns,
    pub rounds2: usize, pub rounds3: usize, pub message_words: usize, pub pad_words: usize,
}
pub struct Tail { pub second: Later, pub third: Later, pub base: Base }

pub fn tail<'a>(g: &LaterGeometry, wire: &'a [u8]) -> Result<(Tail, &'a [u8]), Refusal> {
    let (second, rest) = read::later(wire, g.w2, g.rounds2)?;
    let (third, rest) = read::later(rest, g.w3, g.rounds3)?;
    let (base, rest) = read::base(rest, g.w4, g.message_words, g.pad_words)?;
    Ok((Tail { second, third, base }, rest))
}

pub fn decode<H: StepHash>(hash: &H, first_geometry: &first::Geometry, later_geometry: &LaterGeometry,
    a_leaf: Option<Digest>, a_node: Option<Digest>, h_leaf: Option<Digest>, h_node: Option<Digest>,
    a_root: Digest, h_root: Digest, wire: &[u8]) -> Result<(First,Tail), Refusal>
{
    let rest = read::magic(wire, *b"HLB6BT01")?;
    let (length, rest) = read::u32_length(rest)?;
    let (first_bytes, rest) = bytes::take(rest,length)?;
    let first = first::decode(hash, first_geometry, a_leaf, a_node, h_leaf, h_node, a_root, h_root, first_bytes)?;
    let (tail, rest) = tail(later_geometry,rest)?;
    if !rest.is_empty() { return Err(Refusal::PayloadExtent); }
    Ok((first,tail))
}
