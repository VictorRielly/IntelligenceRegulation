//! Serial first-opening decoder with the original shared, ordered positions.
use crate::{Digest, StepHash};
use crate::frontier_read::{self as bytes, Refusal};
use crate::{frontier_expand, frontier_positions};
use crate::tower_read::{self as read, Columns, Column, Fold, Reader, IndexReader, ColumnReader};

pub struct Geometry { pub a: Columns, pub h: Columns, pub rounds: usize }
pub struct OldColumn { pub position: usize, pub a: Column, pub h: Column }
pub struct First { pub w2_root: Digest, pub fold: Fold, pub columns: Vec<OldColumn> }

pub fn extent(shape: Columns, positions: &[usize]) -> Result<usize, Refusal> {
    let (payload, _) = bytes::geometry(shape.count, shape.rows, shape.depth)?;
    if positions.len() != shape.count { return Err(Refusal::Position); }
    let domain = 1usize << shape.depth;
    let mut i = 0;
    while i < positions.len() {
        if positions[i] >= domain { return Err(Refusal::Position); }
        i += 1;
    }
    let mut selected = frontier_positions::sorted_unique(positions);
    let mut size = selected.len() * payload;
    let mut level = 0;
    while level < shape.depth {
        let missing = frontier_positions::missing_siblings(&selected);
        size += 32 * missing.len();
        selected = frontier_positions::parents(&selected);
        level += 1;
    }
    Ok(size)
}

pub fn record(wire: &[u8], shape: Columns, expected: usize) -> Result<(Column, &[u8]), Refusal> {
    let (position, rest) = IndexReader { depth:shape.depth }.read(wire)?;
    if position != expected { return Err(Refusal::Position); }
    ColumnReader { shape }.read(rest)
}

pub fn paired<'a,'h>(a_shape: Columns, h_shape: Columns, positions: &[usize],
    mut a: &'a [u8], mut h: &'h [u8]) -> Result<(Vec<OldColumn>, &'a [u8], &'h [u8]), Refusal>
{
    let mut columns = Vec::new();
    let mut i = 0;
    while i < positions.len() {
        let position = positions[i];
        let (a_column, a_rest) = record(a, a_shape, position)?;
        let (h_column, h_rest) = record(h, h_shape, position)?;
        columns.push(OldColumn { position, a:a_column, h:h_column });
        a = a_rest; h = h_rest;
        i += 1;
    }
    Ok((columns, a, h))
}

pub fn decode<H: StepHash>(hash: &H, g: &Geometry,
    a_leaf: Option<Digest>, a_node: Option<Digest>, h_leaf: Option<Digest>, h_node: Option<Digest>,
    a_root: Digest, h_root: Digest, wire: &[u8]) -> Result<First, Refusal>
{
    if g.a.count != g.h.count { return Err(Refusal::Geometry); }
    let rest = read::magic(wire, *b"HLB6BF01")?;
    let (w2_root, rest) = bytes::digest(rest)?;
    let (fold, rest) = read::fold(rest, g.rounds)?;
    let (header, rest) = bytes::take(rest, g.a.count * 8)?;
    let (positions, left) = read::many(&IndexReader { depth:g.a.depth }, header, g.a.count)?;
    if !left.is_empty() { return Err(Refusal::PayloadExtent); }
    let a_length = extent(g.a, &positions)?;
    let (a_payload, rest) = bytes::take(rest, a_length)?;
    let h_length = extent(g.h, &positions)?;
    let (h_payload, rest) = bytes::take(rest, h_length)?;
    if !rest.is_empty() { return Err(Refusal::PayloadExtent); }
    let mut a_wire = header.to_vec(); a_wire.extend_from_slice(a_payload);
    let mut h_wire = header.to_vec(); h_wire.extend_from_slice(h_payload);
    let a_plain = frontier_expand::expand(hash, a_leaf, a_node, g.a.count, g.a.rows, g.a.depth, a_root, &a_wire)?;
    let h_plain = frontier_expand::expand(hash, h_leaf, h_node, g.h.count, g.h.rows, g.h.depth, h_root, &h_wire)?;
    let (columns, a_rest, h_rest) = paired(g.a, g.h, &positions, &a_plain, &h_plain)?;
    if !a_rest.is_empty() || !h_rest.is_empty() { return Err(Refusal::PayloadExtent); }
    Ok(First { w2_root, fold, columns })
}
