//! Compact-column expansion using sorted selections and plain map-history tables.
use crate::{Digest, StepHash};
use crate::frontier_read::{self as read, Refusal};
use crate::frontier_position_read;
use crate::frontier_positions;
use crate::frontier_initial;
use crate::frontier_tables::{self as tables, Node, Record};

pub fn missing_nodes<'a>(level: usize, missing: &[usize], mut nodes: Vec<Node>,
    mut wire: &'a [u8]) -> Result<(Vec<Node>, &'a [u8]), Refusal>
{
    let mut j = 0;
    while j < missing.len() {
        let position = missing[j];
        let (digest, rest) = read::digest(wire)?;
        tables::node_put(&mut nodes, level, position, digest);
        wire = rest;
        j += 1;
    }
    Ok((nodes, wire))
}

pub fn parent_nodes<H: StepHash>(hash: &H, node_key: Option<Digest>, level: usize,
    parents: &[usize], mut nodes: Vec<Node>) -> Result<Vec<Node>, Refusal>
{
    let mut j = 0;
    while j < parents.len() {
        let position = parents[j];
        let left = match tables::node_get(&nodes, level, 2 * position) {
            Some(value) => value,
            None => return Err(Refusal::MissingNode),
        };
        let right = match tables::node_get(&nodes, level, 2 * position + 1) {
            Some(value) => value,
            None => return Err(Refusal::MissingNode),
        };
        let digest = crate::mask_path::hash_parent(hash, node_key, left, right);
        tables::node_put(&mut nodes, level + 1, position, digest);
        j += 1;
    }
    Ok(nodes)
}

pub fn parent_level<'a, H: StepHash>(hash: &H, node_key: Option<Digest>, level: usize,
    selected: &[usize], nodes: Vec<Node>, wire: &'a [u8])
    -> Result<(Vec<usize>, Vec<Node>, &'a [u8]), Refusal>
{
    let missing = frontier_positions::missing_siblings(selected);
    let (full, rest) = missing_nodes(level, &missing, nodes, wire)?;
    let parents = frontier_positions::parents(selected);
    let next = parent_nodes(hash, node_key, level, &parents, full)?;
    Ok((parents, next, rest))
}

pub fn restore_path(depth: usize, position: usize, nodes: &[Node], mut out: Vec<u8>)
    -> Result<Vec<u8>, Refusal>
{
    let mut ancestor = position;
    let mut level = 0;
    while level < depth {
        let sibling = ancestor ^ 1;
        let digest = match tables::node_get(nodes, level, sibling) {
            Some(value) => value,
            None => return Err(Refusal::MissingNode),
        };
        out.extend_from_slice(&digest);
        ancestor /= 2;
        level += 1;
    }
    Ok(out)
}

pub fn restore(depth: usize, positions: &[usize], records: &[Record], nodes: &[Node])
    -> Result<Vec<u8>, Refusal>
{
    let mut out = Vec::new();
    let mut j = 0;
    while j < positions.len() {
        let position = positions[j];
        let payload = match tables::record_get(records, position) {
            Some(value) => value,
            None => return Err(Refusal::MissingColumn),
        };
        out.extend_from_slice(&(position as u64).to_le_bytes());
        out.extend_from_slice(payload);
        out = restore_path(depth, position, nodes, out)?;
        j += 1;
    }
    Ok(out)
}

pub fn levels<'a, H: StepHash>(hash: &H, node_key: Option<Digest>, depth: usize,
    mut selected: Vec<usize>, mut nodes: Vec<Node>, mut ending: &'a [u8])
    -> Result<(Vec<Node>, &'a [u8]), Refusal>
{
    let mut level = 0;
    while level < depth {
        let (parents, next, rest) = parent_level(hash, node_key, level, &selected, nodes, ending)?;
        selected = parents;
        nodes = next;
        ending = rest;
        level += 1;
    }
    Ok((nodes, ending))
}

pub fn expand<H: StepHash>(hash: &H, leaf_key: Option<Digest>, node_key: Option<Digest>,
    count: usize, rows: usize, depth: usize, root: Digest, wire: &[u8])
    -> Result<Vec<u8>, Refusal>
{
    let (payload_len, _) = read::geometry(count, rows, depth)?;
    let (positions, rest) = frontier_position_read::positions(wire, count, depth)?;
    let selected = frontier_positions::sorted_unique(&positions);
    let (records, nodes, rest) =
        frontier_initial::initial(hash, leaf_key, rows, payload_len, &selected, rest)?;
    let (nodes, ending) = levels(hash, node_key, depth, selected, nodes, rest)?;
    let actual = match tables::node_get(&nodes, depth, 0) {
        Some(value) => value,
        None => return Err(Refusal::MissingNode),
    };
    if !ending.is_empty() || actual != root {
        return Err(Refusal::RootOrExtent);
    }
    restore(depth, &positions, &records, &nodes)
}
