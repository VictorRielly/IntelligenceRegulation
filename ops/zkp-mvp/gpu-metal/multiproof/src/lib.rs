//! Transport for native Goldilocks columns. The caller supplies trusted geometry,
//! the expected commitment root, and the verification profile's hash tag.
//! A compact opening has all query indices in order, one column and salt per
//! distinct index, and the missing sibling hashes in ascending level/index order.

use std::collections::{BTreeMap, BTreeSet};
use zkp_core::field::P;
use zkp_core::hashtag::{hasher, HashTag, LeafRule};
use zkp_core::merkle::{hash_pair_keyed, Digest};
use zkp_core::pcs::salt_leaf_keyed;

pub mod retained;

#[cfg(feature = "wide-rung")]
pub mod wide;

type Result<T> = std::result::Result<T, &'static str>;

#[derive(Clone, Copy)]
pub struct Columns {
    pub count: usize,
    pub rows: usize,
    pub depth: u32,
}

fn take<'a>(input: &mut &'a [u8], len: usize) -> Result<&'a [u8]> {
    let (value, rest) = input
        .split_at_checked(len)
        .ok_or("truncated column opening")?;
    *input = rest;
    Ok(value)
}

impl Columns {
    fn payload_len(self) -> Result<usize> {
        self.rows
            .checked_mul(8)
            .and_then(|x| x.checked_add(32))
            .ok_or("column too large")
    }

    pub fn native_len(self) -> Result<usize> {
        if self.count == 0 || self.rows == 0 || self.depth > 30 {
            return Err("unsupported tree geometry");
        }
        self.payload_len()?
            .checked_add(8 + 32 * self.depth as usize)
            .and_then(|s| s.checked_mul(self.count))
            .ok_or("opening too large")
    }

    fn index(self, input: &mut &[u8]) -> Result<u64> {
        let idx = u64::from_le_bytes(take(input, 8)?.try_into().unwrap());
        if idx >= 1u64 << self.depth {
            return Err("index outside committed domain");
        }
        Ok(idx)
    }
}

// The missing siblings are determined entirely by the verifier's geometry and
// the selected leaves. A parent is visited once even if both children are open.
fn missing_siblings(selected: &BTreeSet<u64>) -> impl Iterator<Item = u64> + '_ {
    selected
        .iter()
        .copied()
        .filter(|idx| !selected.contains(&(idx ^ 1)))
        .map(|idx| idx ^ 1)
}

fn parents(selected: &BTreeSet<u64>) -> BTreeSet<u64> {
    selected.iter().map(|idx| idx >> 1).collect()
}

/// Length of the payload after the ordered indices. Sharing that list across
/// several trees preserves each tree's own salts, frontier and root.
pub fn payload_extent(geometry: Columns, positions: &[u64]) -> Result<usize> {
    geometry.native_len()?;
    if positions.len() != geometry.count || positions.iter().any(|&p| p >= 1u64 << geometry.depth) {
        return Err("invalid shared query list");
    }
    let mut selected: BTreeSet<_> = positions.iter().copied().collect();
    let mut size = selected.len() * geometry.payload_len()?;
    for _ in 0..geometry.depth {
        size += 32 * missing_siblings(&selected).count();
        selected = parents(&selected);
    }
    Ok(size)
}

fn leaf(column_and_salt: &[u8], tag: &HashTag) -> Result<Digest> {
    let (column, salt) = column_and_salt.split_at(column_and_salt.len() - 32);
    if column
        .chunks_exact(8)
        .any(|w| u64::from_le_bytes(w.try_into().unwrap()) >= P)
    {
        return Err("noncanonical column word");
    }
    match tag.leaf_rule() {
        LeafRule::TwoStep => {
            let hash = *hasher(tag.column_key())
                .update(column)
                .finalize()
                .as_bytes();
            Ok(salt_leaf_keyed(
                &hash,
                salt.try_into().unwrap(),
                tag.leaf_key(),
            ))
        }
        LeafRule::SaltedColumn => {
            if tag.leaf_key().is_none() {
                return Err("salted column leaf requires keyed tag");
            }
            let mut h = hasher(tag.leaf_key());
            h.update(salt);
            h.update(column);
            Ok(*h.finalize().as_bytes())
        }
    }
}

/// Expand canonical bytes to the native ordered (index, column, salt, path)
/// records. The native PCS verifier subsequently checks the transcript's
/// sampled indices, claimed values and all polynomial constraints.
pub fn expand(
    geometry: Columns,
    mut input: &[u8],
    root: &Digest,
    tag: &HashTag,
) -> Result<Vec<u8>> {
    let size = geometry.native_len()?;
    let indices = (0..geometry.count)
        .map(|_| geometry.index(&mut input))
        .collect::<Result<Vec<_>>>()?;
    let mut selected: BTreeSet<u64> = indices.iter().copied().collect();
    let mut columns = BTreeMap::new();
    let mut tree = BTreeMap::new();
    let extent = geometry.payload_len()?;
    for &idx in &selected {
        let record = take(&mut input, extent)?;
        tree.insert((0, idx), leaf(record, tag)?);
        columns.insert(idx, record);
    }
    for level in 0..geometry.depth {
        for sibling in missing_siblings(&selected) {
            let digest: Digest = take(&mut input, 32)?.try_into().unwrap();
            tree.insert((level, sibling), digest);
        }
        selected = parents(&selected);
        for &idx in &selected {
            let digest = hash_pair_keyed(
                &tree[&(level, 2 * idx)],
                &tree[&(level, 2 * idx + 1)],
                tag.node_key(),
            );
            tree.insert((level + 1, idx), digest);
        }
    }
    if !input.is_empty() || tree[&(geometry.depth, 0)] != *root {
        return Err("compact proof extent or commitment root differs");
    }
    let mut original = Vec::with_capacity(size);
    for idx in indices {
        original.extend_from_slice(&idx.to_le_bytes());
        original.extend_from_slice(columns[&idx]);
        for level in 0..geometry.depth {
            original.extend_from_slice(&tree[&(level, (idx >> level) ^ 1)]);
        }
    }
    Ok(original)
}

/// Encode a native opening and check that the compact form authenticates and
/// restores every input byte. A repeated query retains its original ordinal.
pub fn pack(geometry: Columns, original: &[u8], root: &Digest, tag: &HashTag) -> Result<Vec<u8>> {
    if original.len() != geometry.native_len()? {
        return Err("native opening extent differs");
    }
    let mut input = original;
    let mut output = Vec::new();
    let mut columns = BTreeMap::new();
    let mut siblings = BTreeMap::new();
    for _ in 0..geometry.count {
        let idx = geometry.index(&mut input)?;
        output.extend_from_slice(&idx.to_le_bytes());
        columns
            .entry(idx)
            .or_insert(take(&mut input, geometry.payload_len()?)?);
        for level in 0..geometry.depth {
            siblings
                .entry((level, (idx >> level) ^ 1))
                .or_insert(take(&mut input, 32)?);
        }
    }
    let mut selected: BTreeSet<u64> = columns.keys().copied().collect();
    for record in columns.values() {
        output.extend_from_slice(record);
    }
    for level in 0..geometry.depth {
        for idx in missing_siblings(&selected) {
            output.extend_from_slice(siblings[&(level, idx)]);
        }
        selected = parents(&selected);
    }
    if expand(geometry, &output, root, tag)? != original {
        return Err("native path or repeated column differs");
    }
    Ok(output)
}

#[cfg(test)]
mod tests;
