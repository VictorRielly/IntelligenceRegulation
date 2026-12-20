use crate::{Digest, StepHash};
use crate::frontier_read::{self as read, Refusal};
use crate::frontier_payload;
use crate::frontier_tables::{self as tables, Record, Node};

pub fn initial_one<'a, H: StepHash>(hash: &H, leaf_key: Option<Digest>, rows: usize,
    payload_len: usize, wire: &'a [u8]) -> Result<(Vec<u8>, Digest, &'a [u8]), Refusal>
{
    let (payload, rest) = read::take(wire, payload_len)?;
    let digest = frontier_payload::leaf(hash, leaf_key, rows, payload)?;
    Ok((payload.to_vec(), digest, rest))
}

pub fn initial<'a, H: StepHash>(hash: &H, leaf_key: Option<Digest>, rows: usize,
    payload_len: usize, selected: &[usize], mut wire: &'a [u8])
    -> Result<(Vec<Record>, Vec<Node>, &'a [u8]), Refusal>
{
    let mut records = Vec::new();
    let mut nodes = Vec::new();
    let mut j = 0;
    while j < selected.len() {
        let position = selected[j];
        let (payload, digest, rest) = initial_one(hash, leaf_key, rows, payload_len, wire)?;
        tables::record_put(&mut records, position, payload);
        tables::node_put(&mut nodes, 0, position, digest);
        wire = rest;
        j += 1;
    }
    Ok((records, nodes, wire))
}
