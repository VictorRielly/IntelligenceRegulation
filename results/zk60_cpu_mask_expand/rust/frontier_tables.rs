use crate::Digest;

pub type Record = (usize, Vec<u8>);
pub type Node = (usize, usize, Digest);

// Selected positions determine traversal order. These tables preserve map
// replacement semantics by returning the most recently inserted matching key.
pub fn record_put(records: &mut Vec<Record>, key: usize, payload: Vec<u8>) {
    records.push((key, payload));
}

pub fn record_get<'a>(records: &'a [Record], key: usize) -> Option<&'a [u8]> {
    let mut i = records.len();
    while i > 0 {
        i -= 1;
        if records[i].0 == key {
            return Some(&records[i].1);
        }
    }
    None
}

pub fn node_put(nodes: &mut Vec<Node>, level: usize, position: usize, digest: Digest) {
    nodes.push((level, position, digest));
}

pub fn node_get(nodes: &[Node], level: usize, position: usize) -> Option<Digest> {
    let mut i = nodes.len();
    while i > 0 {
        i -= 1;
        if nodes[i].0 == level && nodes[i].1 == position {
            return Some(nodes[i].2);
        }
    }
    None
}
