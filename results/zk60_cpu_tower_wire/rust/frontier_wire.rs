//! String-result adapter for the existing frame-reader expansion interface.
use crate::{Digest, StepHash};
use crate::frontier_read::Refusal;

pub fn message(error: Refusal) -> String {
    let text = match error {
        Refusal::Geometry => "unsupported tree geometry",
        Refusal::ColumnTooLarge => "column too large",
        Refusal::OpeningTooLarge => "opening too large",
        Refusal::Truncated => "truncated column opening",
        Refusal::WireTruncated => "private block wire: truncated frame",
        Refusal::Noncanonical => "noncanonical column word",
        Refusal::PayloadExtent => "invalid column payload extent",
        Refusal::Position => "index outside committed domain",
        Refusal::MissingNode => "missing frontier node",
        Refusal::MissingColumn => "missing compact column",
        Refusal::RootOrExtent => "compact proof extent or commitment root differs",
    };
    String::from(text)
}

pub fn expand<H: StepHash>(hash: &H, leaf_key: Option<Digest>, node_key: Option<Digest>,
    count: usize, rows: usize, depth: usize, root: Digest, wire: &[u8])
    -> Result<Vec<u8>, String>
{
    match crate::frontier_expand::expand(hash, leaf_key, node_key, count, rows, depth, root, wire) {
        Ok(value) => Ok(value),
        Err(error) => Err(message(error)),
    }
}
