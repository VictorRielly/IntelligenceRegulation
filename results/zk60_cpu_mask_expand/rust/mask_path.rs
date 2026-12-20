//! Existing published leaf and path loops, adapted to StepHash and the field-word wrapper.
use crate::{Digest, StepHash};
use crate::field::Fp;

fn leaf_payload(salt: Digest, words: &[Fp]) -> Vec<u8> {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&salt);
    let mut j = 0;
    while j < words.len() {
        bytes.extend_from_slice(&words[j].0.to_le_bytes());
        j += 1;
    }
    bytes
}

pub(crate) fn hash_parent<H: StepHash>(
    hash: &H, key: Option<Digest>, left: Digest, right: Digest,
) -> Digest {
    let mut bytes = Vec::with_capacity(64);
    bytes.extend_from_slice(&left);
    bytes.extend_from_slice(&right);
    hash.digest(key, &bytes)
}

fn fold_path<H: StepHash>(
    hash: &H, node_key: Option<Digest>, mut position: usize, mut current: Digest,
    path: &[Digest],
) -> Digest {
    let mut j = 0;
    while j < path.len() {
        let sibling = path[j];
        current = if position % 2 == 0 {
            hash_parent(hash, node_key, current, sibling)
        } else {
            hash_parent(hash, node_key, sibling, current)
        };
        position /= 2;
        j += 1;
    }
    current
}

/// The opening caller retains its original shape checks before this operation.
pub fn rejected<H: StepHash>(hash: &H, leaf_key: Option<Digest>, node_key: Option<Digest>,
    root: Digest, position: usize, words: &[Fp], salt: Digest, path: &[Digest]) -> bool
{
    let leaf = hash.digest(leaf_key, &leaf_payload(salt, words));
    fold_path(hash, node_key, position, leaf, path) != root
}
