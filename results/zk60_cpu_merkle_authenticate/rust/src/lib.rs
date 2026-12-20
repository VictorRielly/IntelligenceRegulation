pub type Digest = [u8; 32];

const MODULUS: u64 = 0xFFFF_FFFF_0000_0001;

/// One digest of precisely the supplied bytes under the supplied optional key.
pub trait MerkleHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest;
}

#[derive(Debug, Eq, PartialEq)]
pub enum Rejection {
    Geometry,
    NonCanonical,
    Authentication,
}

fn all_canonical(words: &[u64]) -> bool {
    let mut j = 0;
    while j < words.len() {
        if words[j] >= MODULUS {
            return false;
        }
        j += 1;
    }
    true
}

/// Buffer the same byte sequence as the shipped salted-column hash updates.
fn leaf_payload(salt: Digest, words: &[u64]) -> Vec<u8> {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&salt);
    let mut j = 0;
    while j < words.len() {
        bytes.extend_from_slice(&words[j].to_le_bytes());
        j += 1;
    }
    bytes
}

fn hash_parent<H: MerkleHash>(
    hash: &H, key: Option<Digest>, left: Digest, right: Digest,
) -> Digest {
    let mut bytes = Vec::with_capacity(64);
    bytes.extend_from_slice(&left);
    bytes.extend_from_slice(&right);
    hash.digest(key, &bytes)
}

fn fold_path<H: MerkleHash>(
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

/// J v2 salted-column branch of authenticate, with verifier-owned geometry and keys prepared.
pub fn proposed_authenticate<H: MerkleHash>(
    hash: &H, domain: usize, lanes: usize, depth: usize, leaf_key: Option<Digest>,
    node_key: Option<Digest>, root: &Digest, at: usize, words: &[u64],
    salt: Digest, path: &[Digest],
) -> Result<(), Rejection> {
    if at >= domain || words.len() != lanes || path.len() != depth {
        return Err(Rejection::Geometry);
    }
    if !all_canonical(words) {
        return Err(Rejection::NonCanonical);
    }
    let key = match leaf_key {
        Some(key) => key,
        None => return Err(Rejection::Geometry),
    };
    let leaf = hash.digest(Some(key), &leaf_payload(salt, words));
    if fold_path(hash, node_key, at, leaf, path) != *root {
        return Err(Rejection::Authentication);
    }
    Ok(())
}
