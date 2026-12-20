use slot_ir_eval::{Digest, StepHash};
use slot_ir_eval::field::P;
use slot_ir_eval::frontier_expand::expand;
use slot_ir_eval::frontier_read::Refusal;

struct NativeHash;
impl StepHash for NativeHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        match key {
            Some(key) => *blake3::keyed_hash(&key, bytes).as_bytes(),
            None => *blake3::hash(bytes).as_bytes(),
        }
    }
}

fn pair(hash: &NativeHash, key: Option<Digest>, left: Digest, right: Digest) -> Digest {
    hash.digest(key, &[left.as_slice(), right.as_slice()].concat())
}

fn fixture() -> (Vec<u8>, Digest, Vec<u8>) {
    let hash = NativeHash;
    let leaf_key = Some([3; 32]);
    let node_key = Some([5; 32]);
    let salt0 = [13; 32];
    let salt2 = [17; 32];
    let sibling1 = [19; 32];
    let sibling3 = [29; 32];
    let payload0 = [1_u64.to_le_bytes().as_slice(), salt0.as_slice()].concat();
    let payload2 = [2_u64.to_le_bytes().as_slice(), salt2.as_slice()].concat();
    let leaf0 = hash.digest(leaf_key, &[salt0.as_slice(), &1_u64.to_le_bytes()].concat());
    let leaf2 = hash.digest(leaf_key, &[salt2.as_slice(), &2_u64.to_le_bytes()].concat());
    let parent0 = pair(&hash, node_key, leaf0, sibling1);
    let parent1 = pair(&hash, node_key, leaf2, sibling3);
    let root = pair(&hash, node_key, parent0, parent1);
    let compact = [2_u64.to_le_bytes().as_slice(), &0_u64.to_le_bytes(), &2_u64.to_le_bytes(),
        payload0.as_slice(), payload2.as_slice(), sibling1.as_slice(), sibling3.as_slice()].concat();
    let record0 = [0_u64.to_le_bytes().as_slice(), payload0.as_slice(), sibling1.as_slice(), parent1.as_slice()].concat();
    let record2 = [2_u64.to_le_bytes().as_slice(), payload2.as_slice(), sibling3.as_slice(), parent0.as_slice()].concat();
    let restored = [record2.as_slice(), record0.as_slice(), record2.as_slice()].concat();
    (compact, root, restored)
}

#[test]
fn complete_expand_preserves_order_and_repeats() {
    let (wire, root, expected) = fixture();
    let restored = expand(&NativeHash, Some([3; 32]), Some([5; 32]), 3, 1, 2, root, &wire).unwrap();
    assert_eq!(restored, expected);
    assert_eq!(restored.len(), 336);
    let salt = [11; 32];
    let words = 23_u64.to_le_bytes();
    let root = NativeHash.digest(None, &[salt.as_slice(), words.as_slice()].concat());
    let single = [0_u64.to_le_bytes().as_slice(), words.as_slice(), salt.as_slice()].concat();
    assert_eq!(expand(&NativeHash, None, None, 1, 1, 0, root, &single), Ok(single));
}

#[test]
fn complete_expand_refusals() {
    let (wire, root, _) = fixture();
    let run = |bytes: &[u8]| expand(&NativeHash, Some([3; 32]), Some([5; 32]), 3, 1, 2, root, bytes);
    let mut position = wire.clone();
    position[..8].copy_from_slice(&4_u64.to_le_bytes());
    assert_eq!(run(&position), Err(Refusal::Position));
    let mut word = wire.clone();
    word[24..32].copy_from_slice(&P.to_le_bytes());
    assert_eq!(run(&word), Err(Refusal::Noncanonical));
    let mut salt = wire.clone();
    salt[32] ^= 1;
    assert_eq!(run(&salt), Err(Refusal::RootOrExtent));
    assert_eq!(run(&wire[..wire.len() - 1]), Err(Refusal::Truncated));
    let mut trailing = wire.clone();
    trailing.push(0);
    assert_eq!(run(&trailing), Err(Refusal::RootOrExtent));
    assert_eq!(expand(&NativeHash, Some([3; 32]), Some([5; 32]), 3, 1, 2, [0; 32], &wire),
        Err(Refusal::RootOrExtent));
    assert_eq!(expand(&NativeHash, None, None, 0, 1, 2, root, &wire), Err(Refusal::Geometry));
}
