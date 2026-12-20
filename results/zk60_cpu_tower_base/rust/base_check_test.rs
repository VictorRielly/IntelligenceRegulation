use std::cell::Cell;
use slot_ir_eval::{base_check as base, field::{Fp, Fp2, P}, Digest, StepHash, Transcript};

// This deliberately constant test backend checks control flow and transcript counts only.
// It is not a cryptographic backend or evidence for a production proof's acceptance.
struct ZeroHash { calls: Cell<usize> }
impl ZeroHash { fn new() -> Self { Self { calls: Cell::new(0) } } }
impl StepHash for ZeroHash {
    fn digest(&self, _key: Option<Digest>, _bytes: &[u8]) -> Digest {
        self.calls.set(self.calls.get() + 1);
        [0; 32]
    }
}

fn shape() -> base::Shape {
    base::Shape { role: base::Role::W4, rows: 1, width: 2, pads: 2, checks: 120, code_log: 3 }
}
fn keys() -> base::Keys { base::Keys { leaf: [1; 32], node: Some([2; 32]) } }
fn transcript() -> Transcript { Transcript { state: [3; 32], counter: 17, key: Some([4; 32]) } }
fn batch() -> base::Batch {
    base::Batch { rows: 1, width: 2, weights: vec![Fp2::ZERO; 2], target: Fp2::ZERO,
        transcript: transcript(), allow_zero: true }
}
fn column() -> base::Column {
    base::Column { words: vec![Fp(0); 2], salt: [5; 32], path: vec![[0; 32]; 3] }
}
fn proof() -> base::Proof {
    base::Proof { mask_root: [0; 32], mask_target: Fp2::ZERO,
        message: vec![Fp2::ZERO; 2], pads: vec![Fp2::ZERO; 2],
        columns: (0..120).map(|_| base::Opened { position: 0, data: column(), mask: column() }).collect() }
}

#[test]
fn geometry_bytes_use_the_original_five_u64_words() {
    let bytes = base::shape_bytes(&shape());
    let expected: Vec<u8> = [1u64, 2, 2, 120, 3].iter().flat_map(|x| x.to_le_bytes()).collect();
    assert_eq!(bytes, expected);
    assert_eq!(bytes.len(), 40);
}

#[test]
fn start_refuses_before_hashing_and_zero_policy_draws_once() {
    let hash = ZeroHash::new();
    let mut s = shape();
    s.role = base::Role::W3;
    assert!(matches!(base::start(&hash, &s, &batch(), &[0; 32], &[0; 32], Fp2::ZERO),
        Err(base::Refusal::Geometry)));
    assert_eq!(hash.calls.get(), 0);
    assert!(matches!(base::start(&hash, &shape(), &batch(), &[0; 32], &[0; 32],
        Fp2 { c0: Fp(P), c1: Fp(0) }), Err(base::Refusal::NonCanonical)));
    assert_eq!(hash.calls.get(), 0);
    let mut b = batch();
    b.allow_zero = false;
    assert!(matches!(base::start(&hash, &shape(), &b, &[0; 32], &[0; 32], Fp2::ZERO),
        Err(base::Refusal::DegenerateChallenge)));
    assert_eq!(hash.calls.get(), 5);
}

#[test]
fn positions_keep_all_120_repeats_and_exact_counter() {
    let hash = ZeroHash::new();
    let mut tr = transcript();
    assert_eq!(base::positions(&hash, &mut tr, &shape(), &[Fp2::ZERO], &[Fp2::ZERO; 2]),
        Err(base::Refusal::Geometry));
    assert_eq!(tr.counter, 17);
    assert_eq!(tr.state, [3; 32]);
    assert_eq!(hash.calls.get(), 0);
    let positions = base::positions(&hash, &mut tr, &shape(), &[Fp2::ZERO; 2], &[Fp2::ZERO; 2]).unwrap();
    assert_eq!(positions, vec![0; 120]);
    assert_eq!(tr.counter, 47);
    assert_eq!(hash.calls.get(), 32);
}

#[test]
fn full_base_fixture_keeps_both_paths_at_every_repeated_position() {
    let hash = ZeroHash::new();
    let out = base::verify(&hash, &keys(), &keys(), &shape(), [0; 32], &batch(), &proof()).unwrap();
    assert_eq!(out.counter, 48);
    assert_eq!(out.state, [0; 32]);
    assert_eq!(out.key, Some([4; 32]));
    assert_eq!(hash.calls.get(), 997);
}

#[test]
fn column_order_and_authentication_fail_before_later_columns() {
    let hash = ZeroHash::new();
    let mut p = proof();
    p.columns[1].position = 1;
    assert!(matches!(base::verify(&hash, &keys(), &keys(), &shape(), [0; 32], &batch(), &p),
        Err(base::Refusal::Authentication)));
    assert_eq!(hash.calls.get(), 45);
    hash.calls.set(0);
    let mut p = proof();
    p.columns[0].data.words[0] = Fp(P);
    assert!(matches!(base::verify(&hash, &keys(), &keys(), &shape(), [0; 32], &batch(), &p),
        Err(base::Refusal::NonCanonical)));
    assert_eq!(hash.calls.get(), 37);
    hash.calls.set(0);
    let mut p = proof();
    p.columns[0].mask.path.pop();
    assert!(matches!(base::verify(&hash, &keys(), &keys(), &shape(), [0; 32], &batch(), &p),
        Err(base::Refusal::Geometry)));
    assert_eq!(hash.calls.get(), 41);
}

#[test]
fn terminal_mismatch_is_checked_before_column_hashes() {
    let hash = ZeroHash::new();
    let mut b = batch();
    let mut p = proof();
    b.weights[0] = Fp2::ONE;
    p.message[0] = Fp2::ONE;
    assert!(matches!(base::verify(&hash, &keys(), &keys(), &shape(), [0; 32], &b, &p),
        Err(base::Refusal::Terminal)));
    assert_eq!(hash.calls.get(), 37);
}

struct BlakeHash { calls: Cell<usize> }
impl StepHash for BlakeHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        self.calls.set(self.calls.get() + 1);
        match key {
            Some(key) => *blake3::keyed_hash(&key, bytes).as_bytes(),
            None => *blake3::hash(bytes).as_bytes(),
        }
    }
}

// Every leaf contains the honest zero column. Equal siblings make this compact
// fixture's paths valid at every sampled position; the two lanes use different keys.
fn zero_column_tree(hash: &BlakeHash, keys: &base::Keys, salt: Digest) -> (Digest, base::Column) {
    let mut payload = salt.to_vec();
    payload.extend_from_slice(&[0u8; 16]);
    let mut current = hash.digest(Some(keys.leaf), &payload);
    let mut path = Vec::new();
    for _ in 0..shape().code_log {
        path.push(current);
        let mut pair = current.to_vec();
        pair.extend_from_slice(&current);
        current = hash.digest(keys.node, &pair);
    }
    (current, base::Column { words: vec![Fp(0); 2], salt, path })
}

#[test]
fn keyed_blake3_zero_column_fixture_matches_replayed_transcript() {
    let hash = BlakeHash { calls: Cell::new(0) };
    let data_keys = keys();
    let mask_keys = base::Keys { leaf: [6; 32], node: Some([7; 32]) };
    let (root, data) = zero_column_tree(&hash, &data_keys, [5; 32]);
    let (mask_root, mask) = zero_column_tree(&hash, &mask_keys, [8; 32]);
    assert_ne!(root, mask_root);
    let s = shape();
    let b = batch();
    let (mut expected, _) = base::start(&hash, &s, &b, &root, &mask_root, Fp2::ZERO).unwrap();
    let sampled = base::positions(&hash, &mut expected, &s, &[Fp2::ZERO; 2], &[Fp2::ZERO; 2]).unwrap();
    assert_eq!(sampled.len(), 120);
    assert!(sampled.iter().any(|&position| position != sampled[0]));
    let mut p = base::Proof { mask_root, mask_target: Fp2::ZERO,
        message: vec![Fp2::ZERO; 2], pads: vec![Fp2::ZERO; 2],
        columns: sampled.into_iter().map(|position| base::Opened {
            position,
            data: base::Column { words: data.words.clone(), salt: data.salt, path: data.path.clone() },
            mask: base::Column { words: mask.words.clone(), salt: mask.salt, path: mask.path.clone() },
        }).collect() };
    hash.calls.set(0);
    let ending = base::verify(&hash, &data_keys, &mask_keys, &s, root, &b, &p).unwrap();
    assert_eq!(ending.state, expected.state);
    assert_eq!(ending.counter, expected.counter);
    assert_eq!(ending.key, expected.key);
    assert_eq!(ending.counter, 48);
    assert_eq!(hash.calls.get(), 997);
    p.columns[0].data.words[0] = Fp(1);
    assert!(matches!(base::verify(&hash, &data_keys, &mask_keys, &s, root, &b, &p),
        Err(base::Refusal::Authentication)));
}
