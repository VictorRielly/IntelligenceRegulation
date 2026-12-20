use cpu_merkle_authenticate::{proposed_authenticate, Digest, MerkleHash, Rejection};
use std::cell::RefCell;
use std::collections::VecDeque;

type Query = (Option<Digest>, Vec<u8>, Digest);

struct RecordedHash(RefCell<VecDeque<Query>>);

impl MerkleHash for RecordedHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        let (expected_key, expected_bytes, result) =
            self.0.borrow_mut().pop_front().expect("unexpected hash call");
        assert_eq!(key, expected_key);
        assert_eq!(bytes, expected_bytes);
        result
    }
}

const LEAF_KEY: Digest = [0x21; 32];
const NODE_KEY: Digest = [0x22; 32];
const SALT: Digest = [0x10; 32];
const PATH: [Digest; 2] = [[0x30; 32], [0x31; 32]];
const WORDS: [u64; 2] = [0x0102_0304_0506_0708, 1];
const ROOT: Digest = [0x42; 32];

fn recorded_path() -> RecordedHash {
    let mut payload = SALT.to_vec();
    payload.extend_from_slice(&[8, 7, 6, 5, 4, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0]);
    let first = [[0x30; 32], [0x40; 32]].concat();
    let second = [[0x41; 32], [0x31; 32]].concat();
    RecordedHash(RefCell::new(VecDeque::from([
        (Some(LEAF_KEY), payload, [0x40; 32]),
        (Some(NODE_KEY), first, [0x41; 32]),
        (Some(NODE_KEY), second, ROOT),
    ])))
}

#[test]
fn exact_hash_inputs_and_the_root_comparison() {
    let cases = [(ROOT, Ok(())), ([0x93; 32], Err(Rejection::Authentication))];
    for (root, expected) in cases {
        let hash = recorded_path();
        assert_eq!(
            proposed_authenticate(
                &hash, 4, 2, 2, Some(LEAF_KEY), Some(NODE_KEY), &root, 1, &WORDS, SALT, &PATH,
            ),
            expected,
        );
        assert!(hash.0.borrow().is_empty());
    }
}

#[test]
fn malformed_inputs_stop_before_hashing() {
    let no_queries = RecordedHash(RefCell::new(VecDeque::new()));
    assert_eq!(
        proposed_authenticate(
            &no_queries, 4, 2, 2, Some(LEAF_KEY), Some(NODE_KEY), &ROOT, 4, &WORDS, SALT, &PATH,
        ),
        Err(Rejection::Geometry),
    );
    assert_eq!(
        proposed_authenticate(
            &no_queries, 4, 2, 2, Some(LEAF_KEY), Some(NODE_KEY), &ROOT, 1, &WORDS, SALT, &PATH[..1],
        ),
        Err(Rejection::Geometry),
    );
    assert_eq!(
        proposed_authenticate(
            &no_queries, 4, 2, 2, Some(LEAF_KEY), Some(NODE_KEY), &ROOT, 1,
            &[0xFFFF_FFFF_0000_0001, 1], SALT, &PATH,
        ),
        Err(Rejection::NonCanonical),
    );
    assert_eq!(
        proposed_authenticate(
            &no_queries, 4, 2, 2, None, Some(NODE_KEY), &ROOT, 1, &WORDS, SALT, &PATH,
        ),
        Err(Rejection::Geometry),
    );
}
