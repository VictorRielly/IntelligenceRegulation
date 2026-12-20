use std::cell::RefCell;
use slot_ir_eval::{Digest, StepHash};
use slot_ir_eval::field::P;
use slot_ir_eval::frontier_payload::{canonical_words, leaf};
use slot_ir_eval::frontier_read::Refusal;

#[derive(Default)]
struct Recorded(RefCell<Vec<(Option<Digest>, Vec<u8>)>>);

impl StepHash for Recorded {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        self.0.borrow_mut().push((key, bytes.to_vec()));
        [7; 32]
    }
}

#[test]
fn canonical_words_and_first_refusal() {
    let mut bytes = 13_u64.to_le_bytes().to_vec();
    bytes.extend_from_slice(&(P - 1).to_le_bytes());
    bytes.extend_from_slice(&[9, 8, 7]);
    assert_eq!(canonical_words(&bytes, 2), Ok(&bytes[16..]));
    assert_eq!(canonical_words(&bytes, 0), Ok(&bytes[..]));
    assert_eq!(canonical_words(&bytes[..15], 2), Err(Refusal::WireTruncated));
    let mut bad = P.to_le_bytes().to_vec();
    bad.extend_from_slice(&[0, 1]);
    assert_eq!(canonical_words(&bad, 2), Err(Refusal::Noncanonical));
}

#[test]
fn exact_salt_first_call_and_extent_checks() {
    let hash = Recorded::default();
    let words = [5_u64.to_le_bytes(), 29_u64.to_le_bytes()].concat();
    let salt = [17; 32];
    let payload = [words.as_slice(), salt.as_slice()].concat();
    let key = Some([31; 32]);
    assert_eq!(leaf(&hash, key, 2, &payload), Ok([7; 32]));
    assert_eq!(*hash.0.borrow(), vec![(key, [salt.as_slice(), words.as_slice()].concat())]);
    assert_eq!(leaf(&hash, None, 0, &salt), Ok([7; 32]));
    assert_eq!(hash.0.borrow()[1], (None, salt.to_vec()));
    let mut extra = payload.clone();
    extra.push(0);
    assert_eq!(leaf(&hash, key, 2, &extra), Err(Refusal::PayloadExtent));
    assert_eq!(leaf(&hash, key, 2, &payload[..47]), Err(Refusal::Truncated));
    assert_eq!(leaf(&hash, key, 2, &payload[..15]), Err(Refusal::WireTruncated));
    let mut bad = payload;
    bad[..8].copy_from_slice(&P.to_le_bytes());
    assert_eq!(leaf(&hash, key, 2, &bad), Err(Refusal::Noncanonical));
    assert_eq!(hash.0.borrow().len(), 2);
}
