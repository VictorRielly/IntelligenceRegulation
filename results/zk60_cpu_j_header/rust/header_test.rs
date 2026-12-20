use slot_ir_eval::{header::{self, SourceShape}, field::{Fp, Fp2}, Digest, StepHash, Transcript};
use std::cell::RefCell;

#[derive(Default)]
struct TraceHash(RefCell<Vec<(Option<Digest>, Vec<u8>)>>);
impl StepHash for TraceHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        self.0.borrow_mut().push((key, bytes.to_vec()));
        match key {
            Some(key) => *blake3::keyed_hash(&key, bytes).as_bytes(),
            None => *blake3::hash(bytes).as_bytes(),
        }
    }
}

fn shape() -> SourceShape {
    SourceShape { lanes: 17, width_log: 9, data_rows: 13, code_log: 11, pads: 4 }
}

fn absorbed(message: &[u8]) -> (&[u8], &[u8]) {
    let size = u64::from_le_bytes(message[32..40].try_into().unwrap()) as usize;
    let data_size = u64::from_le_bytes(message[40+size..48+size].try_into().unwrap()) as usize;
    assert_eq!(message.len(), 48 + size + data_size);
    (&message[40..40+size], &message[48+size..])
}

#[test]
fn header_uses_exact_labels_roots_geometry_and_counter() {
    let hash = TraceHash::default();
    // Public synthetic test vectors, never release or owner material.
    let mut tr = Transcript { state: [1;32], counter: 17, key: Some([2;32]) };
    let a = [3;32]; let m = [4;32]; let h = [5;32];
    let a_shape = shape();
    let h_shape = SourceShape { lanes: 23, ..shape() };
    let got = header::begin(&hash, &mut tr, &a, &m, &h, &a_shape, &h_shape);
    assert_eq!(tr.counter, 20);
    let calls = hash.0.borrow();
    assert_eq!(calls.len(), 16);
    assert!(calls.iter().all(|(key, _)| *key == Some([2;32])));
    let labels: [&[u8];6] = [b"A", b"rows", b"log-cols", b"b6b-source-data-rows", b"b6b-source-code-log", b"b6b-source-pads"];
    for (i, label) in labels.into_iter().enumerate() { assert_eq!(absorbed(&calls[i].1).0, label); }
    assert_eq!(absorbed(&calls[0].1).1, &a);
    assert_eq!(absorbed(&calls[6].1), (b"M".as_slice(), m.as_slice()));
    assert_eq!(absorbed(&calls[10].1), (b"H".as_slice(), h.as_slice()));
    for (offset, values) in [(0, [17u64,9,13,11,4]), (10, [23u64,9,13,11,4])] {
        for (i, value) in values.into_iter().enumerate() { assert_eq!(absorbed(&calls[offset+i+1].1).1, value.to_le_bytes()); }
    }
    for i in 0..3 {
        assert_eq!(&calls[7+i].1[32..39], b"squeeze");
        assert_eq!(&calls[7+i].1[39..], (17u64+i as u64).to_le_bytes());
    }
    let expected = |i: usize| {
        let digest = *blake3::keyed_hash(&[2;32], &calls[i].1).as_bytes();
        Fp2::new(Fp::from_u128(u128::from_le_bytes(digest[..16].try_into().unwrap())),
            Fp::from_u128(u128::from_le_bytes(digest[16..].try_into().unwrap())))
    };
    assert_eq!(got.beta, expected(7));
    assert_eq!(got.gamma, expected(8));
    assert_eq!(got.alpha, expected(9));
    assert_ne!(got.beta, got.gamma);
}

#[test]
fn source_preserves_counter_and_absorbs_all_metadata() {
    let hash = TraceHash::default();
    let mut tr = Transcript { state: [0;32], counter: 99, key: None };
    header::source(&hash, &mut tr, true, &[7;32], &shape());
    assert_eq!(tr.counter, 99);
    let calls = hash.0.borrow();
    assert_eq!(calls.len(), 6);
    assert_eq!(absorbed(&calls[0].1).0, b"H");
    assert_eq!(absorbed(&calls[5].1), (b"b6b-source-pads".as_slice(), 4u64.to_le_bytes().as_slice()));
}
