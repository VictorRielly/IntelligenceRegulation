use std::cell::RefCell;
use slot_ir_eval::{Digest, StepHash, Transcript, field::Fp2, mask_prefix::{self, Refusal}};

struct RecordingHash(RefCell<Vec<(Option<Digest>, Vec<u8>)>>);
impl StepHash for RecordingHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        self.0.borrow_mut().push((key, bytes.to_vec()));
        std::array::from_fn(|i| i as u8)
    }
}
fn setup() -> (RecordingHash, Transcript) {
    (RecordingHash(RefCell::new(vec![])), Transcript { state: [7;32], counter: 17, key: Some([9;32]) })
}

#[test]
fn installed_prefix_preserves_ordered_repeats_and_transcript() {
    let (hash, mut tr) = setup();
    let zero = vec![Fp2::ZERO;1024];
    let p = mask_prefix::verify(&mut tr, &hash, &[(1,2);23], &[], &zero, &zero, 256).unwrap();
    assert_eq!(p.base_columns, 50);
    assert_eq!(p.weights, vec![vec![Fp2::ZERO;512];23]);
    assert_eq!(p.proximity_draws.len(), 48);
    assert_eq!(p.indices, [256,2312,272,2328].repeat(64));
    assert_eq!(tr.counter, 130);
    assert_eq!(tr.state, std::array::from_fn(|i| i as u8));
    assert_eq!(tr.key, Some([9;32]));
    let calls = hash.0.borrow();
    assert_eq!(calls.len(), 115);
    assert!(calls.iter().all(|(key,_)| *key == tr.key));
    assert_eq!(&calls[0].1[32..39], b"squeeze");
    assert_eq!(&calls[1].1[40..46], b"mask-q");
    assert_eq!(&calls[50].1[40..49], b"mask-prox");
    assert_eq!(&calls[51].1[32..39], b"squeeze");
}

#[test]
fn q_length_refuses_before_sum_and_later_draws() {
    let (hash, mut tr) = setup();
    assert_eq!(mask_prefix::verify(&mut tr, &hash, &[(1,2);23], &[], &[], &[], 0).unwrap_err(), Refusal::QLength);
    assert_eq!(tr.counter, 18);
    assert_eq!(hash.0.borrow().len(),1);
}

#[test]
fn sum_refuses_before_q_absorb() {
    let (hash, mut tr) = setup();
    let mut q = vec![Fp2::ZERO;1024]; q[512] = Fp2::ONE;
    assert_eq!(mask_prefix::verify(&mut tr, &hash, &[(1,2);23], &[], &q, &[], 0).unwrap_err(), Refusal::Sum);
    assert_eq!(tr.counter, 18);
    assert_eq!(hash.0.borrow().len(),1);
}

#[test]
fn proximity_length_refuses_after_its_draws() {
    let (hash, mut tr) = setup();
    let zero = vec![Fp2::ZERO;1024];
    assert_eq!(mask_prefix::verify(&mut tr, &hash, &[(1,2);23], &[], &zero, &[], 0).unwrap_err(), Refusal::ProxLength);
    assert_eq!(tr.counter, 66);
    assert_eq!(hash.0.borrow().len(),50);
}

#[test]
fn column_count_refuses_after_all_index_draws() {
    let (hash, mut tr) = setup();
    let zero = vec![Fp2::ZERO;1024];
    assert_eq!(mask_prefix::verify(&mut tr, &hash, &[(1,2);23], &[], &zero, &zero, 255).unwrap_err(), Refusal::ColumnCount);
    assert_eq!(tr.counter, 130);
    assert_eq!(hash.0.borrow().len(),115);
}
