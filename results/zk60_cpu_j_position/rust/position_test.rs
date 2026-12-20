use slot_ir_eval::{position, field::{Fp, Fp2}, Digest, StepHash, Transcript};
use std::cell::RefCell;

#[derive(Default)]
struct TraceHash(RefCell<Vec<(Option<Digest>, Vec<u8>)>>);
impl StepHash for TraceHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        self.0.borrow_mut().push((key, bytes.to_vec()));
        digest(key, bytes)
    }
}
fn digest(key: Option<Digest>, bytes: &[u8]) -> Digest {
    match key {
        Some(key) => *blake3::keyed_hash(&key, bytes).as_bytes(),
        None => *blake3::hash(bytes).as_bytes(),
    }
}
fn words(bytes: Digest) -> Fp2 {
    Fp2::new(Fp::from_u128(u128::from_le_bytes(bytes[..16].try_into().unwrap())),
        Fp::from_u128(u128::from_le_bytes(bytes[16..].try_into().unwrap())))
}

#[test]
fn two_draws_keep_input_and_key_and_serialize_in_order() {
    // Public fixture keys and states only.
    for key in [None, Some([9;32])] {
        let hash = TraceHash::default();
        let input = Transcript { state: [7;32], counter: 42, key };
        let actual = position::tag(&hash, &input);
        assert_eq!(input.state, [7;32]);
        assert_eq!(input.counter, 42);
        assert_eq!(input.key, key);
        let calls = hash.0.borrow();
        assert_eq!(calls.len(), 2);
        let mut state = input.state;
        let mut expected = Vec::new();
        for (i, (used_key, bytes)) in calls.iter().enumerate() {
            let message = [state.as_slice(), b"squeeze", &(42u64+i as u64).to_le_bytes()].concat();
            assert_eq!(*used_key, key);
            assert_eq!(*bytes, message);
            state = digest(key, &message);
            expected.extend_from_slice(&words(state).to_bytes());
        }
        assert_eq!(actual.as_slice(), expected);
        assert_ne!(&actual[..16], &actual[16..]);
    }
}

#[test]
fn joins_every_byte_of_both_halves() {
    let first = core::array::from_fn(|i| i as u8);
    let second = core::array::from_fn(|i| (16+i) as u8);
    assert_eq!(position::join(&first, &second), core::array::from_fn(|i| i as u8));
    let a = Fp2::new(Fp::from_u128(17), Fp::from_u128(0xffff_ffff));
    let b = Fp2::new(Fp::from_u128(33), Fp::from_u128(0x1234_5678_9abc));
    assert_eq!(position::pack(a,b).as_slice(), [a.to_bytes(),b.to_bytes()].concat());
}
