use std::cell::RefCell;
use slot_ir_eval::{opening_indices::indices, Digest, StepHash, Transcript};

struct Recorded {
    key: Option<Digest>,
    messages: RefCell<Vec<Vec<u8>>>,
}

impl StepHash for Recorded {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        assert_eq!(key, self.key);
        self.messages.borrow_mut().push(bytes.to_vec());
        std::array::from_fn(|i| i as u8)
    }
}

fn fixture(key: Option<Digest>) {
    for n in [0, 1, 4, 5, 256] {
        let hash = Recorded { key, messages: RefCell::new(Vec::new()) };
        let mut tr = Transcript { state: [77; 32], counter: 19, key };
        let got = indices(&mut tr, &hash, n, 4096);
        let expected: Vec<usize> = [256, 2312, 272, 2328].into_iter().cycle().take(n).collect();
        assert_eq!(got, expected);
        let count = (n + 3) / 4;
        assert_eq!(tr.counter, 19 + count as u64);
        assert_eq!(tr.key, key);
        assert_eq!(hash.messages.borrow().len(), count);
        for (i, message) in hash.messages.borrow().iter().enumerate() {
            assert_eq!(message.len(), 47);
            let state: Digest = if i == 0 { [77; 32] } else { std::array::from_fn(|j| j as u8) };
            assert_eq!(&message[..32], &state);
            assert_eq!(&message[32..39], b"squeeze");
            assert_eq!(&message[39..], &(19 + i as u64).to_le_bytes());
        }
        assert_eq!(tr.state, if n == 0 { [77; 32] } else { std::array::from_fn(|i| i as u8) });
    }
}

#[test]
fn unkeyed_partial_and_complete_batches() { fixture(None); }

#[test]
fn keyed_partial_and_complete_batches() { fixture(Some([39; 32])); }

#[test]
#[should_panic]
fn non_power_of_two_refuses() {
    let hash = Recorded { key: None, messages: RefCell::new(Vec::new()) };
    let mut tr = Transcript { state: [77; 32], counter: 19, key: None };
    indices(&mut tr, &hash, 1, 4095);
}
