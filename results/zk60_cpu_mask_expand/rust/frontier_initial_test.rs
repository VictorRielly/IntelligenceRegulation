use std::cell::RefCell;
use slot_ir_eval::{Digest, StepHash};
use slot_ir_eval::field::P;
use slot_ir_eval::frontier_initial::initial;
use slot_ir_eval::frontier_read::Refusal;
use slot_ir_eval::frontier_tables::{record_get, node_get};

#[derive(Default)]
struct Recorded(RefCell<Vec<(Option<Digest>, Vec<u8>)>>);
impl StepHash for Recorded {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        self.0.borrow_mut().push((key, bytes.to_vec()));
        [bytes[0]; 32]
    }
}

#[test]
fn selected_payload_order_and_tables() {
    let hash = Recorded::default();
    let first = [5_u64.to_le_bytes().as_slice(), [11; 32].as_slice()].concat();
    let second = [29_u64.to_le_bytes().as_slice(), [17; 32].as_slice()].concat();
    let wire = [first.as_slice(), second.as_slice(), &[9, 8, 7]].concat();
    let (records, nodes, rest) = initial(&hash, Some([31; 32]), 1, 40, &[0, 2], &wire).unwrap();
    assert_eq!(records.len(), 2);
    assert_eq!(nodes.len(), 2);
    assert_eq!(record_get(&records, 0), Some(first.as_slice()));
    assert_eq!(record_get(&records, 2), Some(second.as_slice()));
    assert_eq!(record_get(&records, 1), None);
    assert_eq!(node_get(&nodes, 0, 0), Some([11; 32]));
    assert_eq!(node_get(&nodes, 0, 2), Some([17; 32]));
    assert_eq!(rest, &[9, 8, 7]);
    assert_eq!(*hash.0.borrow(), vec![
        (Some([31; 32]), [[11; 32].as_slice(), &5_u64.to_le_bytes()].concat()),
        (Some([31; 32]), [[17; 32].as_slice(), &29_u64.to_le_bytes()].concat()),
    ]);
}

#[test]
fn initial_refusal_order_and_empty_selection() {
    let hash = Recorded::default();
    let bad = [P.to_le_bytes().as_slice(), [0; 32].as_slice()].concat();
    assert_eq!(initial(&hash, None, 1, 40, &[0, 2], &bad), Err(Refusal::Noncanonical));
    assert_eq!(initial(&hash, None, 1, 40, &[0], &[0; 39]), Err(Refusal::Truncated));
    assert!(hash.0.borrow().is_empty());
    assert_eq!(initial(&hash, None, 1, 40, &[], &bad), Ok((vec![], vec![], bad.as_slice())));
}
