use slot_ir_eval::frontier_position_read::{position, positions};
use slot_ir_eval::frontier_read::Refusal;

#[test]
fn domain_boundaries_and_truncation() {
    assert_eq!(position(&0_u64.to_le_bytes(), 0), Ok((0, &[][..])));
    assert_eq!(position(&1_u64.to_le_bytes(), 0), Err(Refusal::Position));
    assert_eq!(position(&((1_u64 << 30) - 1).to_le_bytes(), 30), Ok(((1 << 30) - 1, &[][..])));
    assert_eq!(position(&(1_u64 << 30).to_le_bytes(), 30), Err(Refusal::Position));
    assert_eq!(position(&[0; 7], 2), Err(Refusal::Truncated));
}

#[test]
fn raw_order_repeats_and_first_refusal() {
    let mut wire = [2_u64.to_le_bytes(), 0_u64.to_le_bytes(), 2_u64.to_le_bytes()].concat();
    wire.extend_from_slice(&[9, 8, 7]);
    assert_eq!(positions(&wire, 3, 2), Ok((vec![2, 0, 2], &wire[24..])));
    assert_eq!(positions(&wire, 0, 2), Ok((vec![], &wire[..])));
    let mut bad = 4_u64.to_le_bytes().to_vec();
    bad.push(0);
    assert_eq!(positions(&bad, 2, 2), Err(Refusal::Position));
}
