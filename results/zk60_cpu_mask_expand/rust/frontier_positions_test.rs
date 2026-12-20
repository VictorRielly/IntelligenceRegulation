use slot_ir_eval::frontier_positions::{insert_position,sorted_unique,contains,missing_siblings,parents};

#[test]
fn insertion_preserves_original_tail_and_repeated_query_selection() {
    assert_eq!(insert_position(3,&[]),vec![3]);
    assert_eq!(insert_position(3,&[1,3,5]),vec![1,3,5]);
    assert_eq!(insert_position(2,&[1,3,5]),vec![1,2,3,5]);
    assert_eq!(insert_position(5,&[9,1]),vec![5,9,1]);
    assert_eq!(sorted_unique(&[2,0,2,4095,1,0]),vec![0,1,2,4095]);
    assert!(contains(&[2,0,2],0));
    assert!(!contains(&[2,0,2],1));
}

#[test]
fn selected_traversal_and_parent_deduplication_match_the_frontier_order() {
    assert_eq!(missing_siblings(&[0,2]),vec![1,3]);
    assert_eq!(missing_siblings(&[0,1,3,6,7,4095]),vec![2,4094]);
    assert_eq!(parents(&[0,1,3,6,7,4095]),vec![0,1,3,2047]);
    assert_eq!(sorted_unique(&[]),vec![]);
    assert_eq!(parents(&[]),vec![]);
}
