use slot_ir_eval::frontier_tables::{record_put,record_get,node_put,node_get};

#[test]
fn record_lookup_preserves_latest_binding_and_missing_keys() {
    let mut records=vec![];
    assert_eq!(record_get(&records,3),None);
    record_put(&mut records,3,vec![1,2]);
    record_put(&mut records,1,vec![4]);
    record_put(&mut records,3,vec![5,6,7]);
    assert_eq!(record_get(&records,3),Some(&[5,6,7][..]));
    assert_eq!(record_get(&records,1),Some(&[4][..]));
    assert_eq!(record_get(&records,2),None);
}

#[test]
fn node_lookup_uses_both_coordinates_and_latest_binding() {
    let mut nodes=vec![];
    assert_eq!(node_get(&nodes,0,2),None);
    node_put(&mut nodes,0,2,[1;32]);
    node_put(&mut nodes,1,2,[2;32]);
    node_put(&mut nodes,0,3,[3;32]);
    node_put(&mut nodes,0,2,[4;32]);
    assert_eq!(node_get(&nodes,0,2),Some([4;32]));
    assert_eq!(node_get(&nodes,1,2),Some([2;32]));
    assert_eq!(node_get(&nodes,0,3),Some([3;32]));
    assert_eq!(node_get(&nodes,2,0),None);
}
