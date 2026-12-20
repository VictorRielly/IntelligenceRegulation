use slot_ir_eval::{Digest, StepHash, field::Fp, tower_read::Columns, tower_first, tower_wire};
struct Blake;
impl StepHash for Blake {
    fn digest(&self,key:Option<Digest>,input:&[u8])->Digest {
        match key { Some(key)=>*blake3::keyed_hash(&key,input).as_bytes(),None=>*blake3::hash(input).as_bytes() }
    }
}
fn ext(out:&mut Vec<u8>,a:u64,b:u64) { out.extend_from_slice(&a.to_le_bytes());out.extend_from_slice(&b.to_le_bytes()); }
fn payload(value:u64,salt:u8)->Vec<u8> { let mut out=value.to_le_bytes().to_vec();out.extend_from_slice(&[salt;32]);out }
fn root(value:u64,salt:u8,key:u8)->Digest { let mut out=vec![salt;32];out.extend_from_slice(&value.to_le_bytes());Blake.digest(Some([key;32]),&out) }
fn first_fixture()->(tower_first::Geometry,Vec<u8>,Digest,Digest) {
    let columns=Columns{count:3,rows:1,depth:0};
    let geometry=tower_first::Geometry{a:columns,h:columns,rounds:0};
    let mut wire=b"HLB6BF01".to_vec();wire.extend_from_slice(&[4;32]);ext(&mut wire,1,2);
    for _ in 0..3 { wire.extend_from_slice(&0u64.to_le_bytes()); }
    wire.extend_from_slice(&payload(7,8));wire.extend_from_slice(&payload(9,10));
    (geometry,wire,root(7,8,1),root(9,10,3))
}
fn first_decode(g:&tower_first::Geometry,wire:&[u8],a:Digest,h:Digest)->Result<tower_first::First,slot_ir_eval::frontier_read::Refusal> {
    tower_first::decode(&Blake,g,Some([1;32]),Some([2;32]),Some([3;32]),Some([5;32]),a,h,wire)
}
#[test]
fn real_keyed_first_wire_keeps_all_repeated_columns() {
    let (g,wire,a,h)=first_fixture();let parsed=first_decode(&g,&wire,a,h).unwrap();
    assert_eq!(parsed.w2_root,[4;32]);assert_eq!(parsed.columns.len(),3);
    for column in parsed.columns { assert_eq!(column.position,0);assert_eq!(column.a.words,vec![Fp(7)]);
        assert_eq!(column.h.words,vec![Fp(9)]);assert_eq!(column.a.salt,[8;32]);assert_eq!(column.h.salt,[10;32]);
        assert!(column.a.path.is_empty());assert!(column.h.path.is_empty()); }
    assert!(first_decode(&g,&wire,[0;32],h).is_err());
}
#[test]
fn first_wire_refuses_every_truncated_prefix_and_extra_suffix() {
    let (g,wire,a,h)=first_fixture();
    for length in 0..wire.len() { assert!(first_decode(&g,&wire[..length],a,h).is_err(),"prefix {length}"); }
    let mut extra=wire.clone();extra.push(0);assert!(first_decode(&g,&extra,a,h).is_err());
    let mut bad=wire;bad[0]^=1;assert!(first_decode(&g,&bad,a,h).is_err());
}
#[test]
fn extent_counts_distinct_payloads_and_missing_nodes_only() {
    assert_eq!(tower_first::extent(Columns{count:3,rows:1,depth:2},&[3,0,3]).unwrap(),144);
    assert_eq!(tower_first::extent(Columns{count:4,rows:1,depth:2},&[3,0,2,1]).unwrap(),160);
    assert!(tower_first::extent(Columns{count:3,rows:1,depth:2},&[3,0,4]).is_err());
    assert!(tower_first::extent(Columns{count:2,rows:1,depth:2},&[3,0,3]).is_err());
}
#[test]
fn tower_envelope_keeps_length_and_all_three_later_records() {
    let (g,first,a,h)=first_fixture();let cols=Columns{count:1,rows:1,depth:0};
    let later=tower_wire::LaterGeometry{w2:cols,w3:cols,w4:cols,rounds2:0,rounds3:0,message_words:1,pad_words:1};
    let mut wire=b"HLB6BT01".to_vec();wire.extend_from_slice(&(first.len() as u32).to_le_bytes());wire.extend_from_slice(&first);
    for (key,value) in [(17,19),(23,29)] { wire.extend_from_slice(&[key;32]);ext(&mut wire,1,2);
        wire.extend_from_slice(&0u64.to_le_bytes());wire.extend_from_slice(&payload(value,key)); }
    wire.extend_from_slice(&[31;32]);ext(&mut wire,3,4);ext(&mut wire,5,6);ext(&mut wire,7,8);
    wire.extend_from_slice(&0u64.to_le_bytes());wire.extend_from_slice(&payload(37,41));wire.extend_from_slice(&payload(43,47));
    let decode=|bytes:&[u8]|tower_wire::decode(&Blake,&g,&later,Some([1;32]),Some([2;32]),Some([3;32]),Some([5;32]),a,h,bytes);
    let (first,tail)=decode(&wire).unwrap();assert_eq!(first.columns.len(),3);
    assert_eq!(tail.second.next_root,[17;32]);assert_eq!(tail.third.next_root,[23;32]);
    assert_eq!(tail.base.mask_root,[31;32]);assert_eq!(tail.base.columns[0].data.words,vec![Fp(37)]);
    assert_eq!(tail.base.columns[0].mask.words,vec![Fp(43)]);
    for length in 0..wire.len() { assert!(decode(&wire[..length]).is_err(),"prefix {length}"); }
    let mut extra=wire.clone();extra.push(0);assert!(decode(&extra).is_err());
    wire[8..12].copy_from_slice(&0u32.to_le_bytes());assert!(decode(&wire).is_err());
}
