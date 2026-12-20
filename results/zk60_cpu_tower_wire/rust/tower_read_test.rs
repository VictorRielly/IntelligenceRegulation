use slot_ir_eval::{field::{Fp, Fp2, P}, tower_read::*};
use slot_ir_eval::frontier_read::Refusal;

fn ext(out: &mut Vec<u8>, a: u64, b: u64) {
    out.extend_from_slice(&a.to_le_bytes()); out.extend_from_slice(&b.to_le_bytes());
}
fn body(out: &mut Vec<u8>, word: u64, salt: u8, depth: usize) {
    out.extend_from_slice(&word.to_le_bytes()); out.extend_from_slice(&[salt; 32]);
    for i in 0..depth { out.extend_from_slice(&[i as u8 + salt; 32]); }
}

#[test]
fn canonical_words_and_extension_order() {
    for n in [0,1,P-1] {
        let mut bytes=n.to_le_bytes().to_vec(); bytes.push(17);
        let (word, rest)=WordReader.read(&bytes).unwrap();
        assert_eq!(word,Fp(n)); assert_eq!(rest,&[17]);
    }
    assert!(matches!(WordReader.read(&P.to_le_bytes()),Err(Refusal::Noncanonical)));
    assert!(matches!(WordReader.read(&[0;7]),Err(Refusal::Truncated)));
    let mut wire=vec![]; ext(&mut wire,3,5); wire.push(9);
    let (value,rest)=ExtReader.read(&wire).unwrap();
    assert_eq!(value,Fp2::new(Fp(3),Fp(5))); assert_eq!(rest,&[9]);
}

#[test]
fn many_preserves_order_and_refuses_later_bad_word() {
    let mut wire=vec![]; for n in [7u64,7,2] { wire.extend_from_slice(&n.to_le_bytes()); }
    wire.push(11);
    let (values,rest)=many(&WordReader,&wire,3).unwrap();
    assert_eq!(values,vec![Fp(7),Fp(7),Fp(2)]); assert_eq!(rest,&[11]);
    let (empty,rest)=many(&WordReader,&wire,0).unwrap();
    assert!(empty.is_empty()); assert_eq!(rest,wire);
    wire[16..24].copy_from_slice(&P.to_le_bytes());
    assert!(matches!(many(&WordReader,&wire,3),Err(Refusal::Noncanonical)));
}

#[test]
fn fold_keeps_mask_and_both_round_coordinates() {
    let mut wire=vec![]; for (a,b) in [(1,2),(3,4),(5,6),(7,8),(9,10)] { ext(&mut wire,a,b); }
    wire.push(19);
    let (got,rest)=fold(&wire,2).unwrap();
    assert_eq!(got.mask_sum,Fp2::new(Fp(1),Fp(2)));
    assert_eq!(got.rounds,vec![(Fp2::new(Fp(3),Fp(4)),Fp2::new(Fp(5),Fp(6))),
                              (Fp2::new(Fp(7),Fp(8)),Fp2::new(Fp(9),Fp(10)))]);
    assert_eq!(rest,&[19]);
    for length in 0..80 { assert!(fold(&wire[..length],2).is_err()); }
}

#[test]
fn later_reads_repeated_positions_and_exact_paths() {
    let shape=Columns { count:2,rows:1,depth:2 };
    let mut wire=vec![6;32]; ext(&mut wire,1,2);
    for (word,salt) in [(17,8),(29,10)] {
        wire.extend_from_slice(&3u64.to_le_bytes()); body(&mut wire,word,salt,2);
    }
    wire.push(33);
    let (got,rest)=later(&wire,shape,0).unwrap();
    assert_eq!(got.next_root,[6;32]); assert_eq!(got.columns.len(),2);
    assert_eq!(got.columns[0].position,3); assert_eq!(got.columns[1].position,3);
    assert_eq!(got.columns[1].column.words,vec![Fp(29)]);
    assert_eq!(got.columns[1].column.salt,[10;32]);
    assert_eq!(got.columns[1].column.path,vec![[10;32],[11;32]]);
    assert_eq!(rest,&[33]);
    wire[48..56].copy_from_slice(&4u64.to_le_bytes());
    assert!(matches!(later(&wire,shape,0),Err(Refusal::Position)));
}

#[test]
fn base_has_separate_message_pads_data_and_mask() {
    let shape=Columns { count:1,rows:1,depth:1 };
    let mut wire=vec![12;32];
    for (a,b) in [(1,2),(3,4),(5,6),(7,8)] { ext(&mut wire,a,b); }
    wire.extend_from_slice(&1u64.to_le_bytes());
    body(&mut wire,11,21,1); body(&mut wire,13,23,1); wire.push(99);
    let (got,rest)=base(&wire,shape,2,1).unwrap();
    assert_eq!(got.mask_root,[12;32]); assert_eq!(got.mask_target,Fp2::new(Fp(1),Fp(2)));
    assert_eq!(got.message,vec![Fp2::new(Fp(3),Fp(4)),Fp2::new(Fp(5),Fp(6))]);
    assert_eq!(got.pads,vec![Fp2::new(Fp(7),Fp(8))]);
    assert_eq!(got.columns[0].data.words,vec![Fp(11)]);
    assert_eq!(got.columns[0].mask.words,vec![Fp(13)]);
    assert_eq!(got.columns[0].data.salt,[21;32]);
    assert_eq!(got.columns[0].mask.salt,[23;32]); assert_eq!(rest,&[99]);
    for length in 0..wire.len()-1 { assert!(base(&wire[..length],shape,2,1).is_err()); }
}

#[test]
fn u32_length_is_little_endian_and_keeps_suffix() {
    let bytes=[1,2,3,4,9];
    assert_eq!(u32_length(&bytes).unwrap(),(0x04030201,&bytes[4..]));
    assert!(u32_length(&bytes[..3]).is_err());
}
