use std::cell::RefCell;
use slot_ir_eval::{Digest, StepHash, Transcript, field::{Fp,Fp2},
    mask_columns::Column, mask_field::{self, Refusal}, mask_prefix};

#[derive(Default)]
struct RecordingHash(RefCell<Vec<(Option<Digest>,Vec<u8>)>>);
impl StepHash for RecordingHash {
    fn digest(&self,key:Option<Digest>,bytes:&[u8])->Digest {
        self.0.borrow_mut().push((key,bytes.to_vec()));
        [0;32]
    }
}
fn transcript()->Transcript { Transcript {state:[7;32],counter:17,key:Some([9;32])} }
fn columns()->Vec<Column> { vec![(0,vec![Fp::ZERO;50],[5;32],vec![[0;32];12]);256] }

#[test]
fn whole_mask_checks_every_repeated_column_and_keeps_prefix_transcript() {
    let hash=RecordingHash::default();
    let mut tr=transcript();
    let zero=vec![Fp2::ZERO;1024];
    assert_eq!(mask_field::verify(&mut tr,&hash,None,Some([4;32]),[0;32],
        &[(1,2);23],&[],&zero,&zero,&columns()),Ok(()));
    assert_eq!(tr.counter,130);
    assert_eq!(tr.state,[0;32]);
    assert_eq!(tr.key,Some([9;32]));
    let calls=hash.0.borrow();
    assert_eq!(calls.len(),115+256*13);
    assert!(calls[..115].iter().all(|(key,_)| *key==Some([9;32])));
    for i in 0..256 {
        let start=115+13*i;
        assert_eq!(calls[start].0,None);
        assert_eq!(&calls[start].1[..32],&[5;32]);
        assert_eq!(calls[start].1.len(),432);
        assert!(calls[start+1..start+13].iter().all(|(key,bytes)| *key==Some([4;32]) && bytes.len()==64));
    }
}

#[test]
fn whole_mask_retains_prefix_and_column_refusals() {
    let zero=vec![Fp2::ZERO;1024];
    let hash=RecordingHash::default();
    let mut tr=transcript();
    assert_eq!(mask_field::verify(&mut tr,&hash,None,None,[0;32],&[(1,2);23],&[],&[],&[],&[]),
        Err(Refusal::Prefix(mask_prefix::Refusal::QLength)));
    assert_eq!(tr.counter,18);
    assert_eq!(hash.0.borrow().len(),1);
    let hash=RecordingHash::default();
    let mut tr=transcript();
    let mut cs=columns(); cs[1].3.pop();
    assert_eq!(mask_field::verify(&mut tr,&hash,None,None,[0;32],&[(1,2);23],&[],&zero,&zero,&cs),
        Err(Refusal::Column(slot_ir_eval::mask_columns::Refusal::PathLength(0))));
    assert_eq!(tr.counter,130);
    assert_eq!(hash.0.borrow().len(),115+13);
}
