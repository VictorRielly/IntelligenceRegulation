use std::cell::RefCell;
use slot_ir_eval::field::{Fp,Fp2};
use slot_ir_eval::StepHash;
use slot_ir_eval::mask_columns::{self,Column,Refusal};

type Digest = [u8;32];
#[derive(Default)]
struct Recorder(RefCell<Vec<(Option<Digest>,Vec<u8>)>>);
impl StepHash for Recorder {
    fn digest(&self,key:Option<Digest>,bytes:&[u8])->Digest {
        self.0.borrow_mut().push((key,bytes.to_vec()));
        [9;32]
    }
}
fn column(j:usize)->Column { (j,vec![Fp::ZERO;50],[5;32],vec![[0;32];12]) }
fn run(hash:&Recorder,root:Digest,columns:&[Column],indices:&[usize],q:&[Fp2],prox:&[Fp2])->Option<Refusal> {
    mask_columns::check(hash,Some([3;32]),Some([4;32]),root,
        &vec![vec![Fp2::ZERO;512];23],q,prox,&vec![Fp2::ZERO;48],columns,indices)
}

#[test]
fn repeated_positions_and_exact_hash_layout() {
    let hash=Recorder::default();
    assert_eq!(run(&hash,[9;32],&[column(7),column(7),column(4095)],&[7,7,4095],&[],&[]),None);
    let calls=hash.0.borrow();
    assert_eq!(calls.len(),39);
    for start in [0,13,26] {
        assert_eq!(calls[start].0,Some([3;32]));
        assert_eq!(calls[start].1.len(),432);
        assert_eq!(&calls[start].1[..32],&[5;32]);
        assert_eq!(&calls[start].1[32..],&[0;400]);
        for offset in 1..13 {
            assert_eq!(calls[start+offset].0,Some([4;32]));
            assert_eq!(calls[start+offset].1.len(),64);
        }
    }
}

#[test]
fn preserves_first_refusal_and_column_order() {
    let hash=Recorder::default();
    let mut short=column(7);short.1.pop();short.3.pop();
    assert_eq!(run(&hash,[8;32],&[short.clone()],&[8],&[Fp2::ONE],&[Fp2::ONE]),Some(Refusal::Index(7)));
    assert_eq!(run(&hash,[8;32],&[short],&[7],&[Fp2::ONE],&[Fp2::ONE]),Some(Refusal::Length(7)));
    let mut bad_path=column(7);bad_path.3.pop();
    assert_eq!(run(&hash,[8;32],&[bad_path],&[7],&[Fp2::ONE],&[Fp2::ONE]),Some(Refusal::PathLength(7)));
    assert!(hash.0.borrow().is_empty());
    assert_eq!(run(&hash,[8;32],&[column(7)],&[7],&[Fp2::ONE],&[Fp2::ONE]),Some(Refusal::Merkle(7)));
    assert_eq!(run(&hash,[9;32],&[column(7)],&[7],&[Fp2::ONE],&[Fp2::ONE]),Some(Refusal::Product(7)));
    assert_eq!(run(&hash,[9;32],&[column(7)],&[7],&[],&[Fp2::ONE]),Some(Refusal::Proximity(7)));
    let mut second=column(11);second.1.pop();
    assert_eq!(run(&hash,[9;32],&[column(7),second,column(12)],&[7,11,99],&[],&[]),Some(Refusal::Length(11)));
    assert_eq!(run(&hash,[9;32],&[],&[7],&[],&[]),None);
}
