use slot_ir_eval::field::{Fp, Fp2};
use slot_ir_eval::mask_direct::*;

#[test]
fn powers_and_truncated_dot() {
    assert_eq!(pow_list(Fp(3), 5), vec![Fp(1), Fp(3), Fp(9), Fp(27), Fp(81)]);
    assert_eq!(pow_list(Fp(0), 3), vec![Fp(1), Fp(0), Fp(0)]);
    assert_eq!(pow_list(Fp(3), 0), vec![]);
    let a = [Fp2 {c0:Fp(2),c1:Fp(5)}, Fp2 {c0:Fp(7),c1:Fp(11)}];
    assert_eq!(dot_b(&a, &[Fp(3)]), Fp2 {c0:Fp(6),c1:Fp(15)});
    assert_eq!(dot_b(&a, &[Fp(3), Fp(4), Fp(999)]), Fp2 {c0:Fp(34),c1:Fp(59)});
    assert_eq!(dot_b(&[], &[Fp(3)]), Fp2::ZERO);
}

#[test]
fn batch_matches_model_zero_behavior() {
    assert_eq!(inv_total(Fp::ZERO), Fp::ZERO);
    assert_eq!(batch_inv(&[]), vec![]);
    assert_eq!(batch_inv(&[Fp(2),Fp(0),Fp(7)]), vec![Fp(0);3]);
    let a = [Fp(2),Fp(3),Fp(7),Fp(2)];
    let inverse = batch_inv(&a);
    for i in 0..a.len() { assert_eq!(inverse[i], a[i].inv()); }
    assert_eq!(reverse_suffix(&[Fp(2),Fp(3),Fp(5)]),
        (Fp(30),vec![Fp(1),Fp(5),Fp(15)]));
    assert_eq!(mul_pair(&[Fp(2),Fp(3)], &[Fp(5)]), vec![Fp(10)]);
}
