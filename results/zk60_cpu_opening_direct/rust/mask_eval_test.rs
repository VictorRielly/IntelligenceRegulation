use slot_ir_eval::field::{Fp, Fp2};
use slot_ir_eval::mask_direct::pow_list;
use slot_ir_eval::mask_eval::*;

fn polynomial(x: Fp) -> Fp2 {
    Fp2 {
        c0: Fp(2).add(Fp(3).mul(x)).add(Fp(4).mul(x.mul(x))),
        c1: Fp(5).add(Fp(2).mul(x.mul(x).mul(x))),
    }
}

#[test]
fn complete_point_evaluation_of_known_polynomials() {
    let powers = pow_list(Fp::two_adic_root(9), 512);
    let weights = vec![powers.iter().map(|x| polynomial(*x)).collect(), vec![Fp2::ONE;512]];
    let mut q = vec![Fp2::ZERO;1024];
    q[0] = Fp2 {c0:Fp(11),c1:Fp(13)};
    q[3] = Fp2 {c0:Fp(17),c1:Fp(19)};
    let mut prox = vec![Fp2::ZERO;1024];
    prox[0] = Fp2 {c0:Fp(23),c1:Fp(29)};
    prox[1] = Fp2 {c0:Fp(31),c1:Fp(37)};
    let x = Fp(7);
    let (w, actual_q, actual_prox) = m_enc(&powers,&weights,&q,&prox,x);
    assert_eq!(w,vec![polynomial(x),Fp2::ONE]);
    assert_eq!(actual_q,q[0].add(q[3].mul_base(Fp(343))));
    assert_eq!(actual_prox,prox[0].add(prox[1].mul_base(x)));
}

#[test]
fn model_defined_zero_difference_has_no_refusal() {
    let powers = pow_list(Fp::two_adic_root(9),512);
    let weights = vec![vec![Fp2::ONE;512]];
    let (w, q, prox) = m_enc(&powers,&weights,&[Fp2::ONE],&[],Fp::ONE);
    assert_eq!(w,vec![Fp2::ZERO]);
    assert_eq!(q,Fp2::ONE);
    assert_eq!(prox,Fp2::ZERO);
    assert_eq!(bary_weights(&powers,Fp::ONE),vec![Fp::ZERO;512]);
}
