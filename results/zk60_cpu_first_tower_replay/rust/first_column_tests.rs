use crate::field::{Fp, Fp2, P};
use crate::first_column::{fold_authenticated, Refusal};

fn real(value: u64) -> Fp2 {
    Fp2::new(Fp(value), Fp(0))
}

#[test]
fn authenticated_a_rows_precede_h_rows_under_msb_first_weights() {
    let a = [Fp(5), Fp(11)];
    let h = [Fp(17)];
    let mask = Fp2::new(Fp(19), Fp(23));
    let point = [real(2), real(3)];
    let target = fold_authenticated(8, &a, &h, mask, &point, 2, 1, 2)
        .unwrap_or_else(|error| panic!("unexpected source fold refusal: {error:?}"));

    // Indices 00, 01 and 10 have weights 2, -3 and -4, respectively.
    assert_eq!(target.folded_source, real(P - 91));
    assert_eq!(target.mask, mask);
    assert_eq!(target.at, 8);
    assert!(matches!(
        fold_authenticated(8, &a, &h, mask, &point, 1, 2, 2),
        Err(Refusal::Geometry)
    ));
}
