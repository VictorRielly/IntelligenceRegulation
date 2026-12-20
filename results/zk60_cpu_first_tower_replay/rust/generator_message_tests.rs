use crate::field::{Fp, Fp2};
use crate::generator_message::{scale_message, scatter_weights, Refusal};

fn fp2(real: u64, imaginary: u64) -> Fp2 {
    Fp2::new(Fp(real), Fp(imaginary))
}

#[test]
fn repeated_samples_contribute_to_both_dense_lanes() {
    let pairs = [
        (3, fp2(2, 3), fp2(40, 50)),
        (0, fp2(8, 9), fp2(60, 70)),
        (3, fp2(4, 5), fp2(80, 90)),
    ];
    let dense = scatter_weights(&pairs, 4).expect("in-domain scatter");
    assert_eq!(dense.real, vec![Fp(8), Fp(0), Fp(0), Fp(6)]);
    assert_eq!(dense.imaginary, vec![Fp(9), Fp(0), Fp(0), Fp(8)]);
    assert!(matches!(
        scatter_weights(&[(4, fp2(1, 2), fp2(3, 4))], 4),
        Err(Refusal::Geometry)
    ));
}

#[test]
fn scaling_starts_at_one_and_uses_one_power_per_natural_ordered_column() {
    let real = [Fp(1), Fp(2), Fp(3), Fp(4)];
    let imaginary = [Fp(4), Fp(3), Fp(2), Fp(1)];
    let message = scale_message(&real, &imaginary, 3, Fp(7)).expect("matching lanes");
    assert_eq!(message, vec![fp2(1, 4), fp2(14, 21), fp2(147, 98)]);
    assert!(matches!(scale_message(&real, &imaginary[..3], 3, Fp(7)), Err(Refusal::Geometry)));
}
