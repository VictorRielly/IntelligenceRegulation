use slot_ir_eval::base_arith::{canonical, dot, generator_at, horner, point, Refusal};
use slot_ir_eval::field::{Fp, Fp2, P};

fn value(real: u64, imaginary: u64) -> Fp2 { Fp2::new(Fp(real), Fp(imaginary)) }

#[test]
fn dot_preserves_zip_length_and_extension_product() {
    assert_eq!(dot(&[value(1, 2), value(3, 4)], &[value(5, 6)]), value(89, 16));
    assert_eq!(dot(&[], &[value(5, 6)]), Fp2::ZERO);
}

#[test]
fn horner_uses_coefficient_order() {
    let words = [value(1, 2), value(3, 4), value(5, 6)];
    assert_eq!(horner(&words, Fp(7)), value(267, 324));
    assert_ne!(horner(&words, Fp(7)), horner(&[words[2], words[1], words[0]], Fp(7)));
    assert_eq!(horner(&[], Fp(7)), Fp2::ZERO);
}

#[test]
fn generator_response_includes_the_pad_vanishing_factor() {
    assert_eq!(point(1, 1), Fp(P - 7));
    assert_eq!(point(3, 0), Fp(7));
    assert_eq!(generator_at(&[value(1, 2), value(3, 4)], &[value(5, 6)], 3, 0), Ok(value(262, 318)));
}

#[test]
fn generator_geometry_and_canonicality_refuse_in_order() {
    let message = [value(1, 2), value(3, 4)];
    let pads = [value(5, 6)];
    assert_eq!(generator_at(&[], &pads, 3, 0), Err(Refusal::Geometry));
    assert_eq!(generator_at(&message, &[], 3, 0), Err(Refusal::Geometry));
    assert_eq!(generator_at(&[value(1, 0); 3], &pads, 3, 0), Err(Refusal::Geometry));
    assert_eq!(generator_at(&message, &pads, 2, 0), Err(Refusal::Geometry));
    assert_eq!(generator_at(&message, &pads, 3, 8), Err(Refusal::Geometry));
    assert_eq!(generator_at(&message, &pads, 33, 0), Err(Refusal::Geometry));
    assert_eq!(generator_at(&message, &pads, u32::MAX, 0), Err(Refusal::Geometry));
    assert_eq!(generator_at(&[value(P, 0), value(3, 4)], &pads, 3, 0), Err(Refusal::NonCanonical));
    assert!(!canonical(&[value(1, P)]));
}
