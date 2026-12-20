use slot_ir_eval::{accumulator::Functional, field::Fp2, mask_weights::combined};

fn word(n: u64) -> Fp2 { Fp2::from_u64(n) }

#[test]
fn repeated_rows_and_ordered_functionals() {
    let specs = [(1, 2), (2, 2)];
    let fs = [
        Functional { weights: vec![(0, vec![word(1), word(2), word(3), word(4)]), (0, vec![word(3), word(5), word(7), word(11)]), (1, vec![word(5); 6])], value: word(7) },
        Functional { weights: vec![(1, vec![word(11); 6])], value: word(13) },
        Functional { weights: vec![], value: word(17) },
    ];
    let (rows, value) = combined(&specs, &fs, word(2));
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().all(|r| r.len() == 512));
    assert_eq!(&rows[0][..4], &[word(8), word(14), word(20), word(30)]);
    assert_eq!(&rows[1][..6], &[word(54); 6]);
    assert!(rows[0][4..].iter().chain(rows[1][6..].iter()).all(|x| *x == Fp2::ZERO));
    assert_eq!(value, word(202));
    assert_ne!(value, word(101));
}

#[test]
fn empty_functionals_and_zero_theta() {
    assert_eq!(combined(&[], &[], word(2)), (vec![], Fp2::ZERO));
    let fs = [Functional { weights: vec![(0, vec![word(9); 4])], value: word(4) }];
    assert_eq!(combined(&[(1, 2)], &fs, Fp2::ZERO), (vec![vec![Fp2::ZERO; 512]], Fp2::ZERO));
}

#[test]
#[should_panic]
fn original_weight_length_assertion() {
    let fs = [Functional { weights: vec![(0, vec![word(1); 3])], value: word(1) }];
    combined(&[(1, 2)], &fs, word(2));
}
