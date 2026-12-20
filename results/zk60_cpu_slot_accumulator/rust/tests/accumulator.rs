use slot_ir_eval::accumulator::{
    apply_slot, Accumulator, Claim, Commitment, Coordinate, Functional, Kind, Part, PrivateTable,
    Schedule, SlotShape,
};
use slot_ir_eval::field::Fp2;

fn w(value: u64) -> Fp2 {
    Fp2::from_u64(value)
}

fn schedule() -> Schedule {
    Schedule {
        shape: vec![
            SlotShape { main: 1, extension: 1, degree: 1 },
            SlotShape { main: 1, extension: 2, degree: 2 },
        ],
        log_columns: 3,
        endpoint_log: 2,
    }
}

#[test]
fn standalone_appends_data_parts_and_mask_rows_in_terminal_order() {
    let mut acc = Accumulator::default();
    let first = PrivateTable {
        commitment: Commitment::A,
        slices: vec![(13, w(3))],
        log_size: 1,
        point: vec![Coordinate::Challenge(0)],
        mask_row: 4,
        extension_round: 0,
    };
    let second = PrivateTable {
        commitment: Commitment::A,
        slices: vec![(16, Fp2::ONE), (24, Fp2::U)],
        log_size: 2,
        point: vec![Coordinate::Complement(0), Coordinate::Fixed(w(19))],
        mask_row: 6,
        extension_round: 1,
    };
    apply_slot(&mut acc, &schedule(), 1, Kind::Standalone, &[first, second], &[], w(7), w(9),
        &[w(11), w(2), w(3)], &[w(17), w(23)], w(29));
    let masked = w(4).neg();
    let point = vec![w(10).neg(), w(19)];
    let part = |offset, log_size, coefficient, point| Part { offset, log_size, coefficient, point };
    assert_eq!(acc.claims.a, vec![
        Claim { parts: vec![
            part(13, 1, w(6), vec![w(11)]),
            part(37, 1, masked, vec![w(11)]),
            part(45, 1, masked.mul(Fp2::U), vec![w(11)]),
        ], value: w(17) },
        Claim { parts: vec![
            part(16, 2, w(2), point.clone()),
            part(24, 2, w(2).mul(Fp2::U), point.clone()),
            part(48, 2, w(3), point.clone()),
            part(56, 2, w(3).mul(Fp2::U), point),
        ], value: w(23) },
    ]);
    assert!(acc.claims.h.is_empty() && acc.claims.input.is_empty() && acc.claims.output.is_empty());
    assert_eq!(acc.functionals, vec![
        Functional { weights: vec![(1, vec![w(56), w(7), w(28), w(28), w(28), w(28), w(28), w(28)])], value: w(9) },
        Functional { weights: vec![(1, vec![w(1), w(66), w(11), w(121), w(2), w(4), w(3), w(9)])], value: w(29) },
    ]);
    assert!(acc.host_functionals.is_empty());
    assert_eq!(acc.challenges, vec![w(7)]);
    assert_eq!(acc.scalars, vec![w(9)]);
}

#[test]
fn host_uses_the_previous_challenge_and_keeps_its_functional_separate() {
    let mut acc = Accumulator { challenges: vec![w(5)], scalars: vec![w(4)], ..Accumulator::default() };
    apply_slot(&mut acc, &schedule(), 1, Kind::Host, &[], &[(0, w(3))], w(7), w(9),
        &[w(11), w(2), w(3)], &[], w(29));
    assert_eq!(acc.host_functionals, vec![Functional {
        weights: vec![
            (1, vec![w(56), w(7), w(28), w(28), w(28), w(28), w(28), w(28)]),
            (0, vec![w(60).neg(), w(15).neg(), w(30).neg(), w(30).neg()]),
        ],
        value: w(9),
    }]);
    assert_eq!(acc.functionals, vec![Functional {
        weights: vec![(1, vec![w(1), w(66), w(11), w(121), w(2), w(4), w(3), w(9)])],
        value: w(29),
    }]);
    assert_eq!(acc.challenges, vec![w(5), w(7)]);
    assert_eq!(acc.scalars, vec![w(4), w(9)]);
}

#[test]
fn private_slot_has_one_evaluation_functional_and_no_sum_functional() {
    let mut acc = Accumulator::default();
    apply_slot(&mut acc, &schedule(), 0, Kind::Private, &[], &[], w(7), w(9), &[w(2), w(3)], &[], w(29));
    assert_eq!(acc.functionals, vec![Functional {
        weights: vec![(0, vec![w(1), w(6), w(2), w(3)])],
        value: w(29),
    }]);
    assert!(acc.host_functionals.is_empty());
}
