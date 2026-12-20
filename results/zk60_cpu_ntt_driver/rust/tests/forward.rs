use cpu_ntt_driver::{proposed_forward, Fp};

fn words(row: Vec<Fp>) -> Vec<u64> {
    row.into_iter().map(|x| x.0).collect()
}

#[test]
fn four_points_and_singleton() {
    let source = [Fp(1), Fp(2), Fp(3), Fp(4)];
    assert_eq!(
        words(proposed_forward(&source, 2, 2)),
        [10, 18446181119461163007, 18446744069414584319, 562949953421310],
    );
    assert_eq!(words(proposed_forward(&[Fp(5)], 0, 0)), [5]);
}

#[test]
fn eight_points_from_a_larger_table() {
    let source = [Fp(1), Fp(2), Fp(3), Fp(4), Fp(5), Fp(6), Fp(7), Fp(8)];
    assert_eq!(
        words(proposed_forward(&source, 3, 4)),
        [
            36,
            18445622567621360637,
            18445618169507741693,
            1130298020461564,
            18446744069414584317,
            18445613771394122749,
            1125899906842620,
            1121501793223676,
        ],
    );
}
