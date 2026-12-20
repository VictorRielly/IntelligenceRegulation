#[test]
fn installed_source_terms_match_the_serial_source_fixture() {
    const LEGACY_WIDTH: usize = 1 << 14;
    const WIDE_WIDTH: usize = 1 << 20;
    const A_WORDS: usize = 2280 * LEGACY_WIDTH;
    const H_WORDS: usize = 2516 * LEGACY_WIDTH;
    let a_schedule = SourceSchedule::new(14, 2280, 111, 20).unwrap();
    let h_schedule = SourceSchedule::new(14, 2516, 44, 20).unwrap();
    let point = [f(2, 5), f(3, 7)];
    let mask = f(3, 13);
    let second_coefficient = f(8, 9);
    let site = |messages: usize, ordinal: usize, value: Fp2, split: bool| {
        let real_offset = messages + ordinal * 2 * LEGACY_WIDTH;
        let mut parts = vec![part(0, 2, Fp2::ONE, &point)];
        if split {
            parts.push(part(WIDE_WIDTH - 2, 2, second_coefficient, &point));
        }
        parts.push(part(real_offset, 2, mask, &point));
        parts.push(part(real_offset + LEGACY_WIDTH, 2, mask.mul(Fp2::U), &point));
        ZClaim { parts, value }
    };
    let mut a: Vec<_> = (0..111).rev().map(|i| site(A_WORDS, i, f(i as u64, 7), i == 110)).collect();
    let h: Vec<_> = (0..44).map(|i| site(H_WORDS, i, f(i as u64, 9), false)).collect();
    let mut balance = ZClaim {
        parts: vec![part(4, 2, f(5, 11), &[])],
        value: Fp2::ZERO,
    };
    let prepared = SourceClaims::new(a_schedule, h_schedule, &a, &h, &balance).unwrap();
    assert_eq!(prepared.values[0], a.iter().map(|claim| claim.value).collect::<Vec<_>>());
    assert_eq!(&prepared.values[1][..44], h.iter().map(|claim| claim.value).collect::<Vec<_>>());
    assert_eq!(prepared.values[1][44], Fp2::ZERO);
    assert_eq!(prepared.a[0].kind, crate::ClaimKind::Site(110));
    assert_eq!(prepared.a[0].terms.len(), 5);
    let first_half = &prepared.a[0].terms[1];
    let second_half = &prepared.a[0].terms[2];
    assert_eq!((first_half.row, first_half.column, first_half.log), (0, WIDE_WIDTH - 2, 1));
    assert_eq!((second_half.row, second_half.column, second_half.log), (1, 0, 1));
    assert_eq!(first_half.coefficient, second_coefficient.mul(Fp2::ONE.sub(point[0])));
    assert_eq!(second_half.coefficient, second_coefficient.mul(point[0]));
    assert_eq!(first_half.point.as_deref(), Some(&point[1..]));
    assert_eq!(second_half.point.as_deref(), Some(&point[1..]));
    for (term, (offset, coefficient)) in prepared.a[0].terms[3..].iter().zip([
        (A_WORDS + 220, mask),
        (A_WORDS + 221, mask.mul(Fp2::U)),
    ]) {
        assert_eq!((term.row, term.column, term.log), (offset / WIDE_WIDTH, offset % WIDE_WIDTH, 0));
        assert_eq!(term.coefficient, coefficient);
        assert_eq!(term.point, None);
    }
    assert_eq!(prepared.h.len(), 45);
    assert_eq!(prepared.h[44].kind, crate::ClaimKind::Sum);
    assert_eq!(prepared.h[44].terms.len(), 1);
    let sum = &prepared.h[44].terms[0];
    assert_eq!((sum.row, sum.column, sum.log, sum.coefficient), (0, 4, 2, f(5, 11)));
    assert_eq!(sum.point, None);

    let saved = a[0].clone();
    a[0] = a[1].clone();
    assert!(SourceClaims::new(a_schedule, h_schedule, &a, &h, &balance).is_err());
    a[0] = saved;
    balance.parts[0].point.push(Fp2::ZERO);
    assert!(SourceClaims::new(a_schedule, h_schedule, &a, &h, &balance).is_err());
}
