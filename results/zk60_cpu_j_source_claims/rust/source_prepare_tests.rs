use crate::accumulator::{Claim, Part};
use crate::batch_claims::{ClaimKind, ClaimLayout};
use crate::field::{Fp, Fp2};
use crate::source_prepare::{prepare_installed, split_data_part, SourceRefusal};

fn elt(x: u64) -> Fp2 {
    Fp2::new(Fp::new(x), Fp::ZERO)
}

#[test]
fn unaligned_cube_uses_msb_first_prefix_and_keeps_suffix() {
    let layout = ClaimLayout { width_log: 2, message_words: 8, eval_sites: 1, rows: 3, capacity_words: 12 };
    let part = Part { offset: 2, log_size: 2, coefficient: elt(7), point: vec![elt(2), elt(3)] };
    let terms = split_data_part(layout, &part, true).ok().expect("split");
    assert_eq!(terms.len(), 2);
    assert_eq!((terms[0].row, terms[0].column, terms[0].log), (0, 2, 1));
    assert_eq!((terms[1].row, terms[1].column, terms[1].log), (1, 0, 1));
    assert_eq!(terms[0].coefficient, elt(7).mul(Fp2::ONE.sub(elt(2))));
    assert_eq!(terms[1].coefficient, elt(7).mul(elt(2)));
    assert_eq!(terms[0].point.as_deref(), Some(&[elt(3)][..]));
    assert_eq!(terms[1].point.as_deref(), Some(&[elt(3)][..]));
}

fn site(words: usize, ordinal: usize, value: Fp2) -> Claim {
    const WIDTH: usize = 1 << 14;
    let re = words + 2 * ordinal * WIDTH;
    let mask = elt(3);
    Claim {
        parts: vec![
            Part { offset: 0, log_size: 0, coefficient: Fp2::ONE, point: vec![] },
            Part { offset: re, log_size: 0, coefficient: mask, point: vec![] },
            Part { offset: re + WIDTH, log_size: 0, coefficient: mask.mul(Fp2::U), point: vec![] },
        ],
        value,
    }
}

fn balance(value: Fp2) -> Claim {
    Claim {
        parts: vec![Part { offset: 4, log_size: 2, coefficient: elt(5), point: vec![] }],
        value,
    }
}

#[test]
fn installed_sites_keep_order_and_append_point_free_balance() {
    let a: Vec<_> = (0..111).rev().map(|i| site(37355520, i, elt(i as u64))).collect();
    let mut h: Vec<_> = (0..44).map(|i| site(41222144, i, elt(i as u64))).collect();
    h.push(balance(Fp2::ZERO));
    let (a, h) = prepare_installed(&a, &h).ok().expect("prepare source");
    assert_eq!((a.len(), h.len()), (111, 45));
    assert_eq!(a[0].kind, ClaimKind::Site(110));
    assert_eq!(a[0].value, elt(110));
    let real = &a[0].terms[1];
    let imag = &a[0].terms[2];
    assert_eq!(real.row * (1 << 20) + real.column, 37355520 + 2 * 110);
    assert_eq!(imag.row * (1 << 20) + imag.column, 37355520 + 2 * 110 + 1);
    assert_eq!(h[44].kind, ClaimKind::Sum);
    assert_eq!(h[44].terms[0].point, None);
    assert_eq!(h[44].terms[0].log, 2);
}

#[test]
fn installed_source_preparation_refuses_duplicate_and_bad_balance() {
    let mut a: Vec<_> = (0..111).map(|i| site(37355520, i, Fp2::ZERO)).collect();
    a[110] = site(37355520, 109, Fp2::ZERO);
    let mut h: Vec<_> = (0..44).map(|i| site(41222144, i, Fp2::ZERO)).collect();
    h.push(balance(Fp2::ZERO));
    assert_eq!(prepare_installed(&a, &h).err(), Some(SourceRefusal::SiteSchedule));
    a[110] = site(37355520, 110, Fp2::ZERO);
    h[44] = balance(Fp2::ONE);
    assert_eq!(prepare_installed(&a, &h).err(), Some(SourceRefusal::SiteSchedule));
}

#[test]
fn installed_source_terms_match_the_production_source_fixture() {
    const LEGACY_WIDTH: usize = 1 << 14;
    const WIDE_WIDTH: usize = 1 << 20;
    const A_WORDS: usize = 2280 * LEGACY_WIDTH;
    const H_WORDS: usize = 2516 * LEGACY_WIDTH;
    let f = |low, high| Fp2::new(Fp::new(low), Fp::new(high));
    let part = |offset, log_size, coefficient, point: &[Fp2]| Part {
        offset,
        log_size,
        coefficient,
        point: point.to_vec(),
    };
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
        Claim { parts, value }
    };
    let mut a: Vec<_> = (0..111).rev().map(|i| site(A_WORDS, i, f(i as u64, 7), i == 110)).collect();
    let mut h: Vec<_> = (0..44).map(|i| site(H_WORDS, i, f(i as u64, 9), false)).collect();
    h.push(Claim {
        parts: vec![part(4, 2, f(5, 11), &[])],
        value: Fp2::ZERO,
    });
    let (prepared_a, prepared_h) = prepare_installed(&a, &h).unwrap();
    assert_eq!(prepared_a.iter().map(|claim| claim.value).collect::<Vec<_>>(),
        a.iter().map(|claim| claim.value).collect::<Vec<_>>());
    assert_eq!(prepared_h.iter().map(|claim| claim.value).collect::<Vec<_>>(),
        h.iter().map(|claim| claim.value).collect::<Vec<_>>());
    assert_eq!(prepared_a[0].kind, ClaimKind::Site(110));
    assert_eq!(prepared_a[0].terms.len(), 5);
    let first_half = &prepared_a[0].terms[1];
    let second_half = &prepared_a[0].terms[2];
    assert_eq!((first_half.row, first_half.column, first_half.log), (0, WIDE_WIDTH - 2, 1));
    assert_eq!((second_half.row, second_half.column, second_half.log), (1, 0, 1));
    assert_eq!(first_half.coefficient, second_coefficient.mul(Fp2::ONE.sub(point[0])));
    assert_eq!(second_half.coefficient, second_coefficient.mul(point[0]));
    assert_eq!(first_half.point.as_deref(), Some(&point[1..]));
    assert_eq!(second_half.point.as_deref(), Some(&point[1..]));
    for (term, (offset, coefficient)) in prepared_a[0].terms[3..].iter().zip([
        (A_WORDS + 220, mask),
        (A_WORDS + 221, mask.mul(Fp2::U)),
    ]) {
        assert_eq!((term.row, term.column, term.log), (offset / WIDE_WIDTH, offset % WIDE_WIDTH, 0));
        assert_eq!(term.coefficient, coefficient);
        assert_eq!(term.point, None);
    }
    assert_eq!(prepared_h.len(), 45);
    assert_eq!(prepared_h[44].kind, ClaimKind::Sum);
    assert_eq!(prepared_h[44].terms.len(), 1);
    let sum = &prepared_h[44].terms[0];
    assert_eq!((sum.row, sum.column, sum.log, sum.coefficient), (0, 4, 2, f(5, 11)));
    assert_eq!(sum.point, None);

    let saved = std::mem::replace(&mut a[0], site(A_WORDS, 109, f(109, 7), false));
    assert!(prepare_installed(&a, &h).is_err());
    a[0] = saved;
    h[44].parts[0].point.push(Fp2::ZERO);
    assert!(prepare_installed(&a, &h).is_err());
}
