use super::*;

fn f(x: u64, y: u64) -> Fp2 {
    Fp2 {
        c0: Fp::new(x),
        c1: Fp::new(y),
    }
}

fn expand(point: &[Fp2]) -> Vec<Fp2> {
    let mut weights = vec![Fp2::ONE];
    for &x in point {
        weights = weights
            .into_iter()
            .flat_map(|v| [v.mul(Fp2::ONE.sub(x)), v.mul(x)])
            .collect();
    }
    weights
}

fn contract(mut values: Vec<Fp2>, point: &[Fp2]) -> Fp2 {
    for &x in point {
        let k = values.len() / 2;
        for i in 0..k {
            values[i] = values[i].mul(Fp2::ONE.sub(x)).add(values[k + i].mul(x));
        }
        values.truncate(k);
    }
    assert_eq!(values.len(), 1);
    values[0]
}

fn independent_coefficients(parts: &[LogicalPart], capacity: usize) -> Vec<Fp2> {
    let mut dense = vec![Fp2::ZERO; capacity];
    for p in parts {
        let weights = p
            .point
            .map_or_else(|| vec![Fp2::ONE; 1usize << p.log], expand);
        for (i, w) in weights.into_iter().enumerate() {
            dense[p.offset + i] = dense[p.offset + i].add(p.coefficient.mul(w));
        }
    }
    dense
}

#[test]
fn exhaustive_small_geometry_matches_flat_claim_and_dense_mle() {
    let mut comparisons = 0;
    for width_log in 1..=5 {
        for log in 0..=5 {
            let point: Vec<_> = (0..log).map(|i| f(5 + i, 11 - i)).collect();
            for offset in 0..=(51 - (1 << log)) {
                let layout = Layout::new(width_log, 51, 0).unwrap();
                let words: Vec<_> = (0..layout.capacity_words())
                    .map(|i| Fp::new((i as u64 + 3) * 113))
                    .collect();
                let columns: Vec<_> = (0..width_log)
                    .map(|i| f(1 + i as u64, 2 + i as u64))
                    .collect();
                let rows: Vec<_> = (0..layout.rows().next_power_of_two().trailing_zeros())
                    .map(|i| f(10 + i as u64, 6 + i as u64))
                    .collect();
                for selector in [Some(point.as_slice()), None] {
                    let logical = LogicalPart {
                        offset,
                        log: log as u32,
                        coefficient: f(17, 13),
                        point: selector,
                    };
                    let compiled = layout.data_claim(&[logical], selector.is_some()).unwrap();
                    let mut dense = independent_coefficients(&[logical], layout.capacity_words());
                    let expected = dense
                        .iter()
                        .zip(&words)
                        .fold(Fp2::ZERO, |r, (a, x)| r.add(a.mul_base(*x)));
                    assert_eq!(compiled.evaluate(&words), Ok(expected));
                    dense.resize(
                        layout.rows().next_power_of_two() * (1 << width_log),
                        Fp2::ZERO,
                    );
                    let full_point: Vec<_> = rows.iter().chain(&columns).copied().collect();
                    let expected_mle = contract(dense, &full_point);
                    assert_eq!(compiled.coefficient_at(&rows, &columns), Ok(expected_mle));
                    assert!(compiled
                        .terms
                        .iter()
                        .all(|t| (t.column % (1 << t.log)) == 0));
                    comparisons += 1;
                }
            }
        }
    }
    assert_eq!(comparisons, 2490);
}

#[test]
fn h_re_im_and_compact_mask_terms_have_distinct_column_keys() {
    let layout = Layout::new(4, 33, 1).unwrap();
    let point = [f(5, 9), f(15, 16), f(2, 4)];
    let data = [
        LogicalPart {
            offset: 2,
            log: 3,
            coefficient: f(9, 2),
            point: Some(&point),
        },
        LogicalPart {
            offset: 13,
            log: 3,
            coefficient: f(9, 2).mul(Fp2::U),
            point: Some(&point),
        },
    ];
    let mask = f(31, 32);
    let claims = layout
        .eval_claims(&[EvalSite {
            ordinal: 0,
            parts: &data,
            mask_coefficient: mask,
        }])
        .unwrap();
    let claim = &claims[0];
    let mut dense_parts = data.to_vec();
    for (i, coefficient) in [mask, mask.mul(Fp2::U)].into_iter().enumerate() {
        dense_parts.push(LogicalPart {
            offset: 33 + i,
            log: 0,
            coefficient,
            point: None,
        });
    }
    let mut dense = independent_coefficients(&dense_parts, layout.capacity_words());
    dense.resize(64, Fp2::ZERO);
    let rows = [f(25, 8), f(6, 3)];
    let cols = [f(12, 4), f(2, 7), f(3, 3), f(4, 5)];
    let point: Vec<_> = rows.iter().chain(&cols).copied().collect();
    assert_eq!(
        claim.coefficient_at(&rows, &cols),
        Ok(contract(dense, &point))
    );
    assert!(claim.terms() > 3);
}

#[test]
fn independent_scalar_pairs_can_transport_each_masked_terminal() {
    let layout = Layout::new(3, 11, 3).unwrap();
    let t = [f(8, 1), f(2, 9)];
    let data = [LogicalPart {
        offset: 6,
        log: 2,
        coefficient: f(4, 2),
        point: Some(&t),
    }];
    let sites = [2, 0, 1].map(|ordinal| EvalSite {
        ordinal,
        parts: &data,
        mask_coefficient: f(3 + ordinal as u64, 9),
    });
    let claims = layout.eval_claims(&sites).unwrap();
    let mut left: Vec<_> = (0..layout.capacity_words())
        .map(|i| Fp::new(i as u64 + 13))
        .collect();
    let initial = left.clone();
    let before: Vec<_> = claims.iter().map(|c| c.evaluate(&left).unwrap()).collect();
    left[7] = left[7].add(Fp::ONE);
    for (i, site) in sites.iter().enumerate() {
        let delta = before[i]
            .sub(claims[i].evaluate(&left).unwrap())
            .mul(site.mask_coefficient.inv());
        let [r, s] = layout.mask_pair(site.ordinal).unwrap();
        left[r] = left[r].add(delta.c0);
        left[s] = left[s].add(delta.c1);
        assert_eq!(claims[i].evaluate(&left).unwrap(), before[i]);
    }
    assert_ne!(left, initial);
    assert_eq!(
        claims
            .iter()
            .map(|c| c.evaluate(&left).unwrap())
            .collect::<Vec<_>>(),
        before
    );
    let [r, _] = layout.mask_pair(0).unwrap();
    left[r] = left[r].add(Fp::ONE);
    assert_eq!(claims[0].evaluate(&left).unwrap(), before[0]);
    assert_ne!(claims[1].evaluate(&left).unwrap(), before[1]);
    assert_eq!(claims[2].evaluate(&left).unwrap(), before[2]);
}

#[test]
fn pairless_h_balance_keeps_all_ones_and_excludes_site_masks() {
    let layout = Layout::new(2, 13, 2).unwrap();
    let data = [
        LogicalPart {
            offset: 0,
            log: 2,
            coefficient: Fp2::ONE,
            point: None,
        },
        LogicalPart {
            offset: 5,
            log: 2,
            coefficient: Fp2::ONE.neg(),
            point: None,
        },
        LogicalPart {
            offset: 11,
            log: 1,
            coefficient: Fp2::U,
            point: None,
        },
    ];
    let claim = layout.data_claim(&data, false).unwrap();
    let mut words = vec![Fp::new(19); layout.capacity_words()];
    words[11] = Fp::new(7);
    words[12] = words[11].neg();
    assert_eq!(claim.evaluate(&words), Ok(Fp2::ZERO));
    for i in 13..17 {
        words[i] = Fp::new((i * 4 + 3) as u64);
    }
    assert_eq!(claim.evaluate(&words), Ok(Fp2::ZERO));
    words[12] = Fp::ZERO;
    assert_ne!(claim.evaluate(&words), Ok(Fp2::ZERO));
}

#[test]
fn rejects_bad_geometry_crossing_into_mask_storage_and_wrong_ordinals() {
    let layout = Layout::new(3, 11, 2).unwrap();
    let rng = [f(2, 7)];
    let valid = [LogicalPart {
        offset: 3,
        log: 1,
        coefficient: Fp2::ONE,
        point: Some(&rng),
    }];
    let site = EvalSite {
        ordinal: 0,
        parts: &valid,
        mask_coefficient: Fp2::ONE,
    };
    assert_eq!(Layout::new(0, 3, 0), Err(Error::Geometry));
    assert_eq!(Layout::new(usize::BITS, 3, 0), Err(Error::Geometry));
    assert_eq!(Layout::new(3, usize::MAX, 1), Err(Error::Geometry));
    assert_eq!(layout.eval_claims(&[site]), Err(Error::SiteSchedule));
    assert_eq!(layout.eval_claims(&[site, site]), Err(Error::SiteSchedule));
    assert_eq!(
        layout.eval_claims(&[site, EvalSite { ordinal: 2, ..site }]),
        Err(Error::SiteSchedule)
    );
    assert_eq!(
        layout.eval_claims(&[
            site,
            EvalSite {
                ordinal: 1,
                mask_coefficient: Fp2::ZERO,
                ..site
            }
        ]),
        Err(Error::ZeroMaskCoefficient)
    );
    assert_eq!(
        layout.data_claim(
            &[LogicalPart {
                offset: 10,
                ..valid[0]
            }],
            true
        ),
        Err(Error::Bounds)
    );
    assert_eq!(
        layout.data_claim(
            &[LogicalPart {
                point: Some(&[]),
                ..valid[0]
            }],
            true
        ),
        Err(Error::Arity)
    );
    assert_eq!(
        layout.data_claim(
            &[LogicalPart {
                coefficient: Fp2 {
                    c0: Fp(P),
                    c1: Fp::ZERO
                },
                ..valid[0]
            }],
            true
        ),
        Err(Error::NonCanonical)
    );
    assert_eq!(layout.data_claim(&valid, false), Err(Error::Arity));
}

#[test]
fn native_prefix_and_compact_scalar_pairs_pack_without_a_wide_row_copy() {
    let layout = Layout::new(3, 13, 2).unwrap();
    let mut original = Vec::with_capacity(24);
    original.extend((0..13).map(Fp::new));
    let address = original.as_ptr();
    let mut draws = 0u64;
    let masks = [[Fp::new(51), Fp::new(52)], [Fp::new(61), Fp::new(62)]];
    let words = layout
        .pack_owned(original, &masks, || {
            draws += 1;
            Fp::new(2 * draws + 5)
        })
        .unwrap();
    assert_eq!(words.as_ptr(), address);
    assert_eq!(words.len(), 24);
    assert!(words[..13].iter().enumerate().all(|(i, v)| v.0 == i as u64));
    assert_eq!(&words[13..17], &masks.concat());
    assert_eq!(draws, 7);
    assert_eq!(
        layout.pack_owned(Vec::new(), &masks, || Fp::ONE),
        Err(Error::Bounds)
    );
    assert_eq!(
        layout.pack_owned(vec![Fp::ONE; 13], &masks[..1], || Fp::ONE),
        Err(Error::SiteSchedule)
    );
    assert_eq!(
        layout.pack_owned(vec![Fp::ONE; 13], &masks, || Fp(P)),
        Err(Error::NonCanonical)
    );
}

#[test]
fn real_widths_do_not_materialize_a_dense_coefficient_tensor() {
    let p = [f(3, 5); 21];
    // A representative 128 × 16,384 cube at a native 2^14-row-aligned
    // offset, deliberately not aligned to the new wide rows.
    let part = LogicalPart {
        offset: 1 << 14,
        log: 21,
        coefficient: f(9, 2),
        point: Some(&p),
    };
    for width_log in [18, 20] {
        let layout = Layout::new(width_log, (1 << 21) + (1 << 14), 1).unwrap();
        let claims = layout
            .eval_claims(&[EvalSite {
                ordinal: 0,
                parts: &[part],
                mask_coefficient: f(13, 22),
            }])
            .unwrap();
        let c = &claims[0];
        assert_eq!(c.terms(), 130);
        let row_point = vec![Fp2::ONE; layout.rows().next_power_of_two().trailing_zeros() as usize];
        let col_point = vec![Fp2::ZERO; width_log as usize];
        assert!(c.coefficient_at(&row_point, &col_point).is_ok());
    }
}

#[test]
fn union_bat_places_h_after_real_a_rows_and_zeros_the_boolean_tail() {
    let a = Layout::new(2, 10, 1).unwrap();
    let h = Layout::new(2, 5, 1).unwrap();
    let r = [f(7, 3), f(2, 14)];
    let part_a = LogicalPart {
        offset: 5,
        log: 2,
        coefficient: f(13, 15),
        point: Some(&r),
    };
    let part_h = LogicalPart {
        offset: 1,
        log: 2,
        coefficient: f(4, 18),
        point: None,
    };
    let claim_a = a.data_claim(&[part_a], true).unwrap();
    let claim_h = h.data_claim(&[part_h], false).unwrap();
    let (mu_a, mu_h) = (f(0, 7), f(17, 1));
    let union = RowUnion::new(a, h).unwrap();
    let x = [f(23, 5), f(13, 17), f(21, 11)];
    let y = [f(1, 4), f(23, 8)];
    let expected: Vec<_> = independent_coefficients(&[part_a], a.capacity_words())
        .into_iter()
        .map(|v| v.mul(mu_a))
        .chain(
            independent_coefficients(&[part_h], h.capacity_words())
                .into_iter()
                .map(|v| v.mul(mu_h)),
        )
        .chain(std::iter::repeat_n(Fp2::ZERO, 12))
        .collect();
    let all: Vec<_> = x.iter().chain(&y).copied().collect();
    assert_eq!(
        union.batched_coefficient_at(&[(&claim_a, mu_a)], &[(&claim_h, mu_h)], &x, &y),
        Ok(contract(expected, &all))
    );
    assert_eq!(
        union.batched_coefficient_at(&[(&claim_h, mu_a)], &[], &x, &y),
        Err(Error::Geometry)
    );
    // Row 5 is outside the five-row union. Even with non-Boolean y it
    // contributes nothing to the tensor.
    let row_five = [Fp2::ONE, Fp2::ZERO, Fp2::ONE];
    assert_eq!(
        union.batched_coefficient_at(&[(&claim_a, mu_a)], &[(&claim_h, mu_h)], &row_five, &y),
        Ok(Fp2::ZERO)
    );
}

#[test]
fn installed_block_count_keeps_a_and_h_as_separate_compact_commitments() {
    // The installed layout has 2,280/2,516 data rows and 2,504/2,606
    // total rows including two proximity rows and two per eval site.
    let old_n = 1 << 14;
    let a_sites = (2504 - 2280 - 2) / 2;
    let h_sites = (2606 - 2516 - 2) / 2;
    assert_eq!((a_sites, h_sites), (111, 44));
    for (log, want) in [(18, (143, 158)), (20, (36, 40))] {
        let a = Layout::new(log, 2280 * old_n, a_sites).unwrap();
        let h = Layout::new(log, 2516 * old_n, h_sites).unwrap();
        assert_eq!((a.rows(), h.rows()), want);
        assert_eq!(
            a.mask_pair(a_sites - 1).unwrap()[1],
            2280 * old_n + 2 * a_sites - 1
        );
        assert_eq!(
            h.mask_pair(h_sites - 1).unwrap()[1],
            2516 * old_n + 2 * h_sites - 1
        );
    }
}
