use super::*;
use crate::{EvalSite, LogicalPart};

fn f(a: u64, b: u64) -> Fp2 {
    Fp2 {
        c0: Fp::new(a),
        c1: Fp::new(b),
    }
}

#[derive(Debug, Eq, PartialEq)]
struct Scripted {
    state: u64,
    log: Vec<Vec<u8>>,
    force_zero: bool,
}

impl Scripted {
    fn new() -> Self {
        Self {
            state: 9824211,
            log: vec![],
            force_zero: false,
        }
    }
}

// Deterministic transcript for ordering tests only. The real native
// adapter must use the existing profile-tagged transcript and roots.
impl Channel for Scripted {
    fn absorb(&mut self, label: &[u8], words: &[u8]) {
        self.log.push(label.to_vec());
        for &b in label.iter().chain(words) {
            self.state = (self.state ^ b as u64)
                .wrapping_mul(0x100000001b3)
                .rotate_left(7);
        }
    }

    fn draw(&mut self) -> Fp2 {
        self.log.push(b"draw".to_vec());
        self.state = self.state.wrapping_mul(1000037).rotate_left(17);
        if self.force_zero {
            return Fp2::ZERO;
        }
        f(self.state, self.state.rotate_left(37))
    }
}

fn roots() -> Roots {
    Roots {
        a: [1; 32],
        h: [2; 32],
        mask: [3; 32],
    }
}

const POLICY: PadPolicy = PadPolicy {
    words_per_row: 3,
    sample_count: 3,
};

fn expand(p: &[Fp2]) -> Vec<Fp2> {
    let mut a = vec![Fp2::ONE];
    for &x in p {
        a = a
            .into_iter()
            .flat_map(|v| [v.mul(Fp2::ONE.sub(x)), v.mul(x)])
            .collect();
    }
    a
}

fn one_variable(q: [Fp2; 3], x: Fp2) -> Fp2 {
    q[0].add(q[1].mul(x)).add(q[2].mul(x.mul(x)))
}

fn encode_reference(m: &[Fp], p: &[Fp], index: usize) -> Fp {
    let mut coeffs = m.to_vec();
    coeffs.resize(m.len() + p.len(), Fp::ZERO);
    for (j, &r) in p.iter().enumerate() {
        coeffs[j] = coeffs[j].sub(r);
        coeffs[m.len() + j] = r;
    }
    let z = Fp::new(7).mul(Fp::two_adic_root(4).pow(index as u64));
    coeffs
        .iter()
        .enumerate()
        .fold(Fp::ZERO, |s, (j, &c)| s.add(c.mul(z.pow(j as u64))))
}

pub(super) fn fixture(
    mut visit: impl FnMut(&Batch<'_>, Source<'_>, &[Fp2], RowUnion, &[Published<'_>], &[Published<'_>]),
) {
    let a = Layout::new(3, 18, 2).unwrap();
    let h = Layout::new(3, 9, 1).unwrap();
    let union = RowUnion::new(a, h).unwrap();
    assert_eq!((a.rows(), h.rows(), union.rows), (3, 2, 5));
    let q = [f(13, 9), f(5, 2), f(12, 18)];
    let a_words = a
        .pack_owned(
            (0..18).map(|i| Fp::new(12 * i + 1)).collect(),
            &[[Fp::new(32), Fp::new(38)], [Fp::new(13), Fp::new(44)]],
            || Fp::new(9),
        )
        .unwrap();
    let mut h_data: Vec<_> = (0..9).map(|i| Fp::new(16 * i + 1)).collect();
    h_data[8] = h_data[7].neg();
    let h_words = h
        .pack_owned(h_data, &[[Fp::new(16), Fp::new(77)]], || Fp::new(21))
        .unwrap();
    let a_pads: Vec<_> = (0..9).map(|i| Fp::new(83 + 9 * i)).collect();
    let h_pads: Vec<_> = (0..6).map(|i| Fp::new(13 + 13 * i)).collect();
    let two = [LogicalPart {
        offset: 5,
        log: 3,
        coefficient: f(1, 33),
        point: Some(&q),
    }];
    let four = [
        LogicalPart {
            offset: 1,
            log: 2,
            coefficient: f(31, 8),
            point: Some(&q[1..]),
        },
        LogicalPart {
            offset: 5,
            log: 2,
            coefficient: f(7, 6),
            point: Some(&q[1..]),
        },
    ];
    let a_claims = a
        .eval_claims(&[
            EvalSite {
                ordinal: 0,
                parts: &two,
                mask_coefficient: f(2, 3),
            },
            EvalSite {
                ordinal: 1,
                parts: &four,
                mask_coefficient: f(5, 7),
            },
        ])
        .unwrap();
    let h_claims = h
        .eval_claims(&[EvalSite {
            ordinal: 0,
            parts: &four,
            mask_coefficient: f(4, 9),
        }])
        .unwrap();
    let aa = [
        Published {
            claim: &a_claims[0],
            value: a_claims[0].evaluate(&a_words).unwrap(),
            weight: f(15, 30),
        },
        Published {
            claim: &a_claims[1],
            value: a_claims[1].evaluate(&a_words).unwrap(),
            weight: f(43, 24),
        },
    ];
    let balance = h
        .data_claim(
            &[LogicalPart {
                offset: 7,
                log: 1,
                coefficient: Fp2::U,
                point: None,
            }],
            false,
        )
        .unwrap();
    let hh = [
        Published {
            claim: &h_claims[0],
            value: h_claims[0].evaluate(&h_words).unwrap(),
            weight: f(19, 29),
        },
        Published {
            claim: &balance,
            value: Fp2::ZERO,
            weight: f(27, 15),
        },
    ];
    let batch = Batch::new(union, &aa, &hh).unwrap();
    let mask: Vec<_> = (0..7).map(|j| f(43 * j + 1, 87 * j + 3)).collect();
    visit(
        &batch,
        Source {
            a_message: &a_words,
            h_message: &h_words,
            a_pads: &a_pads,
            h_pads: &h_pads,
        },
        &mask,
        union,
        &aa,
        &hh,
    );
}

#[test]
fn additive_mask_has_invertible_compressed_messages_at_fixed_challenges() {
    let inv2 = Fp::new(2).inv();
    for k in 1..=9 {
        for seed in 0..17u64 {
            let words: Vec<_> = (0..(1 + 2 * k) as u64)
                .map(|i| f(15 * i * i + 10 * seed, 9 * i + 4 * seed * seed))
                .collect();
            let p: Vec<_> = (0..k as u64).map(|i| f(i + seed, i * seed + 7)).collect();
            let u = Mask::new(k, &words).unwrap();
            let sum = u.total();
            let cube = (0..1usize << k)
                .map(|i| {
                    let x: Vec<_> = (0..k)
                        .map(|j| Fp2::from_u64(((i >> (k - j - 1)) & 1) as u64))
                        .collect();
                    u.prefix(&x)
                })
                .fold(Fp2::ZERO, Fp2::add);
            assert_eq!(sum, cube);
            let mut recover = vec![Fp2::ZERO];
            let mut now = sum;
            for j in 0..k {
                let q = u.round(&p[..j]);
                let linear = now.sub(q[0].double()).sub(q[2]);
                assert_eq!(q[1], linear);
                let scale_inv = p2(k - j - 1).inv();
                recover.extend([linear.mul(scale_inv), q[2].mul(scale_inv)]);
                now = one_variable(q, p[j]);
            }
            let tail = recover.iter().skip(1).copied().fold(Fp2::ZERO, Fp2::add);
            recover[0] = sum.mul(p2(k).inv()).sub(tail.mul_base(inv2));
            assert_eq!(now, u.prefix(&p));
            assert_eq!(recover, words);
        }
    }
}

#[test]
fn folded_source_pads_and_compact_claims_reach_one_pending_switch_target() {
    fixture(|batch, source, mask, union, aa, hh| {
        let mut tp = Scripted::new();
        let am = source.a_message;
        let hm = source.h_message;
        let ap = source.a_pads;
        let hp = source.h_pads;
        let (proof, pending, carry) = prove(batch, POLICY, source, roots(), mask, &mut tp).unwrap();
        let mut tv = Scripted::new();
        assert_eq!(
            replay(batch, POLICY, roots(), &proof, &mut tv).unwrap(),
            pending
        );
        assert_eq!(tp, tv);
        assert_eq!(tv.log.len(), 13);
        assert_eq!(tv.log[3], b"b6b-source-fold-mask");
        assert_eq!(tv.log[6], b"draw");
        assert_eq!(proof.rounds.len(), 3);
        assert_eq!(
            batch
                .evaluate_carry(&pending, &carry.message, mask)
                .unwrap(),
            pending.target
        );

        let weights = expand(pending.point());
        for (cols, out) in [(8, &carry.message), (3, &carry.pads)] {
            let (left, right) = if cols == 8 { (am, hm) } else { (ap, hp) };
            for (i, &folded) in out.iter().enumerate() {
                let expected = left
                    .chunks_exact(cols)
                    .chain(right.chunks_exact(cols))
                    .zip(&weights)
                    .fold(Fp2::ZERO, |v, (row, beta)| v.add(beta.mul_base(row[i])));
                assert_eq!(folded, expected);
            }
        }
        for index in 0..16 {
            let from_source = am
                .chunks_exact(8)
                .chain(hm.chunks_exact(8))
                .zip(ap.chunks_exact(3).chain(hp.chunks_exact(3)))
                .zip(&weights)
                .fold(Fp2::ZERO, |s, ((m, p), w)| {
                    s.add(w.mul_base(encode_reference(m, p, index)))
                });
            let from_carry = generator_at(&carry.message, &carry.pads, 4, index).unwrap();
            assert_eq!(from_source, from_carry);
            assert_ne!(
                from_carry,
                generator_at(&carry.message, &[Fp2::ZERO; 3], 4, index).unwrap()
            );
        }
        let a: Vec<_> = aa.iter().map(|p| (p.claim, p.weight)).collect();
        let h: Vec<_> = hh.iter().map(|p| (p.claim, p.weight)).collect();
        for j in 0..8 {
            let bits: Vec<_> = (0..3)
                .map(|i| Fp2::from_u64(((j >> (2 - i)) & 1) as u64))
                .collect();
            let direct = union
                .batched_coefficient_at(&a, &h, pending.point(), &bits)
                .unwrap();
            assert_eq!(
                batch.coefficient_at(&pending, j).unwrap(),
                pending.epsilon.mul(direct)
            );
        }
    });
}

#[test]
fn valid_pending_claim_is_not_a_false_terminal_acceptance() {
    fixture(|batch, source, mask, _, _, _| {
        let (proof, pending, carry) =
            prove(batch, POLICY, source, roots(), mask, &mut Scripted::new()).unwrap();
        let mut edited = proof.clone();
        edited.rounds[0][0] = edited.rounds[0][0].add(Fp2::ONE);
        let forged = replay(batch, POLICY, roots(), &edited, &mut Scripted::new()).unwrap();
        assert_ne!(forged, pending);
        assert_ne!(
            forged.target,
            batch.evaluate_carry(&forged, &carry.message, mask).unwrap()
        );
        let changed_root = Roots {
            mask: [8; 32],
            ..roots()
        };
        let forged = replay(batch, POLICY, changed_root, &proof, &mut Scripted::new()).unwrap();
        assert_ne!(forged, pending);
        assert_ne!(
            forged.target,
            batch.evaluate_carry(&forged, &carry.message, mask).unwrap()
        );
        let mut stale = mask.to_vec();
        stale[0] = stale[0].add(Fp2::ONE);
        assert_ne!(
            pending.target,
            batch
                .evaluate_carry(&pending, &carry.message, &stale)
                .unwrap()
        );
        assert_eq!(
            replay(
                batch,
                PadPolicy {
                    sample_count: 4,
                    ..POLICY
                },
                roots(),
                &proof,
                &mut Scripted::new()
            ),
            Err(FoldError::PadBudget)
        );
        assert_eq!(
            replay(
                batch,
                POLICY,
                roots(),
                &proof,
                &mut Scripted {
                    force_zero: true,
                    ..Scripted::new()
                }
            ),
            Err(FoldError::DegenerateChallenge)
        );
        edited.rounds[0][1].c1 = Fp(P);
        assert_eq!(
            replay(batch, POLICY, roots(), &edited, &mut Scripted::new()),
            Err(FoldError::NonCanonical)
        );
        edited.rounds.pop();
        assert_eq!(
            replay(batch, POLICY, roots(), &edited, &mut Scripted::new()),
            Err(FoldError::Geometry)
        );
    });
}

#[test]
fn prover_refuses_a_false_batched_claim_before_emitting_a_fold_round() {
    fixture(|_, source, mask, union, aa, hh| {
        let wrong = [
            Published {
                claim: aa[0].claim,
                value: aa[0].value.add(Fp2::ONE),
                weight: aa[0].weight,
            },
            Published {
                claim: aa[1].claim,
                value: aa[1].value,
                weight: aa[1].weight,
            },
        ];
        let batch = Batch::new(union, &wrong, hh).unwrap();
        let mut t = Scripted::new();
        assert!(matches!(
            prove(&batch, POLICY, source, roots(), mask, &mut t),
            Err(FoldError::ProverSum)
        ));
        assert!(!t.log.iter().any(|label| label == b"b6b-source-fold-round"));
    });
}

#[test]
fn only_opt_in_first_fold_continues_past_a_zero_draw() {
    fixture(|_, source, mask, union, aa, hh| {
        let a0 = aa.iter().map(|p| Published { weight: Fp2::ZERO, ..*p }).collect::<Vec<_>>();
        let h0 = hh.iter().map(|p| Published { weight: Fp2::ZERO, ..*p }).collect::<Vec<_>>();
        assert!(matches!(Batch::new(union, &a0, &h0), Err(FoldError::DegenerateChallenge)));
        let batch = Batch::with_zero_policy(union, &a0, &h0, true).unwrap();
        assert_eq!(batch.targets, Fp2::ZERO);
        let zero = || Scripted { force_zero: true, ..Scripted::new() };
        let mut prover = zero();
        let (p0, s0, carry0) = prove(&batch, POLICY, source, roots(), mask, &mut prover).unwrap();
        let mut verifier = zero();
        let v0 = replay(&batch, POLICY, roots(), &p0, &mut verifier).unwrap();
        assert_eq!(s0, v0);
        assert_eq!(s0.epsilon, Fp2::ZERO);
        assert_eq!(s0.target, batch.evaluate_carry(&v0, &carry0.message, mask).unwrap());
        assert_eq!(prover.log, verifier.log);
        assert_eq!(prover.state, verifier.state);
    });
}

#[test]
fn first_fold_admission_requires_every_site_and_the_terminal_h_balance() {
    fixture(|_, _, _, union, aa, hh| {
        assert!(matches!(
            Batch::new(union, &aa[..1], hh),
            Err(FoldError::ClaimSchedule)
        ));
        assert!(matches!(
            Batch::new(union, &[aa[0], aa[0]], hh),
            Err(FoldError::ClaimSchedule)
        ));
        assert!(matches!(
            Batch::new(union, aa, &[hh[1], hh[0]]),
            Err(FoldError::ClaimSchedule)
        ));
        assert!(matches!(
            Batch::new(
                union,
                aa,
                &[
                    hh[0],
                    Published {
                        value: Fp2::ONE,
                        ..hh[1]
                    }
                ]
            ),
            Err(FoldError::ClaimSchedule)
        ));
        let eval = union
            .a
            .data_claim(
                &[LogicalPart {
                    offset: 0,
                    log: 0,
                    coefficient: Fp2::ONE,
                    point: Some(&[]),
                }],
                true,
            )
            .unwrap();
        assert!(matches!(
            Batch::new(
                union,
                &[
                    Published {
                        claim: &eval,
                        ..aa[0]
                    },
                    aa[1]
                ],
                hh
            ),
            Err(FoldError::ClaimSchedule)
        ));
        assert!(matches!(
            Batch::new(
                union,
                &[
                    Published {
                        weight: Fp2::ZERO,
                        ..aa[0]
                    },
                    aa[1]
                ],
                hh
            ),
            Err(FoldError::DegenerateChallenge)
        ));
    });
}

#[test]
fn switch_packs_old_pads_as_data_and_keeps_new_pads_fresh() {
    fixture(|batch, source, mask, _, _, _| {
        let am = source.a_message;
        let hm = source.h_message;
        let ap = source.a_pads;
        let hp = source.h_pads;
        let (_, pending, carry) =
            prove(batch, POLICY, source, roots(), mask, &mut Scripted::new()).unwrap();
        let (old_msg, old_pads) = (carry.message.clone(), carry.pads.clone());
        let g = switch::Geometry::new(8, 3, mask.len(), 4, POLICY).unwrap();
        assert_eq!(g.rows(), 5);
        assert_eq!(
            switch::Geometry::new(
                8,
                3,
                mask.len(),
                4,
                PadPolicy {
                    sample_count: 4,
                    ..POLICY
                }
            ),
            Err(FoldError::PadBudget)
        );
        let mut draws = 0;
        let staged = g
            .pack(carry, mask, || {
                draws += 1;
                f(59 + draws, 71 + draws)
            })
            .unwrap();
        assert_eq!(draws, 17); // two unused data cells and 5×3 new pads
        let rows: Vec<_> = (0..g.rows()).map(|i| staged.row(i).unwrap()).collect();
        let data: Vec<_> = rows.iter().flat_map(|(d, _)| d.iter().copied()).collect();
        let new_pads: Vec<_> = rows.iter().flat_map(|(_, p)| p.iter().copied()).collect();
        assert_eq!(&data[..8], &old_msg);
        assert_eq!(&data[8..11], &old_pads);
        assert_eq!(&data[11..18], mask);
        assert_eq!(&data[18..], &[f(60, 72), f(61, 73)]);
        assert_eq!(
            new_pads,
            (3..=17).map(|i| f(59 + i, 71 + i)).collect::<Vec<_>>()
        );
        let mut target = Fp2::ZERO;
        for (i, &v) in data.iter().enumerate() {
            let coeff = g
                .carried_target_weight(batch, &pending, i / 4, i % 4)
                .unwrap();
            if (8..11).contains(&i) || i >= 18 {
                assert!(coeff.is_zero());
            }
            target = target.add(v.mul(coeff));
        }
        assert_eq!(target, pending.target);
        for i in 0..16 {
            let a: Vec<_> = am
                .chunks_exact(8)
                .zip(ap.chunks_exact(3))
                .map(|(m, p)| encode_reference(m, p, i))
                .collect();
            let h: Vec<_> = hm
                .chunks_exact(8)
                .zip(hp.chunks_exact(3))
                .map(|(m, p)| encode_reference(m, p, i))
                .collect();
            let scalar = data.iter().enumerate().fold(Fp2::ZERO, |sum, (j, v)| {
                let coeff = g.source_generator_weight(4, i, j / 4, j % 4).unwrap();
                if j >= 11 {
                    assert!(coeff.is_zero());
                }
                sum.add(v.mul_base(coeff))
            });
            assert_eq!(scalar, batch.fold_source_column(&pending, &a, &h).unwrap());
            assert_eq!(scalar, staged.source_generator_value(4, i).unwrap());
        }
    });
}

#[test]
fn generator_and_switch_reject_zero_unique_decoding_radius() {
    // K = n + pads must satisfy K + 2 <= N so D59 unique-decoding radius e >= 1.
    let msg8 = vec![f(1, 2); 8];
    let pads8 = vec![f(3, 4); 8];
    let pads7 = vec![f(3, 4); 7];
    let pads6 = vec![f(3, 4); 6];
    assert_eq!(generator_at(&msg8, &pads8, 4, 0), Err(FoldError::Geometry)); // K=16 == N=16 (d=1, e=0)
    assert_eq!(generator_at(&msg8, &pads7, 4, 0), Err(FoldError::Geometry)); // K=15, N=16 (d=2, e=0)
    assert!(generator_at(&msg8, &pads6, 4, 0).is_ok()); // K=14, N=16 (d=3, e=1)
    // Low-rate small U oracle (q_u > m_u, e.g. m_u=16, q_u=120, N=4096) is valid when K + 2 <= N.
    let u_msg = vec![f(5, 6); 16];
    let u_pads = vec![f(7, 8); 120];
    assert!(generator_at(&u_msg, &u_pads, 12, 0).is_ok());

    // Switch geometry rejects degenerate 1-column widths and e=0 old code domains.
    assert_eq!(
        switch::Geometry::new(1, 1, 0, 1, PadPolicy { words_per_row: 1, sample_count: 1 }),
        Err(FoldError::Geometry)
    );
    assert_eq!(
        switch::Geometry::new(8, 3, 7, 1, PadPolicy { words_per_row: 1, sample_count: 1 }),
        Err(FoldError::Geometry)
    );
    let g_e0_k16 = switch::Geometry::new(8, 8, 7, 4, POLICY).unwrap();
    assert_eq!(g_e0_k16.source_generator_weight(4, 0, 0, 0), Err(FoldError::Geometry));
    let g_e0_k15 = switch::Geometry::new(8, 7, 7, 4, POLICY).unwrap();
    assert_eq!(g_e0_k15.source_generator_weight(4, 0, 0, 0), Err(FoldError::Geometry));
    let g_e1_k14 = switch::Geometry::new(8, 6, 7, 4, POLICY).unwrap();
    assert!(g_e1_k14.source_generator_weight(4, 0, 0, 0).is_ok());
}
