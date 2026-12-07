use super::*;
use crate::row_fold::{generator_at, tests::fixture, Mask};

const SOURCE: PadPolicy = PadPolicy {
    words_per_row: 3,
    sample_count: 3,
};
const NEXT: PadPolicy = PadPolicy {
    words_per_row: 2,
    sample_count: 2,
};
const PARENT: Digest = [9; 32];

fn native_fixture(
    visit: impl FnOnce(
        &Batch<'_>,
        &Geometry,
        &CommittedSource<'_>,
        &CommittedSource<'_>,
        &Rung,
        &ProverSwitch,
    ),
) {
    let mut visit = Some(visit);
    fixture(|batch, source, _, _, _, _| {
        let geo = Geometry::new(batch, SOURCE, 4, 8, NEXT, 4).unwrap();
        let mut coins = Coins::from_os().unwrap();
        let ntt = NttTables::new(4);
        let a = geo.commit_a(source.a_message, &ntt, &mut coins).unwrap();
        let h = geo.commit_h(source.h_message, &ntt, &mut coins).unwrap();
        let (proof, next) = geo
            .prove_first(batch, PARENT, &a, &h, &ntt, &mut coins)
            .unwrap();
        visit.take().unwrap()(batch, &geo, &a, &h, &proof, &next);
    });
}

#[test]
fn native_rung_binds_and_carries_every_authenticated_target() {
    native_fixture(|batch, geo, a, h, proof, next| {
        let pending = geo
            .replay_first(batch, PARENT, a.root(), h.root(), proof)
            .unwrap();
        let g = geo.w2;
        assert_eq!(pending.root(), next.oracle.root());
        assert_eq!((g.rows, geo.mask_words, geo.h.pads), (3, 7, 3));
        let mut scalar = Fp2::ZERO;
        for r in 0..g.rows {
            let (d, _) = next.witness.row(r).unwrap();
            for (c, word) in d.iter().copied().enumerate() {
                scalar = scalar.add(pending.target_weight(r, c).unwrap().mul(word));
            }
        }
        assert_eq!(scalar, pending.scalar_target());
        let flat: Vec<_> = (0..g.rows)
            .flat_map(|r| next.witness.row(r).unwrap().0.iter().copied())
            .collect();
        let m = geo.a.width;
        let u = m + geo.a.pads;
        assert_eq!(
            Mask::new(batch.k, &flat[u..u + 2 * batch.k + 1])
                .unwrap()
                .total(),
            proof.fold.mask_sum
        );
        assert_eq!(h.mask, flat[u..u + geo.mask_words + geo.h.pads]);
        let mut u_message = h.mask[..geo.mask_words].to_vec();
        u_message.resize(geo.h.width, Fp2::ZERO);
        for target in pending.generators() {
            let (mut a_eval, mut u_eval) = (Fp2::ZERO, Fp2::ZERO);
            for (i, word) in flat.iter().copied().enumerate() {
                let (r, c) = (i / g.width, i % g.width);
                a_eval = a_eval.add(word.mul_base(pending.source_weight(target.at, r, c).unwrap()));
                u_eval = u_eval.add(word.mul_base(pending.u_weight(target.at, r, c).unwrap()));
            }
            assert_eq!(a_eval, target.folded_source);
            assert_eq!(u_eval, target.u);
            assert_eq!(
                generator_at(&flat[..m], &flat[m..u], geo.a.code_log, target.at).unwrap(),
                a_eval
            );
            assert_eq!(
                generator_at(
                    &u_message,
                    &flat[u + geo.mask_words..u + geo.mask_words + geo.h.pads],
                    geo.h.code_log,
                    target.at,
                )
                .unwrap(),
                u_eval
            );
        }
        for i in 0..g.domain() {
            let opened = next.open(i).unwrap();
            pending.verify_w2_column(i, &opened).unwrap();
            for (r, lanes) in opened.words[..2 * g.rows].chunks_exact(2).enumerate() {
                let (m, p) = next.witness.row(r).unwrap();
                assert_eq!(
                    Fp2::new(lanes[0], lanes[1]),
                    generator_at(m, p, g.code_log, i).unwrap()
                );
            }
            let mut mask = next.mask[..g.fold_mask_words()].to_vec();
            mask.resize(g.width, Fp2::ZERO);
            let p = &next.mask[g.fold_mask_words()..];
            assert_eq!(
                Fp2::new(opened.words[2 * g.rows], opened.words[2 * g.rows + 1]),
                generator_at(&mask, p, g.code_log, i).unwrap(),
            );
        }
    });
}

#[test]
fn source_domains_and_column_encodings_are_exact_and_separate() {
    native_fixture(|_, geo, a, h, _, _| {
        // Cross-check over all positions, not just the three sampled ones.
        let to_extension = |v: &[Fp]| v.iter().copied().map(Fp2::from_base).collect::<Vec<_>>();
        for source in [a, h] {
            let s = source.oracle.shape;
            for at in 0..s.domain() {
                let opened = source.oracle.open(at);
                authenticate(s, &source.root(), at, &opened).unwrap();
                for (r, &word) in opened.words[..s.rows].iter().enumerate() {
                    let m = to_extension(&source.message[r * s.width..(r + 1) * s.width]);
                    let p = to_extension(&source.pads[r * s.pads..(r + 1) * s.pads]);
                    assert_eq!(
                        Fp2::from_base(word),
                        generator_at(&m, &p, s.code_log, at).unwrap()
                    );
                }
                let mut wrong_role = s;
                wrong_role.role = if s.role == Role::A { Role::H } else { Role::A };
                if s.role == Role::A {
                    // A wrong H role with equal shape still fails at the Merkle check.
                    wrong_role.rows = s.rows - 2;
                } else {
                    wrong_role.rows = s.rows + 2;
                }
                assert_eq!(
                    authenticate(wrong_role, &source.root(), at, &opened),
                    Err(Error::Authentication)
                );
            }
        }
        let mut message = h.mask[..geo.mask_words].to_vec();
        message.resize(geo.h.width, Fp2::ZERO);
        for at in 0..geo.h.domain() {
            let opened = h.oracle.open(at);
            let u = &opened.words[geo.h.rows..];
            assert_eq!(
                Fp2::new(u[0], u[1]),
                generator_at(&message, &h.mask[geo.mask_words..], geo.h.code_log, at).unwrap()
            );
        }
    });
}

#[test]
fn native_replay_refuses_bad_samples_and_canonicality() {
    native_fixture(|batch, geo, a, h, proof, next| {
        let verify = |p| geo.replay_first(batch, PARENT, a.root(), h.root(), p).err();
        let mut p = proof.clone();
        p.old_columns[0].h.words[geo.h.rows + 1] = Fp(P);
        assert_eq!(verify(&p), Some(Error::NonCanonical));
        let mut p = proof.clone();
        p.old_columns[0].h.words[geo.h.rows] = p.old_columns[0].h.words[geo.h.rows].add(Fp::ONE);
        assert_eq!(verify(&p), Some(Error::Authentication));
        let mut p = proof.clone();
        p.old_columns[0].a.salt[1] ^= 1;
        assert_eq!(verify(&p), Some(Error::Authentication));
        let mut p = proof.clone();
        p.old_columns[0].h.path[0][0] ^= 1;
        assert_eq!(verify(&p), Some(Error::Authentication));
        let mut p = proof.clone();
        p.old_columns[0].at ^= 1;
        assert_eq!(verify(&p), Some(Error::Authentication));
        let mut p = proof.clone();
        p.old_columns[0].h.path.pop();
        assert_eq!(verify(&p), Some(Error::Geometry));
        let mut p = proof.clone();
        p.old_columns[0].h.words.pop();
        assert_eq!(verify(&p), Some(Error::Geometry));
        let mut p = proof.clone();
        p.old_columns.pop();
        assert_eq!(verify(&p), Some(Error::Geometry));
        let pending = geo
            .replay_first(batch, PARENT, a.root(), h.root(), proof)
            .unwrap();
        let mut w = next.open(0).unwrap();
        w.words[1] = w.words[1].add(Fp::ONE);
        assert_eq!(pending.verify_w2_column(0, &w), Err(Error::Authentication));
    });
}

#[test]
fn switch_root_precedes_samples_and_claim_bytes_precede_next_bat() {
    native_fixture(|batch, geo, a, h, proof, _| {
        let roots = Roots {
            a: a.root(),
            h: h.root(),
            mask: h.root(),
        };
        let mut prefix = geo.transcript(PARENT);
        let pending0 = replay(batch, SOURCE, roots, &proof.fold, &mut prefix).unwrap();
        let positions = |root: Digest| {
            let mut tr = Transcript::clone_state(&prefix);
            tr.absorb(b"b6b-bind-w2-before-old-positions", &root);
            let samples = tr.challenge_indices(SOURCE.sample_count, 16);
            (tr, samples)
        };
        let (mut expected, samples) = positions(proof.w2_root);
        assert_eq!(
            samples,
            proof.old_columns.iter().map(|p| p.at).collect::<Vec<_>>()
        );
        let wrong = (0..=u8::MAX)
            .find_map(|byte| {
                let trial = [byte; 32];
                (positions(trial).1 != samples).then_some(trial)
            })
            .unwrap();
        let mut bad = proof.clone();
        bad.w2_root = wrong;
        assert_eq!(
            geo.replay_first(batch, PARENT, a.root(), h.root(), &bad)
                .err(),
            Some(Error::Authentication)
        );
        let pending = geo
            .replay_first(batch, PARENT, a.root(), h.root(), proof)
            .unwrap();
        expected.absorb_fp2(b"b6b-w2-scalar-target", &[pending0.target]);
        for g in pending.generators() {
            expected.absorb_u64(b"b6b-w2-old-index", g.at as u64);
            expected.absorb_fp2(b"b6b-w2-old-targets", &[g.folded_source, g.u]);
        }
        let mut observed = pending.transcript();
        assert_eq!(
            (expected.state(), expected.counter()),
            (observed.state(), observed.counter())
        );
        assert_eq!(expected.challenge_fp2(), observed.challenge_fp2());
    });
}

#[test]
fn installed_shape_prices_two_paths_and_no_extra_switch_row_for_u() {
    use crate::{Layout, RowUnion};
    let a = Layout::new(20, 2280 * (1 << 14), 111).unwrap();
    let h = Layout::new(20, 2516 * (1 << 14), 44).unwrap();
    // A layout-only fixture. No installed witness, encoded rows or tables
    // are created in this test.
    let batch = Batch {
        union: Some(RowUnion::new(a, h).unwrap()),
        width: 1 << 20,
        extent: 128,
        k: 7,
        targets: Fp2::ZERO,
        terms: vec![],
        allow_zero: false,
    };
    let source = PadPolicy {
        words_per_row: 275,
        sample_count: 275,
    };
    let next = PadPolicy {
        words_per_row: 120,
        sample_count: 120,
    };
    let geo = Geometry::new(&batch, source, 21, 1 << 15, next, 20).unwrap();
    assert_eq!(
        (geo.a.rows, geo.h.rows, geo.h.physical_rows()),
        (36, 40, Some(42))
    );
    assert_eq!(geo.mask_words, 15);
    // The old A/H pads, U coefficients, and U pads together fit in the
    // one additional W2 data row. W2's own pads are always separate.
    assert_eq!(geo.w2.rows, 33);
    assert_eq!(geo.old_position_bytes() * 275, 561_000);
    assert_eq!(geo.w2.rows * (geo.w2.width + geo.w2.pads), 1_085_304);
    assert!(matches!(
        Geometry::new(&batch, source, 20, 1 << 15, next, 20),
        Err(Error::Geometry)
    ));
    let tower = Tower::new(
        geo,
        Code {
            width: 1024,
            policy: next,
            code_log: 15,
        },
        Code {
            width: 2048,
            policy: next,
            code_log: 16,
        },
    )
    .unwrap();
    assert_eq!(tower.ordinary_payload_bytes(), 1_006_408);
    let wire = tower.wire_shapes();
    assert_eq!(wire.fold_rounds, [7, 6, 6]);
    assert_eq!(wire.h.logical_rows(), 40);
    assert_eq!(wire.h.physical_lanes(), 42);
    assert_eq!(wire.a.pads(), 275);
    assert_eq!(wire.w2.physical_lanes(), 68);
    assert_eq!(wire.w3.checks(), 120);
    assert_eq!(wire.w4.width(), 2048);
    assert_eq!(wire.w4.depth(), 16);
    assert_ne!(
        wire.base_mask.hash_tag().column_key(),
        wire.w4.hash_tag().column_key()
    );
}

#[test]
fn second_batch_ntt_agrees_with_direct_weights_and_private_witness() {
    native_fixture(|batch, geo, a, h, proof, next| {
        let pending = geo
            .replay_first(batch, PARENT, a.root(), h.root(), proof)
            .unwrap();
        let ntt = NttTables::new(geo.a.code_log);
        let bat = pending.batch_next(&ntt).unwrap();
        let mut direct = pending.transcript();
        direct.absorb(b"b6b-w2-bat-weights", b"scalar,ordered-source-and-u");
        let scalar = direct.challenge_fp2();
        let pairs: Vec<_> = pending
            .generators()
            .iter()
            .map(|g| (g.at, direct.challenge_fp2(), direct.challenge_fp2()))
            .collect();
        assert_eq!(
            (direct.state(), direct.counter()),
            (bat.transcript().state(), bat.transcript().counter())
        );
        let mut dot = Fp2::ZERO;
        for r in 0..geo.w2.rows {
            let (data, _) = next.witness.row(r).unwrap();
            for (c, (&value, &w)) in data.iter().zip(bat.row_weights(r).unwrap()).enumerate() {
                let mut sum = pending.target_weight(r, c).unwrap().mul(scalar);
                for &(at, a, u) in &pairs {
                    sum = sum
                        .add(a.mul_base(pending.source_weight(at, r, c).unwrap()))
                        .add(u.mul_base(pending.u_weight(at, r, c).unwrap()));
                }
                assert_eq!(w, sum);
                dot = dot.add(value.mul(w));
            }
        }
        assert_eq!(dot, bat.target());
        assert!(bat.row_weights(geo.w2.rows).is_none());
        assert!(matches!(
            pending.batch_next(&NttTables::new(geo.a.code_log - 1)),
            Err(Error::Geometry)
        ));
    });
}

#[test]
fn complete_masked_tower_verifies_and_refuses_changes_at_every_rung() {
    fixture(|batch, source, _, _, _, _| {
        let first = Geometry::new(batch, SOURCE, 4, 8, NEXT, 4).unwrap();
        let terminal = Code {
            width: 32,
            policy: SOURCE,
            code_log: 6,
        };
        let middle = Code {
            width: 8,
            policy: SOURCE,
            code_log: 5,
        };
        let tower = Tower::new(first, middle, terminal).unwrap();
        let ntt = NttTables::new(6);
        let mut coins = Coins::from_os().unwrap();
        let geo = tower.source_geometry();
        let a = geo.commit_a(source.a_message, &ntt, &mut coins).unwrap();
        let h = geo.commit_h(source.h_message, &ntt, &mut coins).unwrap();
        let proof = tower
            .prove(batch, PARENT, &a, &h, &ntt, &mut coins)
            .unwrap();
        let verify = |x| tower.verify(batch, PARENT, a.root(), h.root(), x, &ntt);
        verify(&proof).unwrap();
        assert_eq!(
            (
                proof.first.fold.rounds.len(),
                proof.second.fold.rounds.len(),
                proof.third.fold.rounds.len()
            ),
            (3, 2, 2)
        );
        assert!(tower
            .verify(batch, [8; 32], a.root(), h.root(), &proof, &ntt)
            .is_err());
        assert!(tower
            .verify(batch, PARENT, h.root(), a.root(), &proof, &ntt)
            .is_err());

        let fixture_bytes =
            |c: &Column| (8 * c.words.len() + c.salt.len() + 32 * c.path.len()) as u128;
        let prices = |p: &FoldProof| (16 + 32 * p.rounds.len()) as u128;
        let first = 32
            + prices(&proof.first.fold)
            + proof
                .first
                .old_columns
                .iter()
                .map(|c| 8 + fixture_bytes(&c.a) + fixture_bytes(&c.h))
                .sum::<u128>();
        let latter = |r: &LaterRung| {
            32 + prices(&r.fold)
                + r.columns
                    .iter()
                    .map(|c| 8 + fixture_bytes(&c.column))
                    .sum::<u128>()
        };
        let base = 48
            + 16 * (proof.base.message_response.len() + proof.base.pad_response.len()) as u128
            + proof
                .base
                .columns
                .iter()
                .map(|c| 8 + fixture_bytes(&c.data) + fixture_bytes(&c.mask))
                .sum::<u128>();
        assert_eq!(
            first + latter(&proof.second) + latter(&proof.third) + base,
            tower.ordinary_payload_bytes()
        );

        let mut p = proof.clone();
        p.first.old_columns[0].h.path[0][0] ^= 1;
        assert_eq!(verify(&p), Err(Error::Authentication));
        let mut p = proof.clone();
        p.second.columns[0].column.words.last_mut().unwrap().0 = P;
        assert_eq!(verify(&p), Err(Error::NonCanonical));
        let mut p = proof.clone();
        p.second.fold.rounds[0][1].c0 = Fp(P);
        assert_eq!(verify(&p), Err(Error::Fold(FoldError::NonCanonical)));
        let mut p = proof.clone();
        p.third.columns[0].column.salt[0] ^= 1;
        assert_eq!(verify(&p), Err(Error::Authentication));
        let mut p = proof.clone();
        p.third.next_root[1] ^= 1;
        assert!(verify(&p).is_err());
        let mut p = proof.clone();
        p.base.pad_response.pop();
        assert_eq!(verify(&p), Err(Error::Geometry));
        let mut p = proof.clone();
        p.base.pad_response[0].c1 = Fp(P);
        assert_eq!(verify(&p), Err(Error::NonCanonical));
        let mut p = proof.clone();
        p.base.mask_target = p.base.mask_target.add(Fp2::ONE);
        assert!(verify(&p).is_err());
        let mut p = proof.clone();
        p.base.columns[0].mask.path[0][0] ^= 1;
        assert_eq!(verify(&p), Err(Error::Authentication));
        let mut p = proof.clone();
        p.base.columns[0].data.words[0] = p.base.columns[0].data.words[0].add(Fp::ONE);
        assert_eq!(verify(&p), Err(Error::Authentication));
        let mut p = proof.clone();
        p.base.message_response[0] = p.base.message_response[0].add(Fp2::ONE);
        assert!(verify(&p).is_err());
    });
}

#[test]
fn base_requires_enough_data_capacity_and_defers_untrusted_dimensions() {
    fixture(|batch, _, _, _, _, _| {
        let first = Geometry::new(batch, SOURCE, 4, 8, NEXT, 4).unwrap();
        let middle = Code {
            width: 8,
            policy: SOURCE,
            code_log: 5,
        };
        let short_base = Code {
            width: 16,
            policy: SOURCE,
            code_log: 6,
        };
        assert!(matches!(
            Tower::new(first, middle, short_base),
            Err(Error::Geometry)
        ));
    });
}

#[test]
fn committer_preserves_fixed_seed_rng_order_roots_and_proof() {
    fixture(|batch, source, _, _, _, _| {
        let first = Geometry::new(batch, SOURCE, 4, 8, NEXT, 4).unwrap();
        let middle = Code {
            width: 8,
            policy: SOURCE,
            code_log: 5,
        };
        let terminal = Code {
            width: 32,
            policy: SOURCE,
            code_log: 6,
        };
        let tower = Tower::new(first, middle, terminal).unwrap();
        let ntt = NttTables::new(6);
        let mut coins_ref = Coins(ZkRng::new(0xB6B4_2026, OPENING_PROFILE.as_bytes()));
        let mut coins_new = Coins(ZkRng::new(0xB6B4_2026, OPENING_PROFILE.as_bytes()));

        let a_ref = tower
            .source_geometry()
            .commit_a(source.a_message, &ntt, &mut coins_ref)
            .unwrap();
        let a_new = tower
            .source_geometry()
            .commit_a_with_committer(
                source.a_message,
                &ntt,
                &mut coins_new,
                &CpuWideOracleCommitter,
            )
            .unwrap();
        assert_eq!(a_new.oracle.encoded, a_ref.oracle.encoded);
        assert_eq!(a_new.oracle.salts, a_ref.oracle.salts);
        assert_eq!(a_new.oracle.tree.levels, a_ref.oracle.tree.levels);
        assert_eq!(a_new.root(), a_ref.root());
        assert_eq!(coins_new.0.next_u64(), coins_ref.0.next_u64());

        let h_ref = tower
            .source_geometry()
            .commit_h(source.h_message, &ntt, &mut coins_ref)
            .unwrap();
        let h_new = tower
            .source_geometry()
            .commit_h_with_committer(
                source.h_message,
                &ntt,
                &mut coins_new,
                &CpuWideOracleCommitter,
            )
            .unwrap();
        assert_eq!(h_new.oracle.encoded, h_ref.oracle.encoded);
        assert_eq!(h_new.oracle.salts, h_ref.oracle.salts);
        assert_eq!(h_new.oracle.tree.levels, h_ref.oracle.tree.levels);
        assert_eq!(h_new.root(), h_ref.root());
        assert_eq!(h_new.mask, h_ref.mask);
        assert_eq!(coins_new.0.next_u64(), coins_ref.0.next_u64());

        let p_ref = tower
            .prove(batch, PARENT, &a_ref, &h_ref, &ntt, &mut coins_ref)
            .unwrap();
        let p_new = tower
            .prove_with_all_backends(
                batch,
                PARENT,
                &a_new,
                &h_new,
                &ntt,
                &mut coins_new,
                &CpuWideOracleCommitter,
                &CpuTiledRowEncoder,
                &CpuRowFoldBackend,
            )
            .unwrap();
        assert_eq!(p_new.first.w2_root, p_ref.first.w2_root);
        assert_eq!(p_new.first.fold.mask_sum, p_ref.first.fold.mask_sum);
        assert_eq!(p_new.first.fold.rounds, p_ref.first.fold.rounds);
        assert_eq!(p_new.second.next_root, p_ref.second.next_root);
        assert_eq!(p_new.third.next_root, p_ref.third.next_root);
        assert_eq!(p_new.base.mask_root, p_ref.base.mask_root);
        assert_eq!(p_new.base.message_response, p_ref.base.message_response);
        assert_eq!(p_new.base.pad_response, p_ref.base.pad_response);
        assert_eq!(coins_new.0.next_u64(), coins_ref.0.next_u64());
        tower
            .verify(batch, PARENT, a_new.root(), h_new.root(), &p_new, &ntt)
            .unwrap();
    });
}


#[test]
fn prepare_data_and_site_masks_owned_matches_borrowed_and_reuses_capacity() {
    let schedule = super::SourceSchedule::new(6, 9, 3, 8).unwrap();
    let orig_len = schedule.layout().message_words;
    let cap_words = schedule.layout().capacity_words();
    let mut owned = Vec::with_capacity(cap_words);
    owned.extend((0..orig_len).map(|i| Fp::new((i as u64 * 17 + 5) % (1 << 20))));
    let borrowed = owned.clone();
    let ptr_before = owned.as_ptr();

    let mut c_ref = Coins(ZkRng::new(0x5eed_cafe_1111, OPENING_PROFILE.as_bytes()));
    let mut c_own = Coins(ZkRng::new(0x5eed_cafe_1111, OPENING_PROFILE.as_bytes()));
    let (p_ref, m_ref) = schedule
        .prepare_data_and_site_masks(&borrowed, &mut c_ref)
        .unwrap();
    let (p_own, m_own) = schedule
        .prepare_data_and_site_masks_owned(owned, &mut c_own)
        .unwrap();

    assert_eq!(
        p_own.as_ptr(),
        ptr_before,
        "pack_owned must reuse pre-sized allocation in place"
    );
    assert_eq!(p_own.capacity(), cap_words);
    assert_eq!(p_own, p_ref);
    assert_eq!(m_own, m_ref);
    assert_eq!(&p_own[..orig_len], borrowed.as_slice());
    assert_eq!(c_own.0.next_u64(), c_ref.0.next_u64());
}

#[test]
fn prove_attached_owned_matches_borrowed_proof_and_transcript() {
    use crate::RowUnion;
    use zkp_core::pcs::{Slice, ZClaim, ZPart};

    let f = |a: u64, b: u64| Fp2::new(Fp::new(a), Fp::new(b));
    let part = |offset: usize, log_size: u32, coef: Fp2, point: &[Fp2]| ZPart {
        slice: Slice { offset, log_size },
        coef,
        point: point.to_vec(),
    };
    let eval_parts = |words: &[Fp], parts: &[ZPart]| -> Fp2 {
        let mut value = Fp2::ZERO;
        for p in parts {
            let width = 1usize << p.slice.log_size;
            for j in 0..width {
                let eq = p.point.iter().enumerate().fold(Fp2::ONE, |w, (i, &x)| {
                    let bit = (j >> (p.point.len() - 1 - i)) & 1;
                    w.mul(if bit == 1 { x } else { Fp2::ONE.sub(x) })
                });
                value = value.add(p.coef.mul(eq).mul_base(words[p.slice.offset + j]));
            }
        }
        value
    };
    let make_masked = |words: &[Fp], masks: &[Fp2], mut parts: Vec<ZPart>, site: usize| -> ZClaim {
        let main = &parts[0];
        let log = main.slice.log_size.min(2);
        let tail = main.point[main.point.len() - log as usize..].to_vec();
        let column = if main.slice.log_size < 2 {
            main.slice.offset % 4
        } else {
            0
        };
        let offset = 16 + 8 * site + column;
        let cm = f(23, 82);
        let val = eval_parts(words, &parts).add(cm.mul(masks[site]));
        parts.push(part(offset, log, cm, &tail));
        parts.push(part(offset + 4, log, cm.mul(Fp2::U), &tail));
        ZClaim { value: val, parts }
    };

    let a_s = super::SourceSchedule::new(2, 4, 2, 3).unwrap();
    let h_s = super::SourceSchedule::new(2, 4, 1, 3).unwrap();
    let a_raw: Vec<Fp> = (0..16).map(|i| Fp::new(1 + i)).collect();
    let mut h_raw: Vec<Fp> = (0..16).map(|i| Fp::new(11 + 2 * i)).collect();
    for base in [8, 12] {
        h_raw[base + 3] = h_raw[base..base + 3]
            .iter()
            .fold(Fp::ZERO, |s, &x| s.add(x))
            .neg();
    }

    let policy = PadPolicy {
        words_per_row: 3,
        sample_count: 3,
    };
    let geometry = Geometry::from_layouts(
        RowUnion::new(a_s.layout(), h_s.layout()).unwrap(),
        policy,
        4,
        8,
        policy,
        4,
    )
    .unwrap();
    let tower = Tower::new(
        geometry,
        Code {
            width: 8,
            policy,
            code_log: 5,
        },
        Code {
            width: 32,
            policy,
            code_log: 6,
        },
    )
    .unwrap();
    let ntt = NttTables::new(6);
    let g = tower.source_geometry();

    let mut c_commit_ref = Coins(ZkRng::new(0x7001, OPENING_PROFILE.as_bytes()));
    let (a_pack_ref, a_masks) = a_s
        .prepare_data_and_site_masks(&a_raw, &mut c_commit_ref)
        .unwrap();
    let (h_pack_ref, h_masks) = h_s
        .prepare_data_and_site_masks(&h_raw, &mut c_commit_ref)
        .unwrap();
    let a_ref = g
        .commit_a_owned_with_committer(a_pack_ref, &ntt, &mut c_commit_ref, &CpuWideOracleCommitter)
        .unwrap();
    let h_ref = g
        .commit_h_owned_with_committer(h_pack_ref, &ntt, &mut c_commit_ref, &CpuWideOracleCommitter)
        .unwrap();

    let mut c_commit_own = Coins(ZkRng::new(0x7001, OPENING_PROFILE.as_bytes()));
    let (a_pack_own, _) = a_s
        .prepare_data_and_site_masks_owned(a_raw.clone(), &mut c_commit_own)
        .unwrap();
    let (h_pack_own, _) = h_s
        .prepare_data_and_site_masks_owned(h_raw.clone(), &mut c_commit_own)
        .unwrap();
    let a_own = g
        .commit_a_owned_with_committer(a_pack_own, &ntt, &mut c_commit_own, &CpuWideOracleCommitter)
        .unwrap();
    let h_own = g
        .commit_h_owned_with_committer(h_pack_own, &ntt, &mut c_commit_own, &CpuWideOracleCommitter)
        .unwrap();
    assert_eq!(&a_own.message()[..a_raw.len()], a_raw.as_slice());
    assert_eq!(&h_own.message()[..h_raw.len()], h_raw.as_slice());
    assert_eq!(a_own.root(), a_ref.root());
    assert_eq!(h_own.root(), h_ref.root());
    assert_eq!(c_commit_own.0.next_u64(), c_commit_ref.0.next_u64());

    let r = [f(6, 9), f(4, 58), f(71, 7)];
    let ac = [
        make_masked(&a_raw, &a_masks, vec![part(2, 1, f(3, 37), &r[..1])], 0),
        make_masked(&a_raw, &a_masks, vec![part(4, 3, f(6, 20), &r)], 1),
    ];
    let hc = [make_masked(
        &h_raw,
        &h_masks,
        vec![
            part(0, 2, f(7, 21), &r[1..]),
            part(4, 2, f(7, 21).mul(Fp2::U), &r[1..]),
        ],
        0,
    )];
    let balance = ZClaim {
        parts: vec![part(8, 2, Fp2::ONE, &[]), part(12, 2, Fp2::U, &[])],
        value: Fp2::ZERO,
    };
    let sc = super::SourceClaims::new(a_s, h_s, &ac, &hc, &balance).unwrap();

    let a_root = a_ref.root();
    let h_root = h_ref.root();
    let tag = HashTag::for_profile("b6b-owned-drop-test-only");
    let mut tr_ref = Transcript::new_tagged(b"owned-vs-borrowed", *tag.transcript_key().unwrap());
    let mut tr_own = Transcript::new_tagged(b"owned-vs-borrowed", *tag.transcript_key().unwrap());
    let mut c_prove_ref = Coins(ZkRng::new(0x7002, OPENING_PROFILE.as_bytes()));
    let mut c_prove_own = Coins(ZkRng::new(0x7002, OPENING_PROFILE.as_bytes()));

    let p_ref = tower
        .prove_attached_with_all_backends(
            &sc,
            &mut tr_ref,
            &a_ref,
            &h_ref,
            &ntt,
            &mut c_prove_ref,
            &CpuWideOracleCommitter,
            &CpuWideRowEncoder,
            &super::CpuRowFoldBackend,
        )
        .unwrap();
    let p_own = tower
        .prove_attached_owned_with_all_backends(
            &sc,
            &mut tr_own,
            a_own,
            h_own,
            &ntt,
            &mut c_prove_own,
            &CpuWideOracleCommitter,
            &CpuWideRowEncoder,
            &super::CpuRowFoldBackend,
        )
        .unwrap();

    assert_eq!(tr_own.state(), tr_ref.state());
    assert_eq!(tr_own.counter(), tr_ref.counter());
    assert_eq!(c_prove_own.0.next_u64(), c_prove_ref.0.next_u64());
    assert_eq!(p_own.first.w2_root, p_ref.first.w2_root);
    assert_eq!(p_own.first.fold.rounds, p_ref.first.fold.rounds);
    assert_eq!(p_own.second.next_root, p_ref.second.next_root);
    assert_eq!(p_own.third.next_root, p_ref.third.next_root);
    assert_eq!(p_own.base.mask_root, p_ref.base.mask_root);
    assert_eq!(p_own.base.message_response, p_ref.base.message_response);
    assert_eq!(p_own.base.pad_response, p_ref.base.pad_response);

    let mut tr_ver = Transcript::new_tagged(b"owned-vs-borrowed", *tag.transcript_key().unwrap());
    tower
        .verify_attached(&sc, &mut tr_ver, a_root, h_root, &p_own, &ntt)
        .unwrap();
    assert_eq!(tr_ver.state(), tr_own.state());
}

#[test]
fn d109_salted_column_tower_round_trip_tamper_and_cross_rule_refusal() {
    use crate::RowUnion;
    use zkp_core::hashtag::LeafRule;
    use zkp_core::pcs::{Slice, ZClaim, ZPart};

    let f = |a: u64, b: u64| Fp2::new(Fp::new(a), Fp::new(b));
    let part = |offset: usize, log_size: u32, coef: Fp2, point: &[Fp2]| ZPart {
        slice: Slice { offset, log_size },
        coef,
        point: point.to_vec(),
    };
    let eval_parts = |words: &[Fp], parts: &[ZPart]| -> Fp2 {
        let mut value = Fp2::ZERO;
        for p in parts {
            let width = 1usize << p.slice.log_size;
            for j in 0..width {
                let eq = p.point.iter().enumerate().fold(Fp2::ONE, |w, (i, &x)| {
                    let bit = (j >> (p.point.len() - 1 - i)) & 1;
                    w.mul(if bit == 1 { x } else { Fp2::ONE.sub(x) })
                });
                value = value.add(p.coef.mul(eq).mul_base(words[p.slice.offset + j]));
            }
        }
        value
    };
    let make_masked = |words: &[Fp], masks: &[Fp2], mut parts: Vec<ZPart>, site: usize| -> ZClaim {
        let main = &parts[0];
        let log = main.slice.log_size.min(2);
        let tail = main.point[main.point.len() - log as usize..].to_vec();
        let column = if main.slice.log_size < 2 {
            main.slice.offset % 4
        } else {
            0
        };
        let offset = 16 + 8 * site + column;
        let cm = f(23, 82);
        let val = eval_parts(words, &parts).add(cm.mul(masks[site]));
        parts.push(part(offset, log, cm, &tail));
        parts.push(part(offset + 4, log, cm.mul(Fp2::U), &tail));
        ZClaim { value: val, parts }
    };

    // OPENING_PROFILE_V2 is distinct from v1 OPENING_PROFILE and derives distinct leaf/node keys.
    assert_ne!(OPENING_PROFILE, OPENING_PROFILE_V2);
    assert_ne!(
        Role::BaseMask.tag_with_rule(LeafRule::TwoStep).leaf_key(),
        Role::BaseMask.tag_with_rule(LeafRule::SaltedColumn).leaf_key()
    );
    assert_eq!(
        Role::BaseMask.tag_with_rule(LeafRule::SaltedColumn).leaf_rule(),
        LeafRule::SaltedColumn
    );

    let a_s = super::SourceSchedule::new(2, 4, 2, 3).unwrap();
    let h_s = super::SourceSchedule::new(2, 4, 1, 3).unwrap();
    let a_raw: Vec<Fp> = (0..16).map(|i| Fp::new(1 + i)).collect();
    let mut h_raw: Vec<Fp> = (0..16).map(|i| Fp::new(11 + 2 * i)).collect();
    for base in [8, 12] {
        h_raw[base + 3] = h_raw[base..base + 3]
            .iter()
            .fold(Fp::ZERO, |s, &x| s.add(x))
            .neg();
    }

    let policy = PadPolicy {
        words_per_row: 3,
        sample_count: 3,
    };
    let mk_tower = || {
        let geometry = Geometry::from_layouts(
            RowUnion::new(a_s.layout(), h_s.layout()).unwrap(),
            policy,
            4,
            8,
            policy,
            4,
        )
        .unwrap();
        Tower::new(
            geometry,
            Code {
                width: 8,
                policy,
                code_log: 5,
            },
            Code {
                width: 32,
                policy,
                code_log: 6,
            },
        )
        .unwrap()
    };
    let tower_v1 = mk_tower();
    let tower_v2 = mk_tower().with_leaf_rule(LeafRule::SaltedColumn);
    let ntt = NttTables::new(6);
    let g1 = tower_v1.source_geometry();
    let g2 = tower_v2.source_geometry();

    let mut c_commit_v1 = Coins(ZkRng::new(0x7101, OPENING_PROFILE_V2.as_bytes()));
    let (a_pack_v1, a_masks) = a_s
        .prepare_data_and_site_masks(&a_raw, &mut c_commit_v1)
        .unwrap();
    let (h_pack_v1, h_masks) = h_s
        .prepare_data_and_site_masks(&h_raw, &mut c_commit_v1)
        .unwrap();
    let a_v1 = g1
        .commit_a_owned_with_committer(a_pack_v1, &ntt, &mut c_commit_v1, &CpuWideOracleCommitter)
        .unwrap();
    let h_v1 = g1
        .commit_h_owned_with_committer(h_pack_v1, &ntt, &mut c_commit_v1, &CpuWideOracleCommitter)
        .unwrap();

    let mut c_commit_v2 = Coins(ZkRng::new(0x7101, OPENING_PROFILE_V2.as_bytes()));
    let (a_pack_v2, _) = a_s
        .prepare_data_and_site_masks(&a_raw, &mut c_commit_v2)
        .unwrap();
    let (h_pack_v2, _) = h_s
        .prepare_data_and_site_masks(&h_raw, &mut c_commit_v2)
        .unwrap();
    let a_v2 = g2
        .commit_a_owned_with_committer(a_pack_v2, &ntt, &mut c_commit_v2, &CpuWideOracleCommitter)
        .unwrap();
    let h_v2 = g2
        .commit_h_owned_with_committer(h_pack_v2, &ntt, &mut c_commit_v2, &CpuWideOracleCommitter)
        .unwrap();

    // Exact RNG stream parity between TwoStep and SaltedColumn, with distinct commitment roots.
    assert_eq!(c_commit_v2.0.next_u64(), c_commit_v1.0.next_u64());
    assert_ne!(a_v2.root(), a_v1.root());
    assert_ne!(h_v2.root(), h_v1.root());

    let r = [f(6, 9), f(4, 58), f(71, 7)];
    let ac = [
        make_masked(&a_raw, &a_masks, vec![part(2, 1, f(3, 37), &r[..1])], 0),
        make_masked(&a_raw, &a_masks, vec![part(4, 3, f(6, 20), &r)], 1),
    ];
    let hc = [make_masked(
        &h_raw,
        &h_masks,
        vec![
            part(0, 2, f(7, 21), &r[1..]),
            part(4, 2, f(7, 21).mul(Fp2::U), &r[1..]),
        ],
        0,
    )];
    let balance = ZClaim {
        parts: vec![part(8, 2, Fp2::ONE, &[]), part(12, 2, Fp2::U, &[])],
        value: Fp2::ZERO,
    };
    let sc = super::SourceClaims::new(a_s, h_s, &ac, &hc, &balance).unwrap();

    let tag = HashTag::for_profile("hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/3");
    let mut tr_prove_v1 = Transcript::new_tagged(b"salted-tower", *tag.transcript_key().unwrap());
    let mut c_prove_v1 = Coins(ZkRng::new(0x7102, OPENING_PROFILE.as_bytes()));
    let proof_v1 = tower_v1
        .prove_attached_with_all_backends(
            &sc,
            &mut tr_prove_v1,
            &a_v1,
            &h_v1,
            &ntt,
            &mut c_prove_v1,
            &CpuWideOracleCommitter,
            &CpuWideRowEncoder,
            &super::CpuRowFoldBackend,
        )
        .unwrap();

    let mut tr_prove = Transcript::new_tagged(b"salted-tower", *tag.transcript_key().unwrap());
    let mut c_prove = Coins(ZkRng::new(0x7102, OPENING_PROFILE_V2.as_bytes()));
    let proof_v2 = tower_v2
        .prove_attached_with_all_backends(
            &sc,
            &mut tr_prove,
            &a_v2,
            &h_v2,
            &ntt,
            &mut c_prove,
            &CpuWideOracleCommitter,
            &CpuWideRowEncoder,
            &super::CpuRowFoldBackend,
        )
        .unwrap();

    // Positive verification under v2
    let mut tr_ver = Transcript::new_tagged(b"salted-tower", *tag.transcript_key().unwrap());
    tower_v2
        .verify_attached(&sc, &mut tr_ver, a_v2.root(), h_v2.root(), &proof_v2, &ntt)
        .unwrap();
    assert_eq!(tr_ver.state(), tr_prove.state());

    // Cross-rule refusal in both directions: v2 proof under v1 tower AND v1 proof under v2 tower must fail
    let mut tr_cross = Transcript::new_tagged(b"salted-tower", *tag.transcript_key().unwrap());
    assert!(tower_v1
        .verify_attached(&sc, &mut tr_cross, a_v2.root(), h_v2.root(), &proof_v2, &ntt)
        .is_err());
    let mut tr_cross_rev = Transcript::new_tagged(b"salted-tower", *tag.transcript_key().unwrap());
    assert!(tower_v2
        .verify_attached(&sc, &mut tr_cross_rev, a_v1.root(), h_v1.root(), &proof_v1, &ntt)
        .is_err());

    // Tamper refusal: mutating an opened column word, salt, or path node must fail
    let mut bad_word = proof_v2.clone();
    bad_word.first.old_columns[0].a.words[0] = bad_word.first.old_columns[0].a.words[0].add(Fp::ONE);
    let mut tr_bad_w = Transcript::new_tagged(b"salted-tower", *tag.transcript_key().unwrap());
    assert!(tower_v2
        .verify_attached(&sc, &mut tr_bad_w, a_v2.root(), h_v2.root(), &bad_word, &ntt)
        .is_err());

    let mut bad_salt = proof_v2.clone();
    bad_salt.first.old_columns[0].a.salt[0] ^= 1;
    let mut tr_bad_s = Transcript::new_tagged(b"salted-tower", *tag.transcript_key().unwrap());
    assert!(tower_v2
        .verify_attached(&sc, &mut tr_bad_s, a_v2.root(), h_v2.root(), &bad_salt, &ntt)
        .is_err());

    let mut bad_path = proof_v2.clone();
    bad_path.first.old_columns[0].a.path[0][0] ^= 1;
    let mut tr_bad_p = Transcript::new_tagged(b"salted-tower", *tag.transcript_key().unwrap());
    assert!(tower_v2
        .verify_attached(&sc, &mut tr_bad_p, a_v2.root(), h_v2.root(), &bad_path, &ntt)
        .is_err());
}
