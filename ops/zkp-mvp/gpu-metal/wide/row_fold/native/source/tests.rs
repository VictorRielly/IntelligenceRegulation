use super::*;
use crate::row_fold::{
    native::{Code, Geometry, Tower},
    PadPolicy,
};
use zkp_core::{ntt::NttTables, pcs::Slice};

fn f(a: u64, b: u64) -> Fp2 {
    Fp2::new(Fp::new(a), Fp::new(b))
}

fn part(offset: usize, log_size: u32, coef: Fp2, point: &[Fp2]) -> ZPart {
    ZPart {
        slice: Slice { offset, log_size },
        coef,
        point: point.to_vec(),
    }
}

fn native_value(message: &[Fp], parts: &[ZPart]) -> Fp2 {
    let mut value = Fp2::ZERO;
    for p in parts {
        let width = 1usize << p.slice.log_size;
        for j in 0..width {
            let eq = p.point.iter().enumerate().fold(Fp2::ONE, |w, (i, &x)| {
                let bit = j >> (p.point.len() - 1 - i) & 1;
                w.mul(if bit == 1 { x } else { Fp2::ONE.sub(x) })
            });
            value = value.add(p.coef.mul(eq).mul_base(message[p.slice.offset + j]));
        }
    }
    value
}

fn masked(message: &[Fp], mut parts: Vec<ZPart>, site: usize) -> ZClaim {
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
    parts.push(part(offset, log, cm, &tail));
    parts.push(part(offset + 4, log, cm.mul(Fp2::U), &tail));
    ZClaim {
        value: native_value(message, &parts),
        parts,
    }
}

fn outer() -> Transcript {
    let tag = HashTag::for_profile("b6b-attachment-test-only");
    Transcript::new_tagged(b"b6b-attachment-fixture", *tag.transcript_key().unwrap())
}

#[test]
fn native_claim_schedule_and_attached_tower_preserve_values_and_chain_state() {
    let a_s = SourceSchedule::new(2, 4, 2, 3).unwrap();
    let h_s = SourceSchedule::new(2, 4, 1, 3).unwrap();
    let a_native = (0..40).map(|i| Fp::new(1 + i)).collect::<Vec<_>>();
    let mut h_native = (0..32).map(|i| Fp::new(11 + 2 * i)).collect::<Vec<_>>();
    for base in [8, 12] {
        h_native[base + 3] = h_native[base..base + 3]
            .iter()
            .fold(Fp::ZERO, |s, &x| s.add(x))
            .neg();
    }
    let mut a_scratch = a_native;
    let mut coins = Coins::from_os().unwrap();
    let a_prox = a_scratch[32..].to_vec();
    let h_prox = h_native[24..].to_vec();
    let a_words = a_s.prepare_prover(&mut a_scratch, &mut coins).unwrap();
    let h_words = h_s.prepare_prover(&mut h_native, &mut coins).unwrap();
    assert_eq!(a_scratch[32..], a_prox);
    assert_eq!(h_native[24..], h_prox);
    assert_eq!(a_scratch[..16], a_words[..16]);
    assert_eq!(h_native[..16], h_words[..16]);
    let r = [f(6, 9), f(4, 58), f(71, 7)];
    let ac = [
        masked(&a_scratch, vec![part(2, 1, f(3, 37), &r[..1])], 0),
        masked(&a_scratch, vec![part(4, 3, f(6, 20), &r)], 1),
    ];
    let hc = [masked(
        &h_native,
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
    assert_eq!(native_value(&h_native, &balance.parts), Fp2::ZERO);
    let claims = SourceClaims::new(a_s, h_s, &ac, &hc, &balance).unwrap();
    for (got, c) in claims.a.iter().zip(&ac) {
        assert_eq!(got.evaluate(&a_words).unwrap(), c.value);
    }
    assert_eq!(claims.h[0].evaluate(&h_words).unwrap(), hc[0].value);
    assert_eq!(claims.h[1].evaluate(&h_words).unwrap(), Fp2::ZERO);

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
    let owned_words = a_words.len();
    let a: crate::row_fold::native::CommittedSource<'static> =
        g.commit_a_owned(a_words, &ntt, &mut coins).unwrap();
    assert!(a.owned_host_bytes() >= owned_words * 8);
    let mut tr = outer();
    tr.absorb(b"A", &a.root());
    let _logup = tr.challenge_fp2();
    let h = g.commit_h_owned(h_words, &ntt, &mut coins).unwrap();
    tr.absorb(b"H", &h.root());
    let _slot = tr.challenge_fp2();
    let mut pr = Transcript::clone_state(&tr);
    let mut replay = Transcript::clone_state(&tr);
    let proof = tower
        .prove_attached(&claims, &mut pr, &a, &h, &ntt, &mut coins)
        .unwrap();
    tower
        .verify_attached(&claims, &mut replay, a.root(), h.root(), &proof, &ntt)
        .unwrap();
    assert_eq!(
        (pr.state(), pr.counter()),
        (replay.state(), replay.counter())
    );
    assert_eq!(pr.counter(), tr.counter() + 4);
    assert_eq!(pr.challenge_fp2(), replay.challenge_fp2());

    struct Passthrough;
    impl zkp_core::transcript::RoundMask for Passthrough {
        fn mask_round(&mut self, sums: &[Fp2]) -> Vec<Fp2> { sums.to_vec() }
        fn note_challenge(&mut self, _: Fp2) {}
    }
    let mut active = Transcript::clone_state(&tr);
    active.set_masker(Box::new(Passthrough));
    let checkpoint = (active.state(), active.counter(), active.fs_key());
    assert!(matches!(tower.prove_attached(&claims, &mut active, &a, &h, &ntt, &mut coins), Err(Error::CallerState)));
    assert!(matches!(tower.verify_attached(&claims, &mut active, a.root(), h.root(), &proof, &ntt), Err(Error::CallerState)));
    assert_eq!((active.state(), active.counter(), active.fs_key()), checkpoint);
    assert!(active.take_masker().0.is_some());
    assert!(Transcript::try_clone_state(&active).is_some());

    let mut bad = proof.clone();
    bad.base.columns[0].data.path[0][0] ^= 1;
    let checkpoint = (tr.state(), tr.counter());
    assert!(tower
        .verify_attached(&claims, &mut tr, a.root(), h.root(), &bad, &ntt)
        .is_err());
    assert_eq!((tr.state(), tr.counter()), checkpoint);

    let mut bad = ac.clone();
    let index = bad[0].parts.len() - 1;
    bad[0].parts[index].coef = Fp2::ONE;
    assert!(SourceClaims::new(a_s, h_s, &bad, &hc, &balance).is_err());
    let mut bad = ac.clone();
    bad[1] = bad[0].clone(); // Duplicates one admitted site and drops another.
    assert!(SourceClaims::new(a_s, h_s, &bad, &hc, &balance).is_err());
    let mut bad = balance.clone();
    bad.parts[0].slice.offset = 16; // The first cell is off the trusted H prefix.
    assert!(SourceClaims::new(a_s, h_s, &ac, &hc, &bad).is_err());
    let mut legacy = Transcript::new(b"untagged legacy");
    assert!(matches!(
        claims.bind(&mut legacy, a.root(), h.root()),
        Err(Error::Geometry)
    ));
}


#[test]
fn compact_preparation_preserves_packed_words_and_draw_order() {
    let plan = SourceSchedule::new(2, 4, 3, 3).unwrap();
    let mut old_data = (0..48).map(|i| Fp::new(1 + i)).collect::<Vec<_>>();
    let mut old_coins = Coins(zkp_core::rng::ZkRng::new(19, b"compact-mask-parity-test"));
    let mut compact_coins = Coins(zkp_core::rng::ZkRng::new(19, b"compact-mask-parity-test"));
    let (new, masks) = plan.prepare_data_and_site_masks(&old_data[..16], &mut compact_coins).unwrap();
    let old = plan.prepare_prover(&mut old_data, &mut old_coins).unwrap();
    assert_eq!(old, new);
    assert_eq!(old_coins.extension(), compact_coins.extension());
    assert_eq!(masks.len(), 3);
    for (i, m) in masks.iter().enumerate() {
        assert_eq!(&old_data[16+8*i..20+8*i], &[m.c0; 4]);
        assert_eq!(&old_data[20+8*i..24+8*i], &[m.c1; 4]);
    }
}
