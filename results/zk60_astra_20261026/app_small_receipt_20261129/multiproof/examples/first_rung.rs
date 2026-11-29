//! Component measurement. Installed mode uses all 111 A and 44 H sites and
//! the installed candidate's allocation sizes, with generated message words.

use astra_column_multiproof::wide::{FirstWire, TowerWire};
use zk60_b6b_opening_dev::row_fold::{
    native::{Code, Coins, Geometry, Tower},
    Batch, PadPolicy, Published,
};
use zk60_b6b_opening_dev::{Claim, EvalSite, Layout, LogicalPart, RowUnion};
use zkp_core::{
    field::{Fp, Fp2},
    hashtag::HashTag,
    ntt::NttTables,
    transcript::Transcript,
};

fn data(
    n: usize,
    len: usize,
    sites: usize,
    balance: bool,
    coins: &mut Coins,
) -> (Layout, Vec<Claim>, Vec<Fp>) {
    let layout = Layout::new(n as u32, len, sites).unwrap();
    let range: Vec<_> = (0..sites)
        .map(|i| {
            [LogicalPart {
                offset: (i * 313) % len,
                log: 0,
                coefficient: Fp2::ONE,
                point: Some(&[]),
            }]
        })
        .collect();
    let sites: Vec<_> = range
        .iter()
        .enumerate()
        .map(|(ordinal, parts)| EvalSite {
            ordinal,
            parts,
            mask_coefficient: Fp2::new(Fp::new(ordinal as u64 + 1), Fp::ONE),
        })
        .collect();
    let mut claims = layout.eval_claims(&sites).unwrap();
    if balance {
        claims.push(
            layout
                .data_claim(
                    &[LogicalPart {
                        offset: 0,
                        log: 0,
                        coefficient: Fp2::ONE,
                        point: None,
                    }],
                    false,
                )
                .unwrap(),
        );
    }
    let words = (0..len).map(|i| Fp::new((i % 509) as u64)).collect();
    let masks: Vec<_> = (0..sites.len())
        .map(|_| [coins.base(), coins.base()])
        .collect();
    let words = layout.pack_owned(words, &masks, || coins.base()).unwrap();
    (layout, claims, words)
}

fn published<'a>(claims: &'a [Claim], words: &[Fp]) -> Vec<Published<'a>> {
    claims
        .iter()
        .map(|claim| Published {
            claim,
            value: claim.evaluate(words).unwrap(),
            weight: Fp2::ONE,
        })
        .collect()
}

fn main() {
    let mode = std::env::args().nth(1).expect("small or installed");
    let (width_log, a_len, h_len, a_sites, h_sites, q, depth, w2_width, w2_q, w2_depth) =
        match mode.as_str() {
            "small" => (3, 18, 9, 2, 1, 3, 4, 8, 2, 4),
            "installed" => (
                20,
                2280 * 16384,
                2516 * 16384,
                111,
                44,
                275,
                21,
                1 << 15,
                120,
                20,
            ),
            _ => panic!("unknown measurement geometry"),
        };
    let mut coins = Coins::from_os().unwrap();
    let (a_shape, a_claims, a_words) = data(width_log, a_len, a_sites, false, &mut coins);
    let (h_shape, h_claims, h_words) = data(width_log, h_len, h_sites, true, &mut coins);
    let union = RowUnion::new(a_shape, h_shape).unwrap();
    let mut a = published(&a_claims, &a_words);
    let mut h = published(&h_claims, &h_words);
    let source = PadPolicy {
        sample_count: q,
        words_per_row: q,
    };
    let next = PadPolicy {
        sample_count: w2_q,
        words_per_row: w2_q,
    };
    let g = Geometry::new(
        &Batch::new(union, &a, &h).unwrap(),
        source,
        depth,
        w2_width,
        next,
        w2_depth,
    )
    .unwrap();
    let complete = match std::env::args().nth(2).as_deref() {
        None => false,
        Some("tower") => true,
        _ => panic!("optional component selector must be tower"),
    };
    let (mid_width, mid_q, mid_depth, end_width, end_q, end_depth) = match mode.as_str() {
        "installed" => (1024, 120, 15, 2048, 120, 16),
        _ => (8, 3, 5, 32, 3, 6),
    };
    let code = |width, q, code_log| Code {
        width,
        policy: PadPolicy {
            sample_count: q,
            words_per_row: q,
        },
        code_log,
    };
    let tower = Tower::new(
        g,
        code(mid_width, mid_q, mid_depth),
        code(end_width, end_q, end_depth),
    )
    .unwrap();
    let g = tower.source_geometry();
    let ntt = NttTables::new(depth.max(mid_depth).max(end_depth).max(w2_depth));
    let tag = HashTag::for_profile("astra-b6b-first-rung-measurement/1");
    let mut tr = Transcript::new_tagged(b"component-fixture", *tag.transcript_key().unwrap());
    let a_commit = g.commit_a(&a_words, &ntt, &mut coins).unwrap();
    tr.absorb(b"a-root", &a_commit.root());
    let h_commit = g.commit_h(&h_words, &ntt, &mut coins).unwrap();
    tr.absorb(b"h-root", &h_commit.root());
    for claim in a.iter().chain(&h) {
        tr.absorb_fp2(b"published-value", &[claim.value]);
    }
    for claim in a.iter_mut().chain(&mut h) {
        claim.weight = tr.challenge_fp2();
    }
    let mut parent = [0; 32];
    for chunk in parent.chunks_exact_mut(16) {
        chunk.copy_from_slice(&tr.challenge_fp2().to_bytes());
    }
    let batch = Batch::new(union, &a, &h).unwrap();
    let wire = FirstWire::new(g);
    if complete {
        let measure = std::time::Instant::now();
        let proof = tower
            .prove(&batch, parent, &a_commit, &h_commit, &ntt, &mut coins)
            .unwrap();
        let prove_secs = measure.elapsed().as_secs_f64();
        let first_bytes = wire
            .encode(&proof.first, &a_commit.root(), &h_commit.root())
            .unwrap()
            .len();
        let transport = TowerWire::new(&tower);
        let encoded = transport
            .encode(&proof, &a_commit.root(), &h_commit.root())
            .unwrap();
        let decoded = transport
            .decode(&encoded, &a_commit.root(), &h_commit.root())
            .unwrap();
        let verify = |p| tower.verify(&batch, parent, a_commit.root(), h_commit.root(), p, &ntt);
        let replay_time = std::time::Instant::now();
        verify(&decoded).unwrap();
        let verify_secs = replay_time.elapsed().as_secs_f64();
        assert_eq!(
            encoded,
            transport
                .encode(&decoded, &a_commit.root(), &h_commit.root())
                .unwrap()
        );
        let mut changed = encoded.clone();
        *changed.last_mut().unwrap() ^= 1;
        let bad_mask = transport
            .decode(&changed, &a_commit.root(), &h_commit.root())
            .unwrap();
        assert!(verify(&bad_mask).is_err());
        assert!(transport
            .decode(
                &encoded[..encoded.len() - 1],
                &a_commit.root(),
                &h_commit.root()
            )
            .is_err());
        changed.push(0);
        assert!(transport
            .decode(&changed, &a_commit.root(), &h_commit.root())
            .is_err());
        let first_plain = 32 + 16 + 32 * proof.first.fold.rounds.len() + q * g.old_position_bytes();
        let native_bytes = tower.ordinary_payload_bytes() as usize;
        assert_eq!(encoded.len(), native_bytes - first_plain + first_bytes + 12);
        println!("{{\"geometry\":\"{mode}\",\"a_rows\":{},\"h_rows\":{},\"query_count\":{q},\"ordinary_payload_bytes\":{native_bytes},\"first_wire_bytes\":{first_bytes},\"tower_wire_bytes\":{},\"verified_complete_tower\":true,\"tamper_controls\":3,\"prove_s\":{prove_secs:.3},\"verify_s\":{verify_secs:.3}}}", a_shape.rows(), h_shape.rows(), encoded.len());
        return;
    }
    let (rung, _next) = g
        .prove_first(&batch, parent, &a_commit, &h_commit, &ntt, &mut coins)
        .unwrap();
    let encoded = wire
        .encode(&rung, &a_commit.root(), &h_commit.root())
        .unwrap();
    let decoded = wire
        .decode(&encoded, &a_commit.root(), &h_commit.root())
        .unwrap();
    assert_eq!(
        encoded,
        wire.encode(&decoded, &a_commit.root(), &h_commit.root())
            .unwrap()
    );
    let replay = |r| {
        g.replay_first(&batch, parent, a_commit.root(), h_commit.root(), r)
            .unwrap()
    };
    let old = replay(&rung);
    let restored = replay(&decoded);
    assert_eq!(old.root(), restored.root());
    assert_eq!(old.scalar_target(), restored.scalar_target());
    assert_eq!(
        old.transcript().challenge_fp2(),
        restored.transcript().challenge_fp2()
    );
    assert_eq!(old.generators().len(), q);
    let mut reordered = decoded.clone();
    if let Some(different) = reordered
        .old_columns
        .iter()
        .position(|x| x.at != reordered.old_columns[0].at)
    {
        reordered.old_columns.swap(0, different);
        assert!(g
            .replay_first(&batch, parent, a_commit.root(), h_commit.root(), &reordered)
            .is_err());
    }
    assert!(wire
        .decode(
            &encoded[..encoded.len() - 1],
            &a_commit.root(),
            &h_commit.root()
        )
        .is_err());
    let full = 8 + 32 + 16 + rung.fold.rounds.len() * 32 + q * g.old_position_bytes();
    println!("{{\"geometry\":\"{mode}\",\"a_rows\":{},\"h_rows\":{},\"query_count\":{q},\"full_path_bytes\":{full},\"compact_bytes\":{},\"replayed_first_rung\":true}}",
             a_shape.rows(), h_shape.rows(), encoded.len());
}
