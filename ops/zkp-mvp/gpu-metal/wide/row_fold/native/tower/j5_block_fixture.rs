//! Small attached block fixture shared by the J5 exporter and the codec drift test.

use super::{Code, Coins, Geometry, PadPolicy, RowUnion, SourceClaims, SourceSchedule, Tower, TowerProof};
use zkp_core::{
    field::{Fp, Fp2}, hashtag::HashTag, ntt::NttTables,
    pcs::{Slice, ZClaim, ZPart}, transcript::Transcript,
};

pub(super) struct BlockFixture {
    pub(super) tower: Tower,
    pub(super) proof: TowerProof,
    pub(super) claims: SourceClaims,
    pub(super) balance: ZClaim,
    pub(super) a_s: SourceSchedule,
    pub(super) h_s: SourceSchedule,
    pub(super) ac: [ZClaim; 2],
    pub(super) hc: [ZClaim; 1],
    pub(super) ntt: NttTables,
    pub(super) outer: Transcript,
    pub(super) a_root: [u8; 32],
    pub(super) h_root: [u8; 32],
}

fn f(a: u64, b: u64) -> Fp2 {
    Fp2::new(Fp::new(a), Fp::new(b))
}

fn part(offset: usize, log_size: u32, coef: Fp2, point: &[Fp2]) -> ZPart {
    ZPart { slice: Slice { offset, log_size }, coef, point: point.to_vec() }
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
    let column = if main.slice.log_size < 2 { main.slice.offset % 4 } else { 0 };
    let offset = 16 + 8 * site + column;
    let cm = f(23, 82);
    parts.push(part(offset, log, cm, &tail));
    parts.push(part(offset + 4, log, cm.mul(Fp2::U), &tail));
    ZClaim { value: native_value(message, &parts), parts }
}

pub(super) fn block() -> BlockFixture {
    let a_s = SourceSchedule::new(2, 4, 2, 3).unwrap();
    let h_s = SourceSchedule::new(2, 4, 1, 3).unwrap();
    let a_native = (0..40).map(|i| Fp::new(1 + i)).collect::<Vec<_>>();
    let mut h_native = (0..32).map(|i| Fp::new(11 + 2 * i)).collect::<Vec<_>>();
    for base in [8, 12] {
        h_native[base + 3] = h_native[base..base + 3].iter().fold(Fp::ZERO, |s, &x| s.add(x)).neg();
    }
    let mut a_scratch = a_native;
    let mut coins = Coins::from_os().unwrap();
    let a_words = a_s.prepare_prover(&mut a_scratch, &mut coins).unwrap();
    let h_words = h_s.prepare_prover(&mut h_native, &mut coins).unwrap();
    let r = [f(6, 9), f(4, 58), f(71, 7)];
    let ac = [
        masked(&a_scratch, vec![part(2, 1, f(3, 37), &r[..1])], 0),
        masked(&a_scratch, vec![part(4, 3, f(6, 20), &r)], 1),
    ];
    let hc = [masked(&h_native, vec![part(0, 2, f(7, 21), &r[1..]), part(4, 2, f(7, 21).mul(Fp2::U), &r[1..])], 0)];
    let balance = ZClaim { parts: vec![part(8, 2, Fp2::ONE, &[]), part(12, 2, Fp2::U, &[])], value: Fp2::ZERO };
    let claims = SourceClaims::new(a_s, h_s, &ac, &hc, &balance).unwrap();
    let policy = PadPolicy { words_per_row: 3, sample_count: 3 };
    let geometry =
        Geometry::from_layouts(RowUnion::new(a_s.layout(), h_s.layout()).unwrap(), policy, 4, 8, policy, 4).unwrap();
    let tower = Tower::new(geometry, Code { width: 8, policy, code_log: 5 }, Code { width: 32, policy, code_log: 6 })
        .unwrap()
        .allow_zero_draws();
    let ntt = NttTables::new(6);
    let g = tower.source_geometry();
    let a = g.commit_a_owned(a_words, &ntt, &mut coins).unwrap();
    let h = g.commit_h_owned(h_words, &ntt, &mut coins).unwrap();
    let tag = HashTag::for_profile("b6b-attachment-test-only");
    let mut tr = Transcript::new_tagged(b"b6b-attachment-fixture", *tag.transcript_key().unwrap());
    tr.absorb(b"A", &a.root());
    let _ = tr.challenge_fp2();
    tr.absorb(b"H", &h.root());
    let _ = tr.challenge_fp2();
    let outer = Transcript::clone_state(&tr);
    let mut pr = Transcript::clone_state(&tr);
    let proof = tower.prove_attached(&claims, &mut pr, &a, &h, &ntt, &mut coins).unwrap();
    let (a_root, h_root) = (a.root(), h.root());
    BlockFixture { tower, proof, claims, balance, a_s, h_s, ac, hc, ntt, outer, a_root, h_root }
}
