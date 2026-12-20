use crate::batch_claims::{bind_claims, ClaimKind, ClaimLayout, ClaimRefusal, ClaimTerm, SourceClaim};
use crate::field::{Fp, Fp2};
use crate::{Digest, StepHash, Transcript};

struct FixedDraw;

impl StepHash for FixedDraw {
    fn digest(&self, _key: Option<Digest>, bytes: &[u8]) -> Digest {
        let mut out = [0; 32];
        if bytes.get(32..39) == Some(b"squeeze") {
            out[0] = bytes[39].wrapping_add(1);
        } else {
            out[0] = bytes.last().copied().unwrap_or(0);
        }
        out
    }
}

fn pair(x: u64) -> Fp2 {
    Fp2::new(Fp::new(x), Fp::ZERO)
}

const LAYOUT: ClaimLayout = ClaimLayout {
    width_log: 3, message_words: 6, eval_sites: 1, rows: 1, capacity_words: 8,
};

#[test]
fn a_then_h_then_balance_weighted_with_h_rows_shifted() {
    let a_terms = vec![ClaimTerm { row: 0, column: 2, log: 0, coefficient: pair(7), point: None }];
    let h_terms = vec![ClaimTerm { row: 0, column: 3, log: 0, coefficient: pair(8), point: None }];
    let balance = vec![ClaimTerm { row: 0, column: 5, log: 1, coefficient: pair(9), point: None }];
    let a = [SourceClaim { layout: LAYOUT, kind: ClaimKind::Site(0), value: pair(4), terms: a_terms }];
    let h = [
        SourceClaim { layout: LAYOUT, kind: ClaimKind::Site(0), value: pair(5), terms: h_terms },
        SourceClaim { layout: LAYOUT, kind: ClaimKind::Sum, value: Fp2::ZERO, terms: balance },
    ];
    let outer = Transcript { state: [10; 32], counter: 0, key: Some([3; 32]) };
    let (trial, _, batch) =
        bind_claims(&FixedDraw, &outer, [5; 32], [11; 32], [12; 32], LAYOUT, LAYOUT, &a, &h, true)
            .expect("source batch");
    assert_eq!(trial.counter, 3);
    assert_eq!(trial.key, outer.key);
    assert_eq!(outer.counter, 0);
    assert_eq!(batch.extent, 2);
    assert_eq!(batch.rounds, 1);
    assert_eq!(batch.target, pair(14));
    let weighted: Vec<_> = batch.terms.iter().map(|t| (t.row, t.column, t.len, t.coefficient)).collect();
    assert_eq!(weighted, [(0, 2, 1, pair(7)), (1, 3, 1, pair(16)), (1, 5, 2, pair(27))]);
}

#[test]
fn missing_key_and_wrong_balance_refuse() {
    let outer = Transcript { state: [10; 32], counter: 0, key: None };
    let run = bind_claims(&FixedDraw, &outer, [5; 32], [11; 32], [12; 32], LAYOUT, LAYOUT, &[], &[], true);
    assert_eq!(run.err(), Some(ClaimRefusal::Geometry));

    let a = [SourceClaim { layout: LAYOUT, kind: ClaimKind::Site(0), value: pair(4), terms: Vec::new() }];
    let h = [
        SourceClaim { layout: LAYOUT, kind: ClaimKind::Site(0), value: pair(5), terms: Vec::new() },
        SourceClaim { layout: LAYOUT, kind: ClaimKind::Sum, value: pair(1), terms: Vec::new() },
    ];
    let outer = Transcript { state: [10; 32], counter: 0, key: Some([3; 32]) };
    let run = bind_claims(&FixedDraw, &outer, [5; 32], [11; 32], [12; 32], LAYOUT, LAYOUT, &a, &h, true);
    assert_eq!(run.err(), Some(ClaimRefusal::ClaimSchedule));
}

struct ZeroDraw;

impl StepHash for ZeroDraw {
    fn digest(&self, _key: Option<Digest>, _bytes: &[u8]) -> Digest {
        [0; 32]
    }
}

#[test]
fn installed_policy_accepts_zero_draws() {
    let a = [SourceClaim { layout: LAYOUT, kind: ClaimKind::Site(0), value: pair(4), terms: Vec::new() }];
    let h = [
        SourceClaim { layout: LAYOUT, kind: ClaimKind::Site(0), value: pair(5), terms: Vec::new() },
        SourceClaim { layout: LAYOUT, kind: ClaimKind::Sum, value: Fp2::ZERO, terms: Vec::new() },
    ];
    let outer = Transcript { state: [10; 32], counter: 7, key: Some([3; 32]) };
    let (trial, _, batch) =
        bind_claims(&ZeroDraw, &outer, [5; 32], [11; 32], [12; 32], LAYOUT, LAYOUT, &a, &h, true)
            .expect("revision 2 allows zero");
    assert_eq!(trial.counter, 10);
    assert_eq!(batch.target, Fp2::ZERO);
    assert_eq!(outer.counter, 7);
    let legacy =
        bind_claims(&ZeroDraw, &outer, [5; 32], [11; 32], [12; 32], LAYOUT, LAYOUT, &a, &h, false);
    assert_eq!(legacy.err(), Some(ClaimRefusal::DegenerateChallenge));
}

#[test]
fn native_schedule_refuses_a_repeated_site() {
    let a_layout = ClaimLayout { eval_sites: 2, rows: 2, capacity_words: 16, ..LAYOUT };
    let a = [
        SourceClaim { layout: a_layout, kind: ClaimKind::Site(0), value: pair(4), terms: Vec::new() },
        SourceClaim { layout: a_layout, kind: ClaimKind::Site(0), value: pair(5), terms: Vec::new() },
    ];
    let h = [
        SourceClaim { layout: LAYOUT, kind: ClaimKind::Site(0), value: pair(5), terms: Vec::new() },
        SourceClaim { layout: LAYOUT, kind: ClaimKind::Sum, value: Fp2::ZERO, terms: Vec::new() },
    ];
    let outer = Transcript { state: [10; 32], counter: 7, key: Some([3; 32]) };
    let result = bind_claims(
        &FixedDraw, &outer, [5; 32], [11; 32], [12; 32], a_layout, LAYOUT, &a, &h, true,
    );
    assert_eq!(result.err(), Some(ClaimRefusal::ClaimSchedule));
    assert_eq!(outer.counter, 7);
}
