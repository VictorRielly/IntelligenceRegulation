use cpu_merkle_authenticate::MerkleHash;

use crate::field::{Fp, Fp2};
use crate::first_bat::OutgoingBatch;
use crate::first_fold::Shape;
use crate::later_rung::{replay_later, replay_to_base, DecodedLater, Opened, Refusal, Transition};
use crate::old_columns::{AuthShape, Column};
use crate::{Digest, StepHash, Transcript};

struct FixtureHash;

impl StepHash for FixtureHash {
    fn digest(&self, _: Option<Digest>, bytes: &[u8]) -> Digest {
        let mut out = [0; 32];
        if bytes.len() == 47 && &bytes[32..39] == b"squeeze" {
            out[0] = 2;
        }
        out
    }
}

impl MerkleHash for FixtureHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        let mut out = [0; 32];
        let prefix = key.map_or(0, |key| key[0]);
        out[0] = bytes.iter().fold(prefix, |sum, byte| sum.wrapping_add(*byte));
        out
    }
}

fn real(word: u64) -> Fp2 {
    Fp2::new(Fp(word), Fp::ZERO)
}

fn geometry(width: usize, next_rows: usize, next_width: usize) -> Transition {
    Transition {
        source: Shape { rows: 2, width, pads: 2, checks: 1, code_log: 3 },
        next: Shape { rows: next_rows, width: next_width, pads: 2, checks: 1, code_log: 3 },
        auth: AuthShape { domain: 8, rows: 2, depth: 3, leaf: [1; 32], node: None },
        row_vars: 1,
        max_log: 3,
    }
}

fn proof(mask: u64) -> DecodedLater {
    DecodedLater {
        next_root: [8; 32],
        mask_sum: real(mask),
        rounds: vec![(Fp2::ZERO, Fp2::ZERO)],
        columns: vec![Opened {
            at: 2,
            column: Column { words: vec![3, 0, 4, 0, 5, 0], salt: [0; 32], path: vec![[0; 32]; 3] },
        }],
    }
}

fn start() -> OutgoingBatch {
    OutgoingBatch {
        rows: 2,
        width: 4,
        weights: (1..=8).map(real).collect(),
        target: real(7),
        tr: Transcript { state: [0; 32], counter: 0, key: Some([4; 32]) },
        allow_zero: false,
    }
}

#[test]
fn both_later_transitions_preserve_coefficients_targets_and_draw_order() {
    let first = geometry(4, 2, 8);
    let second = geometry(8, 1, 32);
    let mut root = [0; 32];
    // The leaf's key contributes 1 and its nonzero words contribute 12.
    // Each path sibling is zero, and the test node hash adds no key byte.
    root[0] = 13;
    let first_result = replay_later(&FixtureHash, &FixtureHash, &first, root, start(), &proof(9))
        .unwrap_or_else(|error| panic!("W2 transition refused: {error:?}"));

    // The first row weight is -1 and the second is 2. The first coefficient
    // folds to -1 + 2*5 = 9; the message starts with a generator weight 2.
    assert_eq!(first_result.weights[0], real(2 + 2*2*9));
    assert_eq!(first_result.weights.len(), 16);
    assert_eq!(first_result.target, real(112));
    assert_eq!(first_result.tr.counter, 6);
    assert_eq!(first_result.tr.key, Some([4; 32]));

    let mut accepted_second = proof(9);
    let mut accepted_third = proof(0);
    accepted_third.columns[0].column.salt[0] = 1;
    accepted_second.next_root = root;
    accepted_second.next_root[0] += 1;
    let second_result = replay_to_base(
        &FixtureHash, &FixtureHash, &first, &second, root, start(), &accepted_second, &accepted_third,
    )
    .unwrap_or_else(|error| panic!("W3 transition refused: {error:?}"));
    assert_eq!((second_result.rows, second_result.width), (1, 32));
    assert_eq!(second_result.weights.len(), 32);
    assert_eq!(second_result.target, real(916));
    assert_eq!(second_result.tr.counter, 12);
    assert!(!second_result.allow_zero);

    let mut changed = proof(9);
    changed.columns[0].column.words[1] = 1;
    assert!(matches!(
        replay_to_base(&FixtureHash, &FixtureHash, &first, &second, root, start(), &changed, &proof(0)),
        Err(Refusal::Column)
    ));
}
