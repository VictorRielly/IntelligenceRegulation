use crate::batch_claims::WeightedClaimTerm;
use crate::field::{Fp, Fp2};
use crate::first_bat::{finish_first_batch, BatchGeometry};
use crate::first_column::Generator;
use crate::{Digest, StepHash, Transcript};

struct ConstantChallenge;

impl StepHash for ConstantChallenge {
    fn digest(&self, _: Option<Digest>, bytes: &[u8]) -> Digest {
        let mut output = [0; 32];
        if bytes.len() == 47 && &bytes[32..39] == b"squeeze" {
            output[0] = 2;
        }
        output
    }
}

fn fp2(value: u64) -> Fp2 {
    Fp2::new(Fp(value), Fp::ZERO)
}

#[test]
fn first_bat_keeps_the_message_pads_mask_and_tail_in_order() {
    let geometry = BatchGeometry {
        domain: 8,
        code_log: 3,
        max_log: 3,
        source_width: 4,
        source_pad: 2,
        mask_words: 3,
        next_rows: 2,
        next_width: 8,
    };
    let terms = [
        WeightedClaimTerm { row: 1, column: 1, len: 1, coefficient: fp2(4), point: None },
        WeightedClaimTerm { row: 1, column: 1, len: 1, coefficient: fp2(1), point: None },
    ];
    let prior = Transcript { state: [0; 32], counter: 0, key: None };
    let old = [Generator { at: 0, folded_source: fp2(3), mask: fp2(4) }];
    let result = finish_first_batch(
        &ConstantChallenge, prior, &geometry, fp2(3), &[fp2(3)], fp2(5), &terms, &old, true,
    ).unwrap_or_else(|reason| panic!("first BAT refused: {reason:?}"));

    let expected = [2, 104, 98, 686, 4800, 33600, 4, 20, 116, 4800, 33600, 0, 0, 0, 0, 0];
    assert_eq!(result.weights, expected.map(fp2));
    assert_eq!(result.target, fp2(24));
    assert_eq!(result.tr.counter, 3);
    assert_eq!((result.rows, result.width, result.allow_zero), (2, 8, true));
}
