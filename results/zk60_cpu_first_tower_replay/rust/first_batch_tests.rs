use crate::field::{Fp, Fp2, P};
use crate::first_batch::{direct_sections, draw_targets, GeneratorTarget};
use crate::{Digest, StepHash, Transcript};

struct NumberedDraws;

impl StepHash for NumberedDraws {
    fn digest(&self, _key: Option<Digest>, bytes: &[u8]) -> Digest {
        let mut digest = [0; 32];
        if bytes.len() == 47 && &bytes[32..39] == b"squeeze" {
            digest[0] = 2 + bytes[39];
        }
        digest
    }
}

fn real(value: u64) -> Fp2 {
    Fp2::new(Fp(value), Fp(0))
}

#[test]
fn repeated_columns_keep_independent_draws_and_both_target_contributions() {
    let mut transcript = Transcript { state: [0; 32], counter: 0, key: Some([3; 32]) };
    let generators = [
        GeneratorTarget { position: 6, source: real(7), mask: real(11) },
        GeneratorTarget { position: 6, source: real(13), mask: real(17) },
    ];
    let batch = draw_targets(&NumberedDraws, &mut transcript, b"b6b-w2-bat-weights",
        real(5), &generators, true).expect("numbered draws");
    assert_eq!(batch.scalar, real(2));
    assert_eq!(batch.target, real(242));
    assert_eq!(batch.samples, vec![(6, real(3), real(4)), (6, real(5), real(6))]);
    assert_eq!(transcript.counter, 5);
    assert_eq!(transcript.key, Some([3; 32]));
}

#[test]
fn both_pad_sequences_use_the_source_width_vanishing_factor() {
    let samples = [(0, real(2), real(5)), (1, real(3), real(7))];
    let sections = direct_sections(&samples, 2, 2, 2, 1, 1).expect("two-point domain");
    assert_eq!(sections.source_pad, vec![real(240), real(P - 336)]);
    assert_eq!(sections.mask_words, vec![real(12), real(P - 14)]);
    assert_eq!(sections.mask_pad, vec![real(576), real(P - 672)]);
}

#[test]
fn assembled_sections_have_the_model_offsets_and_zero_tail() {
    use crate::first_batch::{append_sections, DirectSections, Refusal};

    let sections = DirectSections {
        source_pad: vec![real(2)], mask_words: vec![real(3), real(4)], mask_pad: vec![real(5)],
    };
    let weights = append_sections(vec![real(1)], sections, 7).expect("section capacity");
    assert_eq!(weights, vec![real(1), real(2), real(3), real(4), real(5), real(0), real(0)]);
    let short = DirectSections {
        source_pad: vec![real(2)], mask_words: vec![real(3)], mask_pad: vec![real(4)],
    };
    assert!(matches!(append_sections(vec![real(1)], short, 3), Err(Refusal::Geometry)));
}
