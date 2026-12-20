use std::cell::RefCell;

use crate::field::{Fp, Fp2, P};
use crate::{Digest, StepHash};

use crate::first_fold::{replay_first_scalar, FirstGeometry, Refusal, Shape, SourceBatch};

struct TraceHash {
    requests: RefCell<Vec<(Option<Digest>, Vec<u8>)>>,
}

impl TraceHash {
    fn new() -> Self {
        Self { requests: RefCell::new(Vec::new()) }
    }
}

impl StepHash for TraceHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        self.requests.borrow_mut().push((key, bytes.to_vec()));
        let mut result = [0; 32];
        if bytes.len() == 47 && &bytes[32..39] == b"squeeze" {
            result[0] = 2 + bytes[39];
        }
        result
    }
}

fn fixture() -> (FirstGeometry, SourceBatch) {
    let geo = FirstGeometry {
        a: Shape { rows: 2, width: 16, pads: 3, checks: 2, code_log: 5 },
        h: Shape { rows: 1, width: 16, pads: 3, checks: 2, code_log: 5 },
        w2: Shape { rows: 4, width: 8, pads: 2, checks: 1, code_log: 4 },
        rounds: 2,
        mask_words: 5,
        pad_words: 3,
        samples: 2,
    };
    let batch = SourceBatch {
        a_rows: 2, h_rows: 1, width: 16, rounds: 2, target: fp2(5, 0), allow_zero: true,
    };
    (geo, batch)
}

fn fp2(lo: u64, hi: u64) -> Fp2 {
    Fp2::new(Fp(lo), Fp(hi))
}

fn absorb_bytes<'a>(requests: &'a [(Option<Digest>, Vec<u8>)], label: &[u8]) -> &'a [u8] {
    let req = requests.iter().find(|(_, bytes)| {
        bytes.len() >= 48 + label.len()
            && bytes[32..40] == (label.len() as u64).to_le_bytes()
            && &bytes[40..40 + label.len()] == label
    }).expect("absorb request");
    let length_at = 40 + label.len();
    let length = u64::from_le_bytes(req.1[length_at..length_at + 8].try_into().unwrap()) as usize;
    assert_eq!(req.1.len(), length_at + 8 + length);
    &req.1[length_at + 8..]
}

fn words(values: &[u64]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_le_bytes()).collect()
}

#[test]
fn scalar_fold_preserves_shape_roots_rounds_and_counter() {
    let (geo, batch) = fixture();
    let hash = TraceHash::new();
    let key = [42; 32];
    let parent = [9; 32];
    let a = [10; 32];
    let h = [11; 32];
    let (fold, tr) = replay_first_scalar(
        &hash, key, &geo, &batch, parent, a, h, fp2(7, 0),
        &[(fp2(3, 0), fp2(4, 0)), (fp2(5, 0), fp2(6, 0))],
    ).unwrap_or_else(|error| panic!("unexpected fold refusal: {error:?}"));

    assert_eq!(fold.epsilon, fp2(2, 0));
    assert_eq!(fold.point, vec![fp2(3, 0), fp2(4, 0)]);
    // 7 + 2*5 = 17; then 3 + 3*(17 - 6 - 4 + 3*4) = 60;
    // then 5 + 4*(60 - 10 - 6 + 4*6) = 277.
    assert_eq!(fold.target, fp2(277, 0));
    assert_eq!(tr.counter, 3);
    assert_eq!(tr.key, Some(key));
    assert_eq!(tr.state[0], 4);

    let requests = hash.requests.borrow();
    assert!(requests.iter().all(|(request_key, _)| *request_key == Some(key)));
    assert_eq!(requests[0].1, b"hashline-v1/hashline-zk-mr1/b6b-wide-opening-dev-only/1");
    assert_eq!(absorb_bytes(&requests, b"b6b-native-rung-parent"), parent);
    assert_eq!(absorb_bytes(&requests, b"b6b-a-geometry"), words(&[2, 16, 3, 2, 5]));
    assert_eq!(absorb_bytes(&requests, b"b6b-h-geometry"), words(&[1, 16, 3, 2, 5]));
    assert_eq!(absorb_bytes(&requests, b"b6b-w2-geometry"), words(&[4, 8, 2, 1, 4]));
    assert_eq!(absorb_bytes(&requests, b"b6b-u-coefficients-in-h"), words(&[5]));
    assert_eq!(absorb_bytes(&requests, b"b6b-source-fold-shape"), words(&[2, 1, 16, 3, 2]));
    assert_eq!(absorb_bytes(&requests, b"b6b-source-fold-a"), a);
    assert_eq!(absorb_bytes(&requests, b"b6b-source-fold-h"), h);
    assert_eq!(absorb_bytes(&requests, b"b6b-source-fold-mask"), h);
    assert_eq!(absorb_bytes(&requests, b"b6b-source-fold-target"), words(&[5, 0]));
    assert_eq!(absorb_bytes(&requests, b"b6b-source-fold-mask-sum"), words(&[7, 0]));
    assert_eq!(absorb_bytes(&requests, b"b6b-source-fold-round"), words(&[3, 0, 4, 0]));
}

#[test]
fn rejects_wrong_geometry_and_noncanonical_round_messages() {
    let (mut geo, batch) = fixture();
    let hash = TraceHash::new();
    let rounds = [(fp2(3, 0), fp2(4, 0)), (fp2(5, P), fp2(6, 0))];
    let root = [0; 32];
    assert!(matches!(replay_first_scalar(
        &hash, root, &geo, &batch, root, root, root, fp2(7, 0), &rounds,
    ), Err(Refusal::NonCanonical)));

    geo.h.rows += 1;
    assert!(matches!(replay_first_scalar(
        &hash, root, &geo, &batch, root, root, root, fp2(7, 0), &rounds,
    ), Err(Refusal::Geometry)));
}
