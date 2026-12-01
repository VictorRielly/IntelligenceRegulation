//! Standalone, full-width J3 acceptance and boundary-only prover timing.
//! Only aggregate measurements leave the test process.
use super::*;
use super::super::{boundary, protocol, shape::{Shape, W16B6B_SHIELD_T128_H24_V2}, token_io::classify, wire::compact};
use astra_column_multiproof::wide::JointWire;
use crate::{mle::{eq_table_msb, eval_mle_base}, pcs::ZClaim, zk::ZkRng};
use std::time::Instant;

const DOMAIN: &[u8] = b"hashline/joint-boundary/j3-standalone-test/1";
const SCALE: i32 = 7;
const PASS_BYTES: usize = 650_000;
const STOP_BYTES: usize = 2_000_000;

struct Query {
    stage: Stage,
    lane: Lane,
    point: Vec<Fp2>,
    coefficient: Fp2,
    cd: Fp2,
    cm: Fp2,
    evaluation: Fp2,
}

impl Query {
    fn data_coefficient(&self) -> Fp2 { self.coefficient.mul(self.cd) }

    fn record(&self, owner: &mut StageIo<'_, '_>, lane: Lane, point: Vec<Fp2>, value: Fp2) -> Result<(), String> {
        owner.record(lane, &[(0, self.coefficient)], WIDTH_LOG as usize, point, self.cd, self.cm, value)
    }
}

struct Fixture {
    shape: Shape,
    ntt: NttTables,
    planes: Vec<Vec<i16>>,
    queries: Vec<Query>,
}

impl Fixture {
    fn new() -> Self {
        let shape = Shape::accuracy_trained(W16B6B_SHIELD_T128_H24_V2, &classify::r13_census_calibration(), 9, 20).unwrap();
        assert_eq!(shape.t_pad * shape.d_pad, WIDTH);
        let ntt = NttTables::new(protocol::ntt_log_at(&shape));
        let planes: Vec<Vec<i16>> = (0..PLANES).map(|row| {
            (0..WIDTH).map(|col| ((81 * row + 39 * col) % 511) as i16 - 255).collect()
        }).collect();
        let ordered = std::iter::once((Stage::InC, Lane::Out))
            .chain((0..BLOCKS).flat_map(|k| [(Stage::Block(k), Lane::In), (Stage::Block(k), Lane::Out)]))
            .chain(std::iter::once((Stage::OutC, Lane::In)));
        let queries: Vec<_> = ordered.enumerate().map(|(ordinal, (stage, lane))| {
            let site = stage.site(lane).unwrap();
            assert_eq!(site.ordinal(), ordinal);
            let seed = ordinal as u64;
            let point: Vec<_> = (0..u64::from(WIDTH_LOG)).map(|i| {
                Fp2::new(Fp::new(7 + seed * 131 + i * 17), Fp::new(11 + seed * 53 + i * 29))
            }).collect();
            // Common pre-work, outside either timed prover path. Both paths claim
            // the same full plane at the same extension-field point, with their
            // own construction's genuinely committed, independent masks.
            let evaluation = eq_table_msb(&point).into_iter().zip(&planes[site.row()]).fold(Fp2::ZERO, |a, (w, &v)| {
                a.add(w.mul_base(Fp::from_i64(i64::from(v))))
            });
            Query {
                stage, lane, point, evaluation,
                coefficient: Fp2::new(Fp::new(9), Fp::new(1)),
                cd: Fp2::new(Fp::new(3), Fp::new(5 + seed)),
                cm: Fp2::new(Fp::new(7), Fp::new(2 + seed)),
            }
        }).collect();
        assert_eq!(queries.len(), SITES);
        Self { shape, ntt, planes, queries }
    }

    fn transcript(&self) -> Transcript { protocol::tagged_transcript(&self.shape, DOMAIN) }
}

struct Encoded {
    root: [u8; 32],
    values: Vec<Fp2>,
    payload: Vec<u8>,
    transcript_state: [u8; 32],
    transcript_draws: u64,
}

fn encode_joint(fixture: &Fixture, codec: &JointWire) -> Encoded {
    let mut tr = fixture.transcript();
    let binding = tr.state();
    let planes: Vec<_> = fixture.planes.iter().map(Vec::as_slice).collect();
    let unbound = UnboundProver::prepare_runtime(&planes, &fixture.ntt).unwrap();
    let (root, mut prover) = unbound.begin(&mut tr, &binding, SCALE).unwrap();
    let values = fixture.queries.iter().map(|q| {
        let mut owner = prover.stage(q.stage);
        let masked = q.data_coefficient().mul(q.evaluation).add(q.cm.mul(owner.take(q.lane).unwrap()));
        q.record(&mut owner, q.lane, q.point.clone(), masked).unwrap();
        masked
    }).collect();
    let proof = prover.finish(&mut tr, &fixture.ntt).unwrap();
    let payload = codec.encode(&proof).unwrap();
    Encoded { root, values, payload, transcript_state: tr.state(), transcript_draws: tr.counter() }
}

fn verify(fixture: &Fixture, encoded: &Encoded, codec: &JointWire, payload: &[u8], change_site_point: bool) -> Result<Transcript, String> {
    let proof = codec.decode(payload).map_err(str::to_owned)?;
    let mut tr = fixture.transcript();
    let binding = tr.state();
    let mut verifier = VerifierRun::begin(encoded.root, &mut tr, &binding, SCALE)?;
    for (i, (q, &value)) in fixture.queries.iter().zip(&encoded.values).enumerate() {
        // A structurally legal substitution must still fail authentication of
        // the statement, not just the earlier schedule check.
        let point = if change_site_point && i == 0 { fixture.queries[1].point.clone() } else { q.point.clone() };
        q.record(&mut verifier.stage(q.stage), q.lane, point, value)?;
    }
    verifier.finish(&mut tr, &fixture.ntt, &proof)?;
    Ok(tr)
}

fn rejected(fixture: &Fixture, encoded: &Encoded, codec: &JointWire, name: &str, change: impl FnOnce(&mut JointProof)) {
    let mut proof = codec.decode(&encoded.payload).unwrap();
    change(&mut proof);
    let replaced = codec.encode(&proof).unwrap();
    assert_ne!(replaced, encoded.payload, "{name} did not change the wire payload");
    assert!(codec.decode(&replaced).is_ok(), "{name} must reach the verifier");
    assert!(verify(fixture, encoded, codec, &replaced, false).is_err(), "{name} was accepted");
    println!("J3-CONTROL|name={name}|rejected=true");
}

#[test]
#[ignore = "J3 full native proof, run only in the assigned shared-guard slot"]
fn joint_j3_honest_and_tampered() {
    let fixture = Fixture::new();
    let codec = JointWire::new(&installed_tower().unwrap()).unwrap();
    let encoded = encode_joint(&fixture, &codec);
    let total = encoded.root.len() + encoded.payload.len();
    let verified = verify(&fixture, &encoded, &codec, &encoded.payload, false).unwrap();
    assert_eq!(verified.state(), encoded.transcript_state);
    assert_eq!(verified.counter(), encoded.transcript_draws);
    println!("J3-HONEST|accepted=true|planes={PLANES}|width={WIDTH}|sites={SITES}|payload_bytes={}|root_plus_payload_bytes={total}|draws={}", encoded.payload.len(), encoded.transcript_draws);
    assert_eq!(encoded.payload.len(), codec.encoded_len());
    assert!(total <= STOP_BYTES, "J3 measured hard size stop");

    rejected(&fixture, &encoded, &codec, "changed-cell", |proof| {
        let word = &mut proof.first.columns[0].column.words[0];
        *word = word.add(Fp::ONE);
    });
    rejected(&fixture, &encoded, &codec, "row-permutation", |proof| {
        assert!(proof.first.columns.iter().any(|col| col.column.words[0] != col.column.words[1]));
        for col in &mut proof.first.columns {
            col.column.words.swap(0, 1);
        }
    });
    let mut tr = fixture.transcript();
    let binding = tr.state();
    let mut unused = VerifierRun::begin(encoded.root, &mut tr, &binding, SCALE).unwrap();
    let first = &fixture.queries[0];
    assert!(first.record(&mut unused.stage(Stage::Block(0)), Lane::In, first.point.clone(), encoded.values[0]).is_err());
    assert!(verify(&fixture, &encoded, &codec, &encoded.payload, true).is_err());
    println!("J3-CONTROL|name=wrong-site|rejected=true");
    rejected(&fixture, &encoded, &codec, "altered-mask", |proof| {
        proof.first.fold.mask_sum = proof.first.fold.mask_sum.add(Fp2::ONE);
    });
    rejected(&fixture, &encoded, &codec, "altered-fold-message", |proof| {
        let coefficient = &mut proof.first.fold.rounds[0][0];
        *coefficient = coefficient.add(Fp2::ONE);
    });
    let mut short = codec.decode(&encoded.payload).unwrap();
    assert!(short.first.columns[0].column.path.pop().is_some());
    assert!(codec.encode(&short).is_err());
    assert!(verify(&fixture, &encoded, &codec, &encoded.payload[..encoded.payload.len() - 32], false).is_err());
    println!("J3-CONTROL|name=truncated-path|rejected=true");
    rejected(&fixture, &encoded, &codec, "bad-final-mask", |proof| {
        let word = &mut proof.base.columns[0].mask.words[0];
        *word = word.add(Fp::ONE);
    });
    assert!(total <= PASS_BYTES, "J3 exceeded the 650,000-byte pass line");
}

fn sequential_claim(spec: &boundary::BoundarySpec, owner: &boundary::PreparedBoundary, site: usize, query: &Query) -> ZClaim {
    let n = 1usize << spec.log_n();
    let mask_row = spec.mask_row(site).unwrap();
    let tail = &query.point[WIDTH_LOG as usize - spec.log_n()..];
    let mut parts = vec![ZPart { slice: Slice { offset: 0, log_size: WIDTH_LOG }, coef: query.data_coefficient(), point: query.point.clone() }];
    let mut value = query.data_coefficient().mul(query.evaluation);
    for (i, u) in [Fp2::ONE, Fp2::U].into_iter().enumerate() {
        let offset = (mask_row + i) * n;
        let coef = query.cm.mul(u);
        value = value.add(coef.mul(eval_mle_base(&owner.data()[offset..offset+n], tail)));
        parts.push(ZPart { slice: Slice { offset, log_size: spec.log_n() as u32 }, coef, point: tail.to_vec() });
    }
    ZClaim { parts, value }
}

fn encode_sequential(fixture: &Fixture) -> usize {
    let sh = &fixture.shape;
    let tag = sh.hash_tag();
    let mut tr = fixture.transcript();
    let binding = tr.state();
    let mut rng = ZkRng::from_os(DOMAIN).unwrap();
    let mut prev = None;
    let mut length = 0;
    let open = |i: usize, spec: boundary::BoundarySpec, owner: boundary::PreparedBoundary, tr: &mut Transcript| {
        let claims = [0, 1].map(|site| sequential_claim(&spec, &owner, site, &fixture.queries[i * 2 + site]));
        let opening = owner.into_opening(&spec, &claims, tr).unwrap();
        let mut full = Vec::with_capacity(opening.size_bytes());
        opening.write_bytes(&mut full);
        assert_eq!(full.len(), opening.size_bytes());
        let clear = (spec.sites() + 1) * ((1usize << spec.log_n()) + sh.opened_cols) * 16;
        let mut wire = Vec::new();
        compact::opening(clear, sh.opened_cols, spec.commitment_rows(), spec.enc_log() as usize)
            .encode(&mut wire, &full, &tag).unwrap();
        wire.len() + 32
    };
    for (i, plane) in fixture.planes.iter().enumerate() {
        // Exactly the sequential classifier's boundary geometry, with the
        // previous boundary kept live until after the next root is absorbed.
        let spec = boundary::BoundarySpec::new_with_tag(binding, sh.t_pad, sh.d_pad, SCALE, (i + 1) as u64, 2,
            sh.endpoint_log_n, sh.endpoint_inv_rate, sh.opened_cols, sh.endpoint_rows + 1, &tag).unwrap();
        let owner = boundary::prepare_i16(&spec, plane, &fixture.ntt, &mut rng, &tag).unwrap();
        protocol::absorb_root(&mut tr, b"B", &owner.root(), spec.commitment_rows(), spec.log_n());
        if let Some((prior_spec, prior_owner)) = prev.replace((spec, owner)) {
            length += open(i - 1, prior_spec, prior_owner, &mut tr);
        }
    }
    let (last_spec, last_owner) = prev.unwrap();
    length + open(PLANES - 1, last_spec, last_owner, &mut tr)
}

fn measurement(variant: &str, fixture: &Fixture, begin: Instant, bytes: usize) {
    let ns = begin.elapsed().as_nanos();
    println!("J3-PROVER|kind={variant}|elapsed_ns={ns}|planes={PLANES}|width={WIDTH}|sites={SITES}|bytes={bytes}|ntt_log={}|seq_log={}|seq_rate={}|seq_checks={}",
        fixture.ntt.max_log, fixture.shape.endpoint_log_n, fixture.shape.endpoint_inv_rate, fixture.shape.opened_cols);
}

#[test]
#[ignore = "benchmark in its own process under the assigned shared-guard slot"]
fn joint_j3_measure_joint_prover() {
    let fixture = Fixture::new();
    let codec = JointWire::new(&installed_tower().unwrap()).unwrap();
    let begin = Instant::now();
    let encoded = encode_joint(&fixture, &codec);
    measurement("joint", &fixture, begin, encoded.root.len() + encoded.payload.len());
}

#[test]
#[ignore = "benchmark in its own process under the assigned shared-guard slot"]
fn joint_j3_measure_sequential_prover() {
    let fixture = Fixture::new();
    let begin = Instant::now();
    let bytes = encode_sequential(&fixture);
    measurement("sequential", &fixture, begin, bytes);
}
