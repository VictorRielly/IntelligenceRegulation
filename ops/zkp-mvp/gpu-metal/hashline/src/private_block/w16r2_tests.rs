//! **W16R2 (D59): W16 at code rate 1/2, the column test counted at the
//! Reed–Solomon unique-decoding radius.** Test builds only.
//!
//! The profiles (`shape::W16R2_PROFILES`) are W16's geometries under new
//! strings. Their regular commitments (`A`, `H`, every boundary and both
//! endpoints) are encoded at rate 1/2 with `Q = 280` opened columns and
//! `Q` pads per row (`shape::W16R2_OPENED_COLS`: Victor's ruling on review
//! F2, 2026-11-02; it was 260); the masking commitment `M` keeps its own constants. The
//! lemma that prices them is the independent check of 2026-11-01
//! (`research/zkp-efficiency/handoffs/20261101-delta-half-lemma-check.md`):
//! per opening `(1 - (e + 1)/N)^Q + N/|Fp2|`, `e = floor((N - K)/2)`,
//! `K = n + Q`.
//!
//! What is here:
//! * the profile facts, and that nothing else moves (every other profile
//!   keeps rate 1/4 or its own, and `Q = 256`);
//! * the verifier reads `(rate, Q)` from the profile: a shape that carries a
//!   W16R2 string at any other geometry cannot be built, and receipts made
//!   at another rate or `Q` are rejected (control (e));
//! * the D59 malicious controls, (a) a far matrix, (b) a wrong opened
//!   column, (c) a column set chosen before the challenge, (d) a forged
//!   clear vector against an honest matrix (its pad half, and the
//!   max-agreement forgery), (e) another rate or `Q`, and since the review
//!   of 2026-11-02 (f) THE LEMMA'S CLOSE CASE (a matrix inside the
//!   unique-decoding radius, both clear vectors moved by a codeword that
//!   vanishes on `K - 1` columns, a false claim) and (g) a replay at the
//!   same geometry under another profile's keys — at the profile's own PCS
//!   parameters and keys through `pcs::verify_zk_tagged` (the function
//!   `verify_core` calls for `A` and `H`, and a run for every boundary and
//!   endpoint), and on real block proofs where a post-hoc edit can express
//!   the cheat; plus, at a toy rate-1/2 geometry where the rates are
//!   measurable, the acceptance rates of (a), (d) and (f) against their
//!   EXACT values (`(1 - (e + 1)/N)^Q` for (a) and (f));
//! * review F3: run-level controls on a W16R2 rung run (`L = 3`): its
//!   boundaries and endpoints tampered or replaced by rate-1/4 ones, under
//!   the D12a run verifier and the D55 fork verifier, and an endpoint policy
//!   committed at rate 1/4 refused by CS-4;
//! * review F4 (b): the codec length is the count at every W16R2 shape, and
//!   every frame of a real W16R2 run has its counted length;
//! * W16's own malicious controls (the out-of-range limbs and review F3's
//!   four) ported to the W16R2 rung;
//! * the dev rung's golden digest (CPU), and its CPU = Metal identity;
//! * the lemma's load-bearing invariants, pinned (`run_fork.rs` too);
//! * the accounting inputs, printed from the code
//!   (`results/zk60_w16r2_20261101/ACCOUNTING.md` reads them);
//! * the A/B on one binary (W16 against W16R2 at 8B T128), ignored.
//!
//! **`Q` is ONE constant** (`shape::W16R2_OPENED_COLS`; review F2's ruling
//! moved it from 260 to 280, 2026-11-03). Every control added on 2026-11-02
//! derives `Q`, `K`, `e` and its expected probabilities from that constant
//! and the shape. The deliberate literal pins, which a change of the
//! constant must update by hand, are the profile-facts test
//! (`w16r2_profiles_fix_rate_one_half_and_q_280_and_change_nothing_else`)
//! and the rung golden [`W16R2_RUNG_GOLDEN`]
//! (`results/zk60_w16r2_q280_20261103/README.md`).
//! * since F2's ruling: the privacy argument's hypotheses at `Q = 280`,
//!   checked on the production encoder (the pad block is `diag(Z_n) V`,
//!   full rank on any `<= Q` distinct opened points; `Q` = the pad count);
//! * review F6: the token and classifier whole-run counters price a W16R2
//!   block opening by the lemma that covers it, and every other profile's
//!   figure bit for bit as before.
use super::layout::*;
use super::protocol::{self, CoreProof, CoreView};
use super::range16_tests::{built, rung_case};
use super::run::fork::{D55OptIn, ForkReceipt, ForkRun};
use super::run::{RunShape, RunStatement};
use super::shape::{self, ColumnRegime, Shape};
use super::trained_statement::{IntegerCalibration, LayerRecord, ModelSource, Provenance, SourceKind, TrainedModelStatement};
use super::wire;
use super::witness::Witness;
use super::*;
use crate::field::{Fp, Fp2};
use crate::ntt::NttTables;
use crate::transcript::Transcript;
use zkp_core::hashtag::HashTag;
use zkp_core::merkle::MerkleTree;
use zkp_core::pcs::{self as zpcs, Commitment, CommittedZk, NoExternal, OpeningZk, PcsParams, Slice, Store, ZClaim, ZPart, ZkOpts};
use zkp_core::rng::ZkRng;

// D63 step L11 (2026-11-07): the Lean lane's W16R2 slot-arithmetic corpus from a real rung receipt (test only)
#[cfg(test)]
#[path = "lean_l11_export_tests.rs"]
mod lean_l11_export_tests;

// D63 step L13 (2026-11-07): the Lean lane's W16R2 layout facts at the three W16R2 profiles (test only)
#[cfg(test)]
#[path = "lean_l13_export_tests.rs"]
mod lean_l13_export_tests;

/// each W16R2 profile beside its W16 sibling (the same geometry, rate 1/4)
const PAIRS: [(&str, &str); 3] = [
    (shape::W16R2_RUNG_H24, shape::W16_RUNG_H24),
    (shape::W16R2_SHIELD_T128_H24, shape::W16_SHIELD_T128_H24),
    (shape::W16R2_8B_T128_H24, shape::W16_8B_T128_H24),
];

// ------------------------------------------------------------ block harness

/// the endpoint planes a seeded block core proof is handed (the M4 recipe)
fn io_planes(sh: &Shape, w: &Witness) -> (Vec<Fp>, Vec<Fp>) {
    let ids = Ids::new(sh).unwrap();
    let (rows, n) = (sh.endpoint_rows, 1usize << sh.endpoint_log_n);
    let io = |p: usize| -> Vec<Fp> {
        let mut d = vec![Fp::ZERO; rows * n];
        for (i, v) in w.planes[p].iter().enumerate().take(d.len()) {
            d[i] = Fp::from_i64(*v);
        }
        d
    };
    (io(ids.at(A_X)), io(ids.at(A_X2)))
}

/// the header both sides absorb (`range16_tests::prove_and_verify_core`'s),
/// under the profile's Fiat–Shamir key: `protocol::tagged_transcript`, as
/// every production caller of `verify_core` builds its transcript (review
/// F3: this harness was an untagged `Transcript::new`)
fn header(sh: &Shape, lay: &Layout) -> Transcript {
    let mut tr = protocol::tagged_transcript(sh, b"zk60 W16R2 core");
    tr.absorb(b"profile", sh.profile.as_bytes());
    tr.absorb(b"schedule", &lay.schedule_digest());
    tr
}

/// prove one block's CORE at `sh` (`Err("prover: ..")` on a refusal)
fn prove(sh: &Shape, blk: &BlockPublic, w: Witness) -> Result<CoreProof, String> {
    let lay = Layout::for_shape(sh).map_err(|e| format!("prover: {e}"))?;
    let (ein, eout) = io_planes(sh, &w);
    let ntt = NttTables::new(protocol::ntt_log_at(sh));
    let mut rng = ZkRng::new(20261101, b"zk60 W16R2 core");
    let mut tr = header(sh, &lay);
    let mut ph = super::timing::Phases::start();
    let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
    protocol::prove_core(sh, &lay, blk, w, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick).map_err(|e| format!("prover: {e}"))
}

/// verify a block CORE with the verifier of shape `sh` (its own layout, its
/// own PCS parameters), on a fresh transcript of the same header
fn verify(sh: &Shape, blk: &BlockPublic, core: &CoreProof) -> Result<(), String> {
    let lay = Layout::for_shape(sh)?;
    let ntt = NttTables::new(protocol::ntt_log_at(sh));
    let mut vt = header(sh, &lay);
    let view = CoreView { b6b_open: None, a_root: core.a_root, h_root: core.h_root, mask_root: core.mask_root, slots: &core.slots, mask_open: &core.mask_open, a_open: &core.a_open, h_open: &core.h_open };
    let mut vph = super::timing::Phases::start();
    protocol::verify_core(sh, &lay, blk, view, &ntt, &mut vt, &mut vph).map(|_| ())
}

fn copy(w: &Witness) -> Witness {
    Witness { planes: w.planes.clone(), output_plane: w.output_plane }
}

/// one seeded block proof's digest, `slot_ir_accuracy::tests::seeded_accuracy_digest`'s
/// recipe exactly (its rng seed and domain, its transcript header, its text)
fn seeded_digest(sh: &Shape, blk: &BlockPublic, w: Witness) -> String {
    let lay = Layout::for_shape(sh).unwrap();
    let (ein, eout) = io_planes(sh, &w);
    let ntt = NttTables::new(protocol::ntt_log_at(sh));
    let mut rng = ZkRng::new(20261031, b"zk60 metal m4 accuracy");
    let mut tr = Transcript::new(b"zk60 metal m4 accuracy");
    tr.absorb(b"profile", sh.profile.as_bytes());
    tr.absorb(b"schedule", &lay.schedule_digest());
    let mut ph = super::timing::Phases::start();
    let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
    let core = protocol::prove_core(sh, &lay, blk, w, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick).expect("the seeded W16R2 core proof");
    let text = format!(
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        core.a_root, core.h_root, core.mask_root, core.slots, core.mask_open, core.a_open, core.h_open, core.io_claims, core.order, core.lookups, tr.state()
    );
    blake3::hash(text.as_bytes()).to_hex().to_string()
}

// D63 step L9 (Lean lane, 2026-11-07): the W16R2 rung block framed and every transcript challenge exported for the
// Lean block verifier; a child of this module so that it uses the harness above
#[cfg(test)] #[path = "lean_l9_export_tests.rs"] mod lean_l9_export_tests;

// D63 Lean lane L17 (2026-11-07): the R13 block's agreement corpora (L9's, L10's and L11's formats, a real D12a
// segment, the Shieldstral R13 shape's facts), a child of this module so that it uses the harness above
#[cfg(test)] #[path = "lean_l17_export_tests.rs"] mod lean_l17_export_tests;

// D63 Lean lane L44 (2026-11-10): every slot's tables, claims and the plane offsets of a W16R2 and an R13 rung receipt
// (finding L35-7); a child of this module so that it uses the harness above (the file is in `src/`)
#[cfg(test)] #[path = "../lean_l44_export_tests.rs"] mod lean_l44_export_tests;
#[cfg(test)] #[path = "../lean_l47_export_tests.rs"] mod lean_l47_export_tests;
#[cfg(test)] #[path = "../lean_l49_export_tests.rs"] mod lean_l49_export_tests;

/// the bytes of one block core: `(total, A opening, H opening, M opening, slots)`
fn core_bytes(core: &CoreProof) -> (usize, usize, usize, usize, usize) {
    let slots: usize = core.slots.iter().map(|s| 16 + s.sc.size_bytes() + 16 * s.terms.len()).sum();
    let (a, h, m) = (core.a_open.size_bytes(), core.h_open.size_bytes(), core.mask_open.size_bytes());
    (3 * 32 + slots + a + h + m, a, h, m, slots)
}

// --------------------------------------------------------------- the profile

/// **The profile facts, and nothing else moves.** Each W16R2 profile is its
/// W16 sibling's geometry and layout with the regular commitments at rate
/// 1/2 and `Q = 280` (pads included; review F2's ruling, 2026-11-02), its endpoint geometry following the
/// core's, its own string of the sibling's length, its own four keys and a
/// parameter line of the sibling's length that differs only in the rate and
/// `Q`. Every other profile this lane builds keeps its rate and `Q = 256`.
#[test]
fn w16r2_profiles_fix_rate_one_half_and_q_280_and_change_nothing_else() {
    assert_eq!(shape::W16R2_PROFILES.len(), PAIRS.len());
    for (r2, w16) in PAIRS {
        let (a, b) = (built(r2), built(w16));
        a.check_constructed().unwrap();
        assert!(shape::is_w16r2_profile(a.profile) && !shape::is_w16r2_profile(b.profile));
        assert!(a.range16() && b.range16() && shape::is_trained_profile_string(a.profile));
        assert_eq!((a.log_cols, a.inv_rate, a.opened_cols, a.endpoint_log_n, a.endpoint_inv_rate), (14, 2, 280, 14, 2), "{}", a.name);
        assert_eq!((b.log_cols, b.inv_rate, b.opened_cols, b.endpoint_log_n, b.endpoint_inv_rate), (14, 4, 256, 14, 4), "{}", b.name);
        assert_eq!(a.column_regime(), ColumnRegime::UniqueDecoding);
        assert_eq!(b.column_regime(), ColumnRegime::GeneralCode);
        // the same geometry in every other field
        let mut c = a.clone();
        (c.profile, c.name, c.inv_rate, c.opened_cols, c.endpoint_inv_rate) = (b.profile, b.name, b.inv_rate, b.opened_cols, b.endpoint_inv_rate);
        assert_eq!(c, b, "{}: the W16R2 shape differs from its W16 sibling outside the PCS geometry", a.name);
        // the same layout: the rate moves no plane, row or lookup
        let (la, lb) = (Layout::for_shape(&a).unwrap(), Layout::for_shape(&b).unwrap());
        assert_eq!((la.a_rows, la.h_rows, la.m_rows(), la.n()), (lb.a_rows, lb.h_rows, lb.m_rows(), lb.n()), "{}", a.name);
        // the transcript-bound schedule: every line the same but the first,
        // which names the profile and states the rate and Q (so the schedule
        // digest binds them as well)
        let (da, db) = (la.describe(), lb.describe());
        assert_eq!(da.len(), db.len(), "{}: the schedule's line count moved", a.name);
        assert_eq!(da[1..], db[1..], "{}: the slot schedule moved outside its header line", a.name);
        assert_eq!(da[0].replacen(a.profile, b.profile, 1).replace("inv_rate=2 Q=280", "inv_rate=4 Q=256"), db[0], "{}: the schedule's header differs outside the profile, rate and Q", a.name);
        assert_ne!(la.schedule_digest(), lb.schedule_digest());
        // the PCS parameters every verifier site reads
        let (p, e) = (protocol::pcs_params_at(&a), protocol::endpoint_pcs_params(&a));
        assert_eq!((p.log_cols, p.inv_rate, p.num_col_checks), (14, 2, 280));
        assert_eq!((e.log_cols, e.inv_rate, e.num_col_checks), (14, 2, 280));
        assert_eq!((ZkOpts::standard(&p).q_pad, ZkOpts::standard(&e).q_pad), (280, 280), "q_pad = Q: the pads ARE the opened-column count");
        assert_eq!(protocol::ntt_log_at(&a), 15);
        // strings, keys, parameter line
        assert_eq!(a.profile.len(), b.profile.len(), "{}: the W16R2 string is not its sibling's length", a.name);
        assert!(!a.hashes_under_the_legacy_rule() && a.hash_tag() == HashTag::for_profile(a.profile) && a.hash_tag() != b.hash_tag());
        let (pa, pb) = (protocol::parameter_line(&a), protocol::parameter_line(&b));
        assert_eq!(pa.len(), pb.len(), "the parameter line changed length");
        assert_eq!(pa.replace("inv_rate2/Q280", "inv_rate4/Q256").replace("rate2-pad280", "rate4-pad256"), pb, "the parameter lines differ outside the rate and Q");
        // the per-opening column term: no soundness given up
        let ((ca, cea), (cb, ceb)) = (a.regular_column_terms_log2(), b.regular_column_terms_log2());
        assert!(ca <= cb && cea <= ceb, "{}: the W16R2 opening ({ca:.3}) is weaker than W16's ({cb:.3})", a.name);
        eprintln!("W16R2 {} vs {}: rate 1/2 Q 280 column term 2^{ca:.3} (unique decoding) against 2^{cb:.3} (rate 1/4 Q 256, delta/3); A rows {}, H rows {}, receipt (counted) {} B against {} B", a.name, b.name, la.a_rows, la.h_rows, a.receipt_bytes().total, b.receipt_bytes().total);
    }
    // the lemma check's figures (§5): Q = 260 gives 2^-105.946 (exact form),
    // Q = 259 2^-105.53, W16 2^-105.61 — so 260 is the PROVEN-bound minimum
    // (review F2 asks that this gate stay), and the ruled Q is at or above it
    let ud = |q| shape::column_term_log2(ColumnRegime::UniqueDecoding, 14, 2, q);
    let w16 = shape::column_term_log2(ColumnRegime::GeneralCode, 14, 4, 256);
    assert!((ud(260) + 105.946).abs() < 0.001 && (ud(259) + 105.53).abs() < 0.01, "{} {}", ud(260), ud(259));
    assert!((w16 + 105.61).abs() < 0.01);
    assert!(ud(259) > w16 && ud(260) <= w16, "260 is no longer the smallest Q that keeps W16's proven per-opening figure");
    // F2's ruling: Q = 280, 2^-113.932 per opening (the recount's figure)
    assert_eq!(shape::W16R2_OPENED_COLS, 280);
    assert!((ud(shape::W16R2_OPENED_COLS) + 113.932).abs() < 0.001, "{}", ud(shape::W16R2_OPENED_COLS));
    assert!(shape::W16R2_OPENED_COLS >= 260 && ud(shape::W16R2_OPENED_COLS) <= w16);
    // nothing else moves: every other profile this lane builds keeps Q = 256
    let mut others: Vec<Shape> = vec![Shape::toy(), Shape::rung(), Shape::rung_g(), Shape::rung_k4(), Shape::rung_p2(), Shape::rung_c6(), Shape::rung_w14(), Shape::rung_e32(), Shape::m125()];
    others.extend(super::trained_calib_tests::registered_trained_shapes());
    others.extend(super::accuracy_profile_tests::registered_shapes());
    others.extend(shape::W16_PROFILES.iter().map(|s| built(s.profile)));
    for sh in &others {
        assert_eq!(sh.opened_cols, 256, "{}: Q moved", sh.name);
        assert!(!shape::is_w16r2_profile(sh.profile) && sh.column_regime() == ColumnRegime::GeneralCode, "{}", sh.name);
    }
    eprintln!("W16R2 profiles: {} at rate 1/2 Q 280; {} other profiles unchanged at Q 256 under the delta/3 count", shape::W16R2_PROFILES.len(), others.len());
}

/// **The verifier reads `(rate, Q)` from the PROFILE.** A shape carrying a
/// W16R2 string at any other rate or `Q` cannot be constructed or reach a
/// prover or verifier: `Shape::build` refuses it by name (D59), and a field
/// write is caught by ruling CS-8's rebuild. The W16 strings cannot be
/// re-rated either. A frozen shape under a W16R2 string (W16 review F1's
/// class) is refused by both name guards.
#[test]
fn w16r2_a_shape_at_another_rate_or_q_under_a_w16r2_string_is_refused() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    // Shape::new at rate 1/4 under the W16R2 rung string
    let e = Shape::new(sh.name, sh.profile, sh.tokens, sh.width, sh.hidden, sh.q_heads, sh.head_dim, sh.kv_heads, sh.log_cols, 4, sh.f_e, sh.endpoint_rows, None, None, None, None).expect_err("Shape::new built a W16R2 string at rate 1/4");
    assert!(e.contains("D59"), "{e}");
    eprintln!("W16R2 (e) Shape::new at rate 1/4: {e}");
    // the endpoints at another rate than the core
    let e = Shape::new(sh.name, sh.profile, sh.tokens, sh.width, sh.hidden, sh.q_heads, sh.head_dim, sh.kv_heads, sh.log_cols, 2, sh.f_e, sh.endpoint_rows, None, Some(4), None, None).expect_err("a W16R2 shape with rate-1/4 endpoints was built");
    assert!(e.contains("D59"), "{e}");
    // field writes: rate 1/4 with Q 256, and Q 256 alone at rate 1/2
    let mut quarter = sh.clone();
    (quarter.inv_rate, quarter.endpoint_inv_rate, quarter.opened_cols) = (4, 4, 256);
    let e = quarter.check_constructed().expect_err("CS-8 accepted a W16R2 shape at rate 1/4");
    assert!(e.contains("ruling CS-8") && e.contains("D59"), "{e}");
    eprintln!("W16R2 (e) a W16R2 shape written to rate 1/4, Q 256: {e}");
    let mut q256 = sh.clone();
    q256.opened_cols = 256;
    let e = q256.check_constructed().expect_err("CS-8 accepted a W16R2 shape at Q 256");
    assert!(e.contains("ruling CS-8") && e.contains("opened_cols"), "{e}");
    eprintln!("W16R2 (e) a W16R2 shape written to Q 256: {e}");
    // neither reaches a prover or a verifier
    let e = prove(&q256, &blk, copy(&w)).err().expect("the prover took a W16R2 shape at Q 256");
    assert!(e.contains("ruling CS-8"), "{e}");
    let honest = prove(&sh, &blk, copy(&w)).expect("the honest W16R2 rung core");
    for rogue in [&quarter, &q256] {
        let e = verify(rogue, &blk, &honest).expect_err("the verifier took a rogue W16R2 shape");
        assert!(e.contains("ruling CS-8"), "{e}");
    }
    // the W16 string cannot be re-rated
    let mut w16 = built(shape::W16_RUNG_H24);
    w16.inv_rate = 2;
    assert!(w16.check_constructed().is_err(), "a W16 shape at rate 1/2 passed CS-8");
    // W16 review F1's class, at every W16R2 string
    for spec in shape::W16R2_PROFILES.iter() {
        let mut f = Shape::rung_c6();
        f.profile = spec.profile;
        assert!(protocol::single_block_profile_allowed(&f).is_err(), "{}: the single-block path admitted a W16R2 string", spec.name);
        assert!(Layout::for_shape(&f).is_err(), "{}: Layout::for_shape accepted a frozen shape under a W16R2 string", spec.name);
    }
    verify(&sh, &blk, &honest).expect("the honest W16R2 rung core verifies");
}

/// **The dev rung's golden digest** (CPU), at the M4 byte-identity gate's
/// recipe (`range16_tests::rung_case`, `seeded_accuracy_digest`'s seed,
/// domain and text). Pinned: a change of any W16R2 byte fails here. The
/// honest core also verifies, and a changed `A` root is refused.
#[test]
fn w16r2_rung_core_proves_and_verifies_and_its_golden_digest_is_pinned() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    let d = seeded_digest(&sh, &blk, copy(&w));
    eprintln!("W16R2-GOLDEN {} cpu {d}", sh.name);
    assert!(d.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's seeded digest moved: {d} (pinned {W16R2_RUNG_GOLDEN})");
    let t = std::time::Instant::now();
    let core = prove(&sh, &blk, copy(&w)).unwrap();
    let prove_s = t.elapsed().as_secs_f64();
    let t = std::time::Instant::now();
    verify(&sh, &blk, &core).expect("the honest W16R2 rung core verifies");
    let verify_s = t.elapsed().as_secs_f64();
    let mut bad = prove(&sh, &blk, w).unwrap();
    bad.a_root[3] ^= 1;
    let e = verify(&sh, &blk, &bad).expect_err("a changed A root was accepted");
    let (bytes, a, h, m, slots) = core_bytes(&core);
    eprintln!("W16R2 rung core: prove {prove_s:.2} s, verify {verify_s:.2} s (CPU); core {bytes} B (A {a}, H {h}, M {m}, slots {slots}); a changed A root: {e}");
}

/// the first eight hex digits of the W16R2 rung's seeded CPU digest (at
/// `Q = 280` since F2's ruling; `334e168f` at `Q = 260`). D65(1), finding F12:
/// `96e4f0b6` under the `/2` profile and `M` from theta^1; it was `c6d5c2d8`
/// under the `/1` profile and theta^0 (theta^1 alone, still under `/1`, gave
/// `553137f1`: `results/zk60_f12_fix_20261104/REPIN.md`)
const W16R2_RUNG_GOLDEN: &str = "96e4f0b6";

/// **CPU = Metal at the W16R2 rung, and both equal the golden.** Toggles
/// `HL_GPU` in-process, so it is ignored and run alone by name.
#[cfg(feature = "gpu-metal")]
#[test]
#[ignore = "toggles HL_GPU in-process; run alone by name on a Mac"]
fn w16r2_rung_cpu_and_metal_digests_equal_the_golden() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu = seeded_digest(&sh, &blk, copy(&w));
    let before = crate::gpu::metal_sumcheck_stats().1;
    std::env::set_var("HL_GPU", "1");
    let metal = seeded_digest(&sh, &blk, w);
    std::env::remove_var("HL_GPU");
    let ran = crate::gpu::metal_sumcheck_stats().1 - before;
    eprintln!("W16R2-RUNG-DIGEST {} cpu {cpu} metal {metal} (device sumcheck rounds {ran:.4} s)", sh.name);
    assert_eq!(cpu, metal, "the Metal W16R2 rung proof's bytes differ from the CPU's");
    assert!(cpu.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's digest moved");
    assert!(ran > 0.0, "no sumcheck round ran on the device");
}

/// **[OPT-NEXT-2b] `HL_METAL_OPEN_FAST=1` (alone and combined with `HL_METAL_FUSED_RS=1`)
/// preserves the exact W16R2 rung golden digest `96e4f0b6`** and raises `OPEN_FAST_CALLS`
/// and `HOST_TILED_GATHER_CALLS` (exact count 2: A and H openings). Toggles `HL_GPU` and
/// process-wide test switches, so it is ignored and run alone by name on a Mac.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "OPT-NEXT-2b: toggles HL_GPU and open_fast/fused_rs in-process; run alone by name on a Mac"]
fn open_fast_w16r2_rung_golden() {
    struct Guard(Option<bool>, Option<bool>, Option<String>);
    impl Drop for Guard {
        fn drop(&mut self) {
            crate::gpu::set_open_fast_for_test(self.0);
            crate::gpu::set_fused_rs_for_test(self.1);
            match &self.2 {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Guard(
        crate::gpu::set_open_fast_for_test(Some(false)),
        crate::gpu::set_fused_rs_for_test(Some(false)),
        std::env::var("HL_GPU").ok(),
    );

    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::set_var("HL_GPU", "1");

    // 1. Baseline Metal (of0, frs0): golden digest and zero fast-path calls.
    let of0 = crate::gpu::open_fast_calls_for_test();
    let hg0 = crate::gpu::host_tiled_gather_calls_for_test();
    let frs0 = crate::gpu::fused_rs_calls_for_test();
    let base = seeded_digest(&sh, &blk, copy(&w));
    assert!(base.starts_with(W16R2_RUNG_GOLDEN), "W16R2 rung baseline digest moved: {base}");
    assert_eq!(crate::gpu::open_fast_calls_for_test() - of0, 0, "of0 executed open_zk_fast");
    assert_eq!(crate::gpu::host_tiled_gather_calls_for_test() - hg0, 0, "of0 executed host tiled gather");
    assert_eq!(crate::gpu::fused_rs_calls_for_test() - frs0, 0, "frs0 executed fused_rs");

    // 2. HL_METAL_OPEN_FAST=1 (of1, frs0): exact golden digest + A/H open_zk_fast & host gather.
    crate::gpu::set_open_fast_for_test(Some(true));
    let of1 = crate::gpu::open_fast_calls_for_test();
    let hg1 = crate::gpu::host_tiled_gather_calls_for_test();
    let frs1 = crate::gpu::fused_rs_calls_for_test();
    let fast = seeded_digest(&sh, &blk, copy(&w));
    let of_d1 = crate::gpu::open_fast_calls_for_test() - of1;
    let hg_d1 = crate::gpu::host_tiled_gather_calls_for_test() - hg1;
    let frs_d1 = crate::gpu::fused_rs_calls_for_test() - frs1;
    assert_eq!(fast, base, "W16R2 rung digest with open_fast=1 differs from baseline");
    assert!(fast.starts_with(W16R2_RUNG_GOLDEN), "W16R2 rung open_fast=1 digest is not golden: {fast}");
    assert_eq!(of_d1, 2, "W16R2 rung (of1+frs0): expected 2 open_zk_fast calls (A, H), got {of_d1}");
    assert_eq!(hg_d1, 2, "W16R2 rung (of1+frs0): expected 2 host tiled gather calls (A, H), got {hg_d1}");
    assert_eq!(frs_d1, 0, "W16R2 rung (of1+frs0): frs0 unexpectedly executed fused_rs");

    // 3. HL_METAL_FUSED_RS=1 + HL_METAL_OPEN_FAST=1 (of1, frs1): exact golden digest + all counters raised.
    crate::gpu::set_fused_rs_for_test(Some(true));
    let of2 = crate::gpu::open_fast_calls_for_test();
    let hg2 = crate::gpu::host_tiled_gather_calls_for_test();
    let frs2 = crate::gpu::fused_rs_calls_for_test();
    let both = seeded_digest(&sh, &blk, w);
    let of_d2 = crate::gpu::open_fast_calls_for_test() - of2;
    let hg_d2 = crate::gpu::host_tiled_gather_calls_for_test() - hg2;
    let frs_d2 = crate::gpu::fused_rs_calls_for_test() - frs2;
    assert_eq!(both, base, "W16R2 rung digest with fused_rs=1 + open_fast=1 differs from baseline");
    assert!(both.starts_with(W16R2_RUNG_GOLDEN), "W16R2 rung fused_rs=1 + open_fast=1 digest is not golden: {both}");
    assert_eq!(of_d2, 2, "W16R2 rung (of1+frs1): expected 2 open_zk_fast calls (A, H), got {of_d2}");
    assert_eq!(hg_d2, 2, "W16R2 rung (of1+frs1): expected 2 host tiled gather calls (A, H), got {hg_d2}");
    assert_eq!(frs_d2, 2, "W16R2 rung (of1+frs1): expected 2 fused_rs calls (A, H), got {frs_d2}");
    eprintln!(
        "OPT-NEXT-2b W16R2-RUNG {}: base={} of1={} (open_fast={of_d1}, host_gather={hg_d1}) frs1+of1={} (open_fast={of_d2}, host_gather={hg_d2}, fused_rs={frs_d2})",
        sh.name,
        &base[..8],
        &fast[..8],
        &both[..8]
    );
}

/// **[OPT-NEXT-2b M2] Run-level byte-identity & call-site coverage for EVERY swapped
/// `pcs::open_zk_fast` call site (`of0` vs `of1`)**:
/// * `protocol.rs:2162,2166` (single-block `prove_inner_at` IN/OUT endpoints) + `:2869,2875` (A/H),
/// * `run_fork.rs:1875,1879` (multi-block D55 fork-run join endpoints) + `boundary.rs:280` (W16R2 boundary),
/// * `token_io/stage_in_c.rs:385,388,391` (`a_open`, `h_open`, `ep_open`), and
/// * `token_io/stage_out_c.rs:644,647` (`a_open`, `h_open`) + `boundary.rs:280` (`b_open`).
///
/// Compares full serialized proof/wire bytes and final transcript state & counter for
/// `of0` vs `of1`, verifies every `of1` proof with its production verifier, and asserts
/// exact `OPEN_FAST_CALLS` & `HOST_TILED_GATHER_CALLS` deltas matching the device-stored
/// openings on every path. Toggles `HL_GPU` and process-wide switches, so it is ignored
/// and run alone by name on a Mac.
#[cfg(all(test, feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "OPT-NEXT-2b M2: toggles HL_GPU and open_fast in-process; run alone by name on a Mac"]
fn open_fast_all_call_sites_byte_identical() {
    use super::boundary;
    use super::token_io::{self as tio, classify, classify_run, classify_tied, run::VerifierPolicy, stage_in_c, stage_out_c};

    struct Guard {
        of: Option<bool>,
        st: Option<bool>,
        hg: Option<bool>,
        frs: Option<bool>,
        gpu: Option<String>,
    }
    impl Drop for Guard {
        fn drop(&mut self) {
            crate::gpu::set_open_fast_for_test(self.of);
            crate::gpu::set_open_skip_tables_for_test(self.st);
            crate::gpu::set_open_host_gather_for_test(self.hg);
            crate::gpu::set_fused_rs_for_test(self.frs);
            match &self.gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Guard {
        of: crate::gpu::set_open_fast_for_test(Some(false)),
        st: crate::gpu::set_open_skip_tables_for_test(None),
        hg: crate::gpu::set_open_host_gather_for_test(None),
        frs: crate::gpu::set_fused_rs_for_test(Some(false)),
        gpu: std::env::var("HL_GPU").ok(),
    };
    std::env::set_var("HL_GPU", "1");

    let pos_tag = |tr: &Transcript| -> [u8; 32] {
        let mut c = Transcript::clone_state(tr);
        let v = c.challenge_fp2_vec(2);
        let mut out = [0u8; 32];
        out[..16].copy_from_slice(&v[0].to_bytes());
        out[16..].copy_from_slice(&v[1].to_bytes());
        out
    };

    // ---- 1. Single-block prove_inner_at (protocol.rs:2162,2166 endpoints + :2869,2875 A/H) ----
    {
        let sh = Shape::rung_g();
        let (public, ff, input) = super::grow_tests::tame_case(&sh);
        let wit = super::witness::build_shaped(&sh, &public, &ff, &input).expect("rung_g witness");
        let ids = Ids::new(&sh).expect("rung_g ids");
        let plane = |p: usize| -> Vec<i16> {
            wit.planes[p].iter().map(|v| i16::try_from(*v).expect("endpoint word")).collect()
        };
        let (pin, pout) = (plane(ids.at(A_X)), plane(ids.at(A_X2)));
        let blk = BlockPublic::new(public, ff);
        let lay = Layout::for_shape(&sh).expect("rung_g layout");
        let ntt = NttTables::new(protocol::ntt_log_at(&sh));

        // (1a) Full serialized wire Receipt & transcript byte-identity (of0 vs of1) on shared
        //      device-stored endpoints + seeded prove_core (4 openings: A, H, IN, OUT).
        let (exp_eq, owners_eq) = prepare_endpoints(
            IoSpec::new_shaped(&sh, [0x41; 32], 0, 0).expect("rung_g IoSpec"),
            &pin,
            &pout,
        )
        .expect("rung_g prepare_endpoints");
        let [ein, eout] = protocol::check_endpoints(&sh, &exp_eq, owners_eq).expect("check_endpoints");
        assert!(matches!(ein.cm.store, Store::Device(_)), "rung_g IN endpoint not on Metal");
        assert!(matches!(eout.cm.store, Store::Device(_)), "rung_g OUT endpoint not on Metal");
        let run_single = |open_fast: bool| -> (Vec<u8>, [u8; 32], u64, u64, u64) {
            crate::gpu::set_open_fast_for_test(Some(open_fast));
            let of_b = crate::gpu::open_fast_calls_for_test();
            let hg_b = crate::gpu::host_tiled_gather_calls_for_test();
            let mut rng = ZkRng::new(0x51A1, b"open-fast-m2-single");
            let mut tr = protocol::transcript(&blk, &exp_eq, &lay);
            let binding = tr.state();
            let mut ph = super::timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let core = protocol::prove_core(
                &sh,
                &lay,
                &blk,
                copy(&wit),
                [ein.data.as_slice(), eout.data.as_slice()],
                &ntt,
                &mut rng,
                &mut tr,
                &mut ph,
                &mut phases,
                &mut tick,
            )
            .expect("rung_g prove_core");
            let [ic, oc] = core.io_claims;
            protocol::check_endpoint_opening(&ic, &sh, &tr).expect("check IN");
            let in_open = crate::pcs::open_zk_fast(&ein, &ic, &mut tr);
            protocol::check_endpoint_opening(&oc, &sh, &tr).expect("check OUT");
            let out_open = crate::pcs::open_zk_fast(&eout, &oc, &mut tr);
            let receipt = Receipt {
                a_root: core.a_root,
                h_root: core.h_root,
                mask_root: core.mask_root,
                slots: core.slots,
                mask_open: core.mask_open,
                a_open: core.a_open,
                h_open: core.h_open,
                io_open: [in_open, out_open],
            };
            let bytes = wire::encode(&receipt, &binding, &lay).expect("wire::encode rung_g");
            protocol::verify_inner_at(&sh, &blk, &exp_eq, &receipt).expect("verify_inner_at rung_g");
            (
                bytes,
                tr.state(),
                tr.counter(),
                crate::gpu::open_fast_calls_for_test() - of_b,
                crate::gpu::host_tiled_gather_calls_for_test() - hg_b,
            )
        };
        let (sb0, ss0, sc0, sof0, shg0) = run_single(false);
        let (sb1, ss1, sc1, sof1, shg1) = run_single(true);
        assert_eq!((sof0, shg0), (0, 0), "prove_inner_at of0 unexpectedly ran open_fast/host gather");
        assert_eq!((sof1, shg1), (4, 4), "prove_inner_at of1 expected 4 fast openings (A, H, IN, OUT)");
        assert_eq!(sb1, sb0, "prove_inner_at full receipt bytes differ (of1 vs of0)");
        assert_eq!((ss1, sc1), (ss0, sc0), "prove_inner_at transcript state/counter differ (of1 vs of0)");
        drop((ein, eout));

        // (1b) Direct production prove_inner_at call site with of1 (protocol.rs:2162,2166).
        let (exp_live, owners_live) = prepare_endpoints(
            IoSpec::new_shaped(&sh, [0x42; 32], 0, 0).expect("rung_g IoSpec live"),
            &pin,
            &pout,
        )
        .expect("rung_g prepare_endpoints live");
        crate::gpu::set_open_fast_for_test(Some(true));
        let of_p = crate::gpu::open_fast_calls_for_test();
        let hg_p = crate::gpu::host_tiled_gather_calls_for_test();
        let (rc_live, _) = protocol::prove_inner_at(&sh, &blk, wit, &exp_live, owners_live).expect("prove_inner_at live of1");
        assert_eq!(crate::gpu::open_fast_calls_for_test() - of_p, 4, "live prove_inner_at expected 4 fast openings");
        assert_eq!(crate::gpu::host_tiled_gather_calls_for_test() - hg_p, 4, "live prove_inner_at expected 4 host gathers");
        protocol::verify_inner_at(&sh, &blk, &exp_live, &rc_live).expect("verify_inner_at live of1");
        eprintln!("OPT-NEXT-2b M2 [prove_inner_at]: of0 == of1 ({} B) + live verified (4/4 fast openings)", sb1.len());
    }

    // ---- 2. Multi-block run_fork (L = 2, W16R2_RUNG_H24) + boundary.rs:280 + run_fork.rs:1875,1879 ----
    {
        let rr2 = RungRun::new(shape::W16R2_RUNG_H24, 2);

        // (2a) Direct production prove_run_with_forks call site with of1:
        //      2 forks * (A + H) + 1 boundary B_0 + 2 endpoints (IN, OUT) = 7 device openings.
        let (st_live, owners_live) = rr2.statement(0x43);
        let mut src_live = rr2.chain();
        let blocks_live = rr2.blocks();
        let fr_live = ForkRun::new(&st_live, D55OptIn::unreviewed_prototype()).expect("ForkRun");
        crate::gpu::set_open_fast_for_test(Some(true));
        let of_f = crate::gpu::open_fast_calls_for_test();
        let hg_f = crate::gpu::host_tiled_gather_calls_for_test();
        let (rc_live, _) = super::run::fork::prove_run_with_forks(&fr_live, &blocks_live, &mut src_live, owners_live, 2)
            .expect("prove_run_with_forks of1");
        assert_eq!(
            crate::gpu::open_fast_calls_for_test() - of_f,
            7,
            "L=2 run_fork of1 expected 7 fast openings (4 fork A/H + 1 boundary + 2 endpoints)"
        );
        assert_eq!(
            crate::gpu::host_tiled_gather_calls_for_test() - hg_f,
            7,
            "L=2 run_fork of1 expected 7 host gathers"
        );
        super::run::fork::verify_run_with_forks(&fr_live, &blocks_live, &rc_live, 2)
            .expect("verify_run_with_forks of1");

        // (2b) Exact byte-identity (of0 vs of1) of the W16R2 rate-1/2 Q=280 join openings:
        //      PreparedBoundary::into_opening (boundary.rs:280) + IN/OUT endpoints (run_fork.rs:1875,1879).
        let (exp2, owners2) = prepare_endpoints(
            IoSpec::new_shaped(&rr2.sh, [0x44; 32], 0, 0).expect("W16R2 IoSpec"),
            &rr2.input,
            &rr2.output,
        )
        .expect("W16R2 prepare_endpoints");
        let [ein2, eout2] = protocol::check_endpoints(&rr2.sh, &exp2, owners2).expect("W16R2 check_endpoints");
        let b_spec2 = st_live.boundary_spec(0).expect("W16R2 boundary_spec 0");
        let b_words2: Vec<Fp> = rr2.planes[0].iter().map(|&x| Fp::from_i64(i64::from(x))).collect();
        let ntt2 = NttTables::new(protocol::ntt_log_at(&rr2.sh));
        let tag2 = rr2.sh.hash_tag();
        let make_b2 = || {
            boundary::prepare(&b_spec2, &b_words2, &ntt2, &mut ZkRng::new(0xB200, b"open-fast-m2-b2"), &tag2)
                .expect("W16R2 boundary::prepare")
        };
        let b2_0 = make_b2();
        let b2_1 = make_b2();
        assert_eq!(b2_0.root(), b2_1.root(), "seeded W16R2 boundary roots must match");
        let sh2_0 = st_live.stage_shape(0).expect("stage_shape 0");
        let sh2_1 = st_live.stage_shape(1).expect("stage_shape 1");
        let b_m0 = b_spec2.mask_row(0).expect("mask_row 0");
        let b_m1 = b_spec2.mask_row(1).expect("mask_row 1");
        let lay2_0 = Layout::for_shape(&sh2_0).expect("layout 0").with_io_mask_rows([b_m0, b_m0]);
        let lay2_1 = Layout::for_shape(&sh2_1).expect("layout 1").with_io_mask_rows([b_m1, b_m0]);
        let w2_0 = super::witness::build_accuracy(&rr2.sh, &rr2.public, &rr2.ff, &rr2.data, &rr2.xs[0]).expect("w2_0");
        let w2_1 = super::witness::build_accuracy(&rr2.sh, &rr2.public, &rr2.ff, &rr2.data, &rr2.xs[1]).expect("w2_1");
        let mut ph = super::timing::Phases::start();
        let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
        let mut tr_c0 = Transcript::new_tagged(b"open-fast-m2-fork0", *tag2.transcript_key().expect("keyed"));
        let core0 = protocol::prove_core(
            &sh2_0,
            &lay2_0,
            &rr2.blk,
            w2_0,
            [ein2.data.as_slice(), b2_0.data()],
            &ntt2,
            &mut ZkRng::new(0xB201, b"open-fast-m2-k0"),
            &mut tr_c0,
            &mut ph,
            &mut phases,
            &mut tick,
        )
        .expect("fork 0 prove_core");
        let mut tr_c1 = Transcript::new_tagged(b"open-fast-m2-fork1", *tag2.transcript_key().expect("keyed"));
        let core1 = protocol::prove_core(
            &sh2_1,
            &lay2_1,
            &rr2.blk,
            w2_1,
            [b2_0.data(), eout2.data.as_slice()],
            &ntt2,
            &mut ZkRng::new(0xB202, b"open-fast-m2-k1"),
            &mut tr_c1,
            &mut ph,
            &mut phases,
            &mut tick,
        )
        .expect("fork 1 prove_core");
        let [ic0, oc0] = core0.io_claims;
        let [ic1, oc1] = core1.io_claims;
        let mut b_claims2 = oc0;
        b_claims2.extend(ic1);

        let run_join = |open_fast: bool, b_owner: boundary::PreparedBoundary| -> (Vec<u8>, [u8; 32], u64, u64, u64) {
            crate::gpu::set_open_fast_for_test(Some(open_fast));
            let of_b = crate::gpu::open_fast_calls_for_test();
            let hg_b = crate::gpu::host_tiled_gather_calls_for_test();
            let mut tr = Transcript::new_tagged(b"open-fast-m2-join", *tag2.transcript_key().expect("keyed"));
            let b_open = b_owner.into_opening(&b_spec2, &b_claims2, &mut tr).expect("boundary into_opening");
            protocol::check_endpoint_opening(&ic0, &rr2.sh, &tr).expect("check IN");
            let in_open = crate::pcs::open_zk_fast(&ein2, &ic0, &mut tr);
            protocol::check_endpoint_opening(&oc1, &rr2.sh, &tr).expect("check OUT");
            let out_open = crate::pcs::open_zk_fast(&eout2, &oc1, &mut tr);
            let mut buf = Vec::new();
            b_open.write_bytes(&mut buf);
            in_open.write_bytes(&mut buf);
            out_open.write_bytes(&mut buf);
            (
                buf,
                tr.state(),
                tr.counter(),
                crate::gpu::open_fast_calls_for_test() - of_b,
                crate::gpu::host_tiled_gather_calls_for_test() - hg_b,
            )
        };
        let (jb0, js0, jc0, jof0, jhg0) = run_join(false, b2_0);
        let (jb1, js1, jc1, jof1, jhg1) = run_join(true, b2_1);
        assert_eq!((jof0, jhg0), (0, 0), "run_fork join of0 unexpectedly ran open_fast/host gather");
        assert_eq!((jof1, jhg1), (3, 3), "run_fork join of1 expected 3 fast openings (B_0, IN, OUT)");
        assert_eq!(jb1, jb0, "run_fork W16R2 join opening bytes differ (of1 vs of0)");
        assert_eq!((js1, jc1), (js0, jc0), "run_fork W16R2 join transcript state/counter differ (of1 vs of0)");
        drop((ein2, eout2));
        eprintln!("OPT-NEXT-2b M2 [run_fork+boundary W16R2 L=2]: join of0 == of1 ({} B) + live verified (7/7 fast openings)", jb1.len());
    }

    // ---- 3. Classifier stages IN-C, interior blocks+boundaries, OUT-C ----
    //         (token_io/stage_in_c.rs:385,388,391 + boundary.rs:280 + token_io/stage_out_c.rs:644,647)
    {
        let sh_c = Shape::rung_tc(&super::trained_calib_tests::rung_tc_calibration()).expect("rung_tc");
        let l_c = 2usize;
        let (w0_c, _) = super::trained_calib_tests::trained_dense_words(&sh_c, super::trained_calib_tests::TRAINED_BANDS);
        let c_blocks: Vec<BlockPublic> = (0..l_c)
            .map(|k| {
                let mut w = w0_c.clone();
                for (i, m) in w.iter_mut().enumerate() {
                    let len = m.len();
                    m.rotate_left((k * (7 + i)) % len);
                }
                let (p, f) = super::dense_tests::statement_of_words(&sh_c, &w);
                BlockPublic::new(p, f)
            })
            .collect();
        let c_recs: Vec<LayerRecord> = c_blocks.iter().enumerate().map(|(k, b)| LayerRecord::of_block(k as u32, b, vec![])).collect();
        let c_src = ModelSource {
            kind: SourceKind::PublicSyntheticRecipe,
            repo: "hashline/token-io-r1/synthetic".into(),
            revision: "token-io-r1".into(),
            weights_sha256: [0; 32],
            config_sha256: [0; 32],
            checkpoint_parameters: 0,
            checkpoint_layers: l_c as u32,
        };
        let mut c_prov = Provenance::recipe("token-io-r1/synthetic", 1.0 / 512.0, [5; 32], [6; 32]);
        c_prov.rope_theta = shape::trained_rope_theta(sh_c.profile).expect("trained_rope_theta");
        let c_cal = IntegerCalibration::as_the_code_proves(&sh_c, &c_prov);
        let c_model = TrainedModelStatement::new(&sh_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC, c_src.clone(), c_cal.clone(), c_recs.clone())
            .or_else(|_| TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(&sh_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC, c_src, c_cal, c_recs))
            .expect("classifier model statement");
        let lcg = |s: &mut u64| -> u64 {
            *s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            *s >> 33
        };
        let (v_c, d_c) = (300usize, sh_c.width);
        let mut s_emb = 0x636c_6173u64;
        let emb_c: Vec<i16> = (0..v_c * d_c).map(|_| (lcg(&mut s_emb) % 12_001) as i16 - 6_000).collect();
        let mut s_w = 0x6d61_7267u64;
        let w_c: Vec<i16> = (0..d_c)
            .map(|_| (lcg(&mut s_w) % 65_535) as i16 - 32_767)
            .map(|x| if x == i16::MIN { x + 1 } else { x })
            .collect();
        let c_tables = classify::ClassifierTables::new(v_c, d_c, emb_c, w_c).expect("ClassifierTables");
        let c_norm = tio::FinalNorm { g0: 127, cn: 2048, tn: 11, ceps: 33_554_467 };
        let c_policy = classify::policy_rung_dev();
        let c_bound = classify_tied::BoundClassifierTables::synthetic_for_relation_tests(
            c_tables.clone(),
            1,
            c_norm,
            &sh_c,
            super::run::RUN_PROFILE_CLASSIFY_RUNG_TC,
            &c_model,
            &c_policy,
        )
        .expect("BoundClassifierTables");
        let n_content = sh_c.tokens - c_policy.prefix.len() - c_policy.suffix.len();
        let mut s_tok = 0x1000u64;
        let content_ids: Vec<u64> = (0..n_content)
            .map(|_| c_policy.num_special + lcg(&mut s_tok) % (c_policy.v as u64 - c_policy.num_special))
            .collect();
        let cp = classify::ClassifierProfile::new(&sh_c, &c_tables, 1, c_norm, &c_policy, n_content, tio::Tier::R1_MVP).expect("ClassifierProfile");
        let full_tokens = classify::item_tokens(&c_policy, &content_ids);
        let honest_c = classify_run::honest_classify(&vec![sh_c.clone(); l_c], &cp, &c_tables, &c_blocks, &full_tokens).expect("honest_classify");
        let c_ctx = *blake3::hash(b"opt-next-2b m2: classifier run context").as_bytes();
        let ep_spec = classify::input_endpoint_spec(&sh_c, c_ctx, &cp).expect("input_endpoint_spec");
        let c_tag = sh_c.hash_tag();
        let c_ntt_ep = NttTables::new(ep_spec.enc_log());
        let make_ep = || -> crate::pcs::CommittedZk {
            let mut rng = ZkRng::new(0xE1C0, b"open-fast-m2-ep");
            let params = ep_spec.params();
            let n = params.cols();
            let first_mask = ep_spec.data_rows();
            let mut data = vec![Fp::ZERO; ep_spec.commitment_rows() * n];
            data[..honest_c.in_plane.len()].copy_from_slice(&honest_c.in_plane);
            for x in &mut data[first_mask * n..] {
                *x = rng.fp();
            }
            let mut cm = crate::pcs::commit_zk_owned_tagged(&params, data, &c_ntt_ep, &ZkOpts::standard(&params), &mut rng, &c_tag);
            cm.mask_rows = vec![first_mask, first_mask + 1];
            cm.prox_mask_row = Some(first_mask + 2);
            cm
        };
        let ep_root = make_ep().commitment().root;
        let c_st = classify::ClassifyRunStatement::new(
            RunShape::new(sh_c.clone(), l_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC).expect("RunShape"),
            c_ctx,
            c_blocks.iter().map(|b| b.digest()).collect(),
            &c_model,
            &c_bound,
            &c_policy,
            n_content,
            tio::Tier::R1_MVP,
            ep_root,
            honest_c.out_values.verdict,
        )
        .expect("ClassifyRunStatement");
        let c_ntt = NttTables::new(c_st.ntt_log());

        let run_classify = |open_fast: bool| -> (Vec<Vec<u8>>, [u8; 32], u64, [u64; 4], [u64; 4]) {
            crate::gpu::set_open_fast_for_test(Some(open_fast));
            let mut rng = ZkRng::new(0xC1A5, b"open-fast-m2-classify");
            let mut tr = c_st.transcript().expect("classify transcript");
            let binding = tr.state();
            let mut segs = Vec::with_capacity(l_c + 2);
            let mut of_counts = [0u64; 4];
            let mut hg_counts = [0u64; 4];

            // Stage IN-C (stage_in_c.rs:385,388,391 -> 3 openings: A, H, ep)
            let start = pos_tag(&tr);
            let in_lay = stage_in_c::layout(&sh_c, &cp);
            let b0 = c_st.boundary_spec(0).expect("b0");
            let of_b = crate::gpu::open_fast_calls_for_test();
            let hg_b = crate::gpu::host_tiled_gather_calls_for_test();
            let inp = stage_in_c::prove(
                &in_lay,
                &cp,
                &c_tables,
                honest_c.stage_in.clone(),
                &b0,
                &honest_c.b_in,
                make_ep(),
                &c_ntt,
                &mut rng,
                &mut tr,
                &c_tag,
            )
            .expect("stage_in_c::prove");
            of_counts[0] = crate::gpu::open_fast_calls_for_test() - of_b;
            hg_counts[0] = crate::gpu::host_tiled_gather_calls_for_test() - hg_b;
            let end = pos_tag(&tr);
            segs.push(c_st.in_geom(&in_lay).encode(&inp.seg, &binding, &start, &end).expect("encode IN-C"));
            let mut pending = inp.pending_b;
            let mut prev = (b0, inp.b_owner);

            // Interior blocks 0..2 + boundary openings B_0, B_1 (protocol.rs + boundary.rs:280 -> 3 openings each)
            for k in 0..l_c {
                let mut ph = super::timing::Phases::start();
                let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
                let start = pos_tag(&tr);
                tr.absorb_u64(b"pb-run-stage", (k + 1) as u64);
                tr.absorb(b"pb-run-block", &c_st.block_digests[k]);
                let spec = c_st.boundary_spec(k + 1).expect("bspec");
                let words: Vec<Fp> = honest_c.planes[k].iter().map(|x| Fp::from_i64(i64::from(*x))).collect();
                let cur = boundary::prepare(&spec, &words, &c_ntt, &mut rng, &c_tag).expect("boundary::prepare");
                protocol::absorb_root(&mut tr, b"B", &cur.root(), spec.commitment_rows(), spec.log_n());
                let lay = c_st.block_layout(k).expect("block_layout");
                let ssh = c_st.stage_shape(k).expect("stage_shape");
                let wit = copy(honest_c.witnesses[k].as_ref().expect("block witness"));
                let of_b = crate::gpu::open_fast_calls_for_test();
                let hg_b = crate::gpu::host_tiled_gather_calls_for_test();
                let core = protocol::prove_core(
                    &ssh,
                    &lay,
                    &c_blocks[k],
                    wit,
                    [prev.1.data(), cur.data()],
                    &c_ntt,
                    &mut rng,
                    &mut tr,
                    &mut ph,
                    &mut phases,
                    &mut tick,
                )
                .expect("classify block prove_core");
                let [ic, oc] = core.io_claims;
                let mut claims = std::mem::take(&mut pending);
                claims.extend(ic);
                let (pspec, powner) = prev;
                let in_open = powner.into_opening(&pspec, &claims, &mut tr).expect("classify boundary into_opening");
                of_counts[k + 1] = crate::gpu::open_fast_calls_for_test() - of_b;
                hg_counts[k + 1] = crate::gpu::host_tiled_gather_calls_for_test() - hg_b;
                pending = oc;
                let end = pos_tag(&tr);
                let seg = wire::Segment {
                    b6b_open: core.b6b_open,
                    b_root: Some(cur.root()),
                    a_root: core.a_root,
                    h_root: core.h_root,
                    mask_root: core.mask_root,
                    slots: core.slots,
                    mask_open: core.mask_open,
                    a_open: core.a_open,
                    h_open: core.h_open,
                    in_open,
                    out_open: None,
                };
                segs.push(
                    wire::encode_segment(&seg, &lay, c_st.block_geom(k).expect("block_geom"), &binding, &start, &end)
                        .expect("encode block segment"),
                );
                prev = (spec, cur);
            }

            // Stage OUT-C (stage_out_c.rs:644,647 + boundary.rs:280 -> 3 openings: A, H, B_out)
            let start = pos_tag(&tr);
            let out_lay = stage_out_c::layout(&sh_c, &cp);
            let (bspec, bowner) = prev;
            let of_b = crate::gpu::open_fast_calls_for_test();
            let hg_b = crate::gpu::host_tiled_gather_calls_for_test();
            let outp = stage_out_c::prove(
                &out_lay,
                &cp,
                &c_tables,
                honest_c.stage_out.clone(),
                c_st.verdict(),
                &bspec,
                bowner,
                pending,
                (l_c + 1) as u64,
                &c_ntt,
                &mut rng,
                &mut tr,
                &c_tag,
            )
            .expect("stage_out_c::prove");
            of_counts[3] = crate::gpu::open_fast_calls_for_test() - of_b;
            hg_counts[3] = crate::gpu::host_tiled_gather_calls_for_test() - hg_b;
            let end = pos_tag(&tr);
            segs.push(
                c_st.out_geom(&out_lay)
                    .expect("out_geom")
                    .encode(&outp.seg, &binding, &start, &end)
                    .expect("encode OUT-C"),
            );

            (segs, tr.state(), tr.counter(), of_counts, hg_counts)
        };

        let (cs0, cst0, ccnt0, cof0, chg0) = run_classify(false);
        let (cs1, cst1, ccnt1, cof1, chg1) = run_classify(true);
        assert_eq!(cof0, [0, 0, 0, 0], "classifier of0 unexpectedly ran open_fast");
        assert_eq!(chg0, [0, 0, 0, 0], "classifier of0 unexpectedly ran host gather");
        assert_eq!(cof1, [3, 3, 3, 3], "classifier of1 expected [3, 3, 3, 3] fast openings (IN-C, blk0, blk1, OUT-C)");
        assert_eq!(chg1, [3, 3, 3, 3], "classifier of1 expected [3, 3, 3, 3] host gathers");
        assert_eq!(cs1, cs0, "classifier full wire segments differ (of1 vs of0)");
        assert_eq!((cst1, ccnt1), (cst0, ccnt0), "classifier final transcript state/counter differ (of1 vs of0)");
        classify_run::verify_classify_run(&c_st, &c_blocks, &c_bound, &cs1, VerifierPolicy { min_whole_run_bits: 93 })
            .expect("verify_classify_run of1");
        eprintln!(
            "OPT-NEXT-2b M2 [stage_in_c + blocks/boundaries + stage_out_c]: of0 == of1 ({:?} B) + verified (12/12 fast openings)",
            cs1.iter().map(|s| s.len()).collect::<Vec<_>>()
        );
    }
}

/// **[A11] the pool a proof runs in changes no byte (CPU).** The seeded W16R2
/// rung proof as a fork worker's own pool runs it (`run_fork.rs`,
/// `HL_D55_FORK_POOL`): inside a rayon pool of one thread, of two and of three,
/// and on the global pool. Every digest is the golden.
#[test]
fn a11_w16r2_rung_golden_inside_small_rayon_pools() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    for threads in [Some(1usize), Some(2), Some(3), None] {
        let d = match threads {
            Some(t) => rayon::ThreadPoolBuilder::new().num_threads(t).build().expect("a rayon pool").install(|| seeded_digest(&sh, &blk, copy(&w))),
            None => seeded_digest(&sh, &blk, copy(&w)),
        };
        eprintln!("A11-POOLS {}: rayon pool {threads:?}: {d}", sh.name);
        assert!(d.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's digest moved inside a pool of {threads:?} threads: {d}");
    }
}

/// **[A11] the same on the device, concurrently.** Three seeded W16R2 rung
/// proofs at once, each inside its own rayon pool of `t` threads (1, 2, 6), as
/// three fork workers with their own pools run them: every digest is the CPU's,
/// which is the golden. Toggles `HL_GPU` in-process, so it is ignored and run
/// alone by name (`HL_GPU_REQUIRED=1`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A11: toggles HL_GPU in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn a11_w16r2_rung_digests_in_per_fork_pools_on_the_device() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu = seeded_digest(&sh, &blk, copy(&w));
    assert!(cpu.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's digest moved");
    std::env::set_var("HL_GPU", "1");
    for t in [1usize, 2, 6] {
        let before = crate::gpu::metal_sumcheck_stats().1;
        let got: Vec<String> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..3)
                .map(|_| {
                    let (sh, blk, w) = (&sh, &blk, copy(&w));
                    s.spawn(move || rayon::ThreadPoolBuilder::new().num_threads(t).build().expect("a rayon pool").install(|| seeded_digest(sh, blk, w)))
                })
                .collect();
            hs.into_iter().map(|h| h.join().expect("a proof thread")).collect()
        });
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        eprintln!("A11-POOLS {} on the device: three concurrent proofs, each in its own pool of {t}: {:?} (device sumcheck rounds {ran:.4} s)", sh.name, got.iter().map(|d| &d[..8]).collect::<Vec<_>>());
        for d in &got {
            assert_eq!(d, &cpu, "a Metal W16R2 rung proof inside a pool of {t} threads differs from the CPU's");
        }
        assert!(ran > 0.0, "no sumcheck round ran on the device");
    }
    std::env::remove_var("HL_GPU");
}

/// **[A12] the device-built slot tables change no byte.** The seeded W16R2 rung
/// proof on the device with a device slot's tables built on the HOST
/// (`HL_METAL_DEVICE_TABLES=0`'s path) and on the DEVICE (`=1`'s), alone and as
/// three concurrent proofs each in its own rayon pool (1, 2 and 6 threads, as
/// fork workers run them): every digest is the CPU's, which is the golden, and
/// the device arm really built tables on the device. Toggles `HL_GPU`
/// in-process, so it is ignored and run alone by name (`HL_GPU_REQUIRED=1`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A12: toggles HL_GPU in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn a12_w16r2_rung_golden_with_the_slot_tables_built_on_the_host_and_on_the_device() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu = seeded_digest(&sh, &blk, copy(&w));
    assert!(cpu.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's digest moved");
    std::env::set_var("HL_GPU", "1");
    use super::argument::{DT_DEVICE, DT_HOST, DT_SYNC};
    for (on, mode) in [("host", DT_HOST), ("device (ahead of the first round)", DT_DEVICE), ("device (own command buffer)", DT_SYNC)] {
        super::argument::set_device_tables_for_test(Some(mode));
        let b0 = crate::gpu::MetalTables::build_stats();
        let alone = seeded_digest(&sh, &blk, copy(&w));
        let got: Vec<String> = std::thread::scope(|s| {
            let hs: Vec<_> = [1usize, 2, 6]
                .into_iter()
                .map(|t| {
                    let (sh, blk, w) = (&sh, &blk, copy(&w));
                    s.spawn(move || rayon::ThreadPoolBuilder::new().num_threads(t).build().expect("a rayon pool").install(|| seeded_digest(sh, blk, w)))
                })
                .collect();
            hs.into_iter().map(|h| h.join().expect("a proof thread")).collect()
        });
        let b1 = crate::gpu::MetalTables::build_stats();
        let builds: Vec<u64> = b1.iter().zip(b0.iter()).map(|(a, b)| a - b).collect();
        eprintln!("A12-TABLES {} tables on the {on}: alone {}, three concurrent {:?}; device builds (builds, device tables, host tables, views, copies, resident, deferred, left to the host) {builds:?}", sh.name, &alone[..8], got.iter().map(|d| &d[..8]).collect::<Vec<_>>());
        assert_eq!(alone, cpu, "a Metal W16R2 rung proof with the tables on the {on} differs from the CPU's");
        for d in &got {
            assert_eq!(d, &cpu, "a concurrent Metal W16R2 rung proof with the tables on the {on} differs from the CPU's");
        }
        match mode {
            DT_HOST => assert_eq!(builds[0], 0, "the host arm built tables on the device: {builds:?}"),
            _ => {
                // four proofs, several device slots each, every one reading the
                // committed rows from the commitments' resident copies
                assert!(builds[0] >= 4 * 4 && builds[1] > 0 && builds[5] > 0 && builds[3] == 0 && builds[4] == 0 && builds[7] == 0, "the device arm's builds: {builds:?}");
                assert_eq!(builds[6] > 0, mode == DT_DEVICE, "the deferred builds: {builds:?}");
            }
        }
    }
    super::argument::set_device_tables_for_test(None);
    std::env::remove_var("HL_GPU");
}

/// **[A7] the queues change no byte, under concurrency.** The seeded W16R2 rung
/// proof on six threads at once, as six fork workers would run: first with every
/// thread's command buffers on the one shared queue, then on six queues (one per
/// thread). Every thread's digest must equal the CPU's and the golden. The second
/// arm also records the GPU timeline and checks its clock against the host's: each
/// command buffer begins, is committed, starts and ends on the GPU, and is seen
/// complete in that order (to 1 ms), and the six threads used six queues.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A7: toggles HL_GPU and the queue count in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn a7_w16r2_rung_digests_on_six_threads_at_one_and_at_six_queues() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu = seeded_digest(&sh, &blk, copy(&w));
    assert!(cpu.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's digest moved");
    std::env::set_var("HL_GPU", "1");
    let own = crate::gpu::metal_set_queues_for_test(false);
    for (q, per_thread) in [("shared", false), ("thread", true)] {
        crate::gpu::metal_set_queues_for_test(per_thread);
        let before = crate::gpu::metal_sumcheck_stats().1;
        let h0 = if per_thread { Some(crate::gpu::gpu_timeline_start()) } else { None };
        let t = std::time::Instant::now();
        let got: Vec<String> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..6)
                .map(|_| {
                    let (sh, blk, w) = (&sh, &blk, copy(&w));
                    s.spawn(move || seeded_digest(sh, blk, w))
                })
                .collect();
            hs.into_iter().map(|h| h.join().expect("a proof thread")).collect()
        });
        let wall = t.elapsed().as_secs_f64();
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        eprintln!("A7-QUEUES {} queues {q}: six concurrent seeded proofs in {wall:.2} s (device sumcheck rounds {ran:.4} s); digests {:?}", sh.name, got.iter().map(|d| &d[..8]).collect::<Vec<_>>());
        for d in &got {
            assert_eq!(d, &cpu, "a concurrent Metal W16R2 rung proof at {q} queues differs from the CPU's");
        }
        assert!(ran > 0.0, "no sumcheck round ran on the device");
        if let Some(h0) = h0 {
            let spans = crate::gpu::gpu_timeline_take();
            eprintln!("A7-QUEUES timeline at {q} queues:\n{}", crate::gpu::gpu_timeline_report(&spans, h0, h0 + wall));
            assert!(spans.len() > 6, "the timeline recorded {} command buffers", spans.len());
            let eps = 1e-3;
            for s in &spans {
                assert!(s.begin <= s.committed + eps && s.committed <= s.gpu_start + eps && s.gpu_start <= s.gpu_end && s.gpu_end <= s.done + eps, "a command buffer's times are out of order: {s:?}");
                assert!(s.begin >= h0 - eps && s.done <= h0 + wall + eps, "a command buffer outside the window: {s:?}");
            }
            // every thread on its own queue, and the six proof threads on six
            let mut pairs: Vec<(u32, u32)> = spans.iter().filter(|s| s.tag != "wprod").map(|s| (s.thread, s.queue)).collect();
            pairs.sort();
            pairs.dedup();
            let mut queues: Vec<u32> = pairs.iter().map(|p| p.1).collect();
            queues.dedup();
            assert!(pairs.iter().all(|&(t, q)| q == t + 1), "a thread's command buffers were not on its own queue: {pairs:?}");
            assert!(queues.len() >= 6, "six proof threads used the queues {queues:?}");
        }
    }
    crate::gpu::metal_set_queues_for_test(own);
    std::env::remove_var("HL_GPU");
}

// ------------------------------------------------- the PCS-level control rig

/// One commitment at a given PCS geometry, under a profile's hash tag, with
/// four data rows, one site mask row and the proximity mask row, and one
/// masked sum claim over the data rows and the site row (its row weights are
/// 1 on rows 0..=4). The verifier is `zkp_core::pcs::verify_zk_tagged`, on a
/// transcript under the profile's key that has absorbed the root.
struct Rig {
    sh: Shape,
    params: PcsParams,
    zko: ZkOpts,
    tag: HashTag,
    ntt: NttTables,
}

const DATA_ROWS: usize = 4;
const ROWS: usize = DATA_ROWS + 2;

impl Rig {
    fn at(sh: &Shape, params: PcsParams, q_pad: usize) -> Rig {
        Rig { sh: sh.clone(), params, zko: ZkOpts { q_pad, coset: Fp::new(7) }, tag: sh.hash_tag(), ntt: NttTables::new(params.log_cols + params.inv_rate.trailing_zeros()) }
    }
    /// the profile's own regular-commitment geometry
    fn profile(sh: &Shape) -> Rig {
        let p = protocol::pcs_params_at(sh);
        Rig::at(sh, p, ZkOpts::standard(&p).q_pad)
    }
    fn n(&self) -> usize {
        self.params.cols()
    }
    fn nn(&self) -> usize {
        self.params.enc_cols()
    }
    /// `(1 - (e + 1)/N)^Q` at this rig's geometry (unique decoding)
    fn bound(&self) -> f64 {
        2f64.powf(shape::column_term_log2(ColumnRegime::UniqueDecoding, self.params.log_cols as usize, self.params.inv_rate, self.params.num_col_checks))
    }
    /// `K = n + q_pad`, the dimension of the row code
    fn k(&self) -> usize {
        self.n() + self.zko.q_pad
    }
    /// `e = floor((N - K)/2)`, `K = n + q_pad`
    fn e(&self) -> usize {
        (self.nn() - self.k()) / 2
    }
    fn matrix(&self, seed: u64) -> Vec<Fp> {
        let n = self.n();
        let mut rng = ZkRng::new(seed, b"w16r2 control matrix");
        let mut d: Vec<Fp> = (0..DATA_ROWS * n).map(|_| Fp::from_i64((rng.fp().0 % 256) as i64 - 128)).collect();
        d.extend(rng.fp_vec(2 * n));
        d
    }
    fn claim(&self, data: &[Fp]) -> ZClaim {
        let (n, ln) = (self.n(), self.params.log_cols);
        let value = data[..(DATA_ROWS + 1) * n].iter().fold(Fp::ZERO, |a, x| a.add(*x));
        ZClaim {
            parts: vec![
                ZPart { slice: Slice { offset: 0, log_size: ln + DATA_ROWS.trailing_zeros() }, coef: Fp2::ONE, point: vec![] },
                ZPart { slice: Slice { offset: DATA_ROWS * n, log_size: ln }, coef: Fp2::ONE, point: vec![] },
            ],
            value: Fp2::new(value, Fp::ZERO),
        }
    }
    fn commit(&self, data: Vec<Fp>, seed: u64) -> CommittedZk<NoExternal> {
        let mut rng = ZkRng::new(seed, b"w16r2 control commit");
        let mut c = zpcs::commit_zk_owned_with_tag(&zpcs::Cpu, &self.params, data, &self.ntt, &self.zko, &mut rng, &self.tag);
        c.mask_rows = vec![DATA_ROWS];
        c.prox_mask_row = Some(DATA_ROWS + 1);
        c
    }
    fn transcript(&self, root: &[u8; 32]) -> Transcript {
        let mut tr = protocol::tagged_transcript(&self.sh, b"zk60 W16R2 pcs control");
        tr.absorb(b"root", root);
        tr
    }
    fn verify(&self, com: &Commitment, claims: &[ZClaim], o: &OpeningZk) -> Result<(), String> {
        let mut vt = self.transcript(&com.root);
        zpcs::verify_zk_tagged(&self.params, &self.zko, com, claims, o, &self.ntt, &mut vt, &self.tag)
    }
}

/// re-hash the host store's columns into the tree under the tag (after the
/// encoded matrix was edited): the salts stay the commitment's own
fn reroot(c: &mut CommittedZk<NoExternal>, tag: &HashTag) {
    let (rows, nn) = (c.cm.rows, c.cm.params.enc_cols());
    let Store::Host { encoded } = &c.cm.store else { panic!("a CPU commitment") };
    let leaves = zpcs::hash_columns_keyed(encoded, rows, nn, tag.column_key());
    let salted = leaves.iter().zip(c.salts.iter()).map(|(l, s)| zpcs::salt_leaf_keyed(l, s, tag.leaf_key())).collect();
    c.cm.tree = MerkleTree::build_keyed(salted, tag.node_key());
}

/// a FAR matrix: row 0 of every listed encoded column moved by a nonzero
/// value, then committed (re-rooted). The data, pads and salts are the
/// honest ones, so the honest clear vectors are what a cheater sends.
fn corrupt(c: &mut CommittedZk<NoExternal>, tag: &HashTag, cols: &[usize], seed: u64) {
    let mut rng = ZkRng::new(seed, b"w16r2 control corrupt");
    let Store::Host { encoded } = &mut c.cm.store else { panic!("a CPU commitment") };
    for &j in cols {
        let mut d = rng.fp();
        if d.is_zero() {
            d = Fp::ONE;
        }
        encoded[j] = encoded[j].add(d);
    }
    reroot(c, tag);
}

/// `k` distinct column indices in `[0, nn)`, from a seed (chosen with no
/// transcript at all)
fn distinct_columns(k: usize, nn: usize, seed: u64) -> Vec<usize> {
    let mut rng = ZkRng::new(seed, b"w16r2 control columns");
    let mut all: Vec<usize> = (0..nn).collect();
    for i in 0..k {
        let j = i + (rng.fp().0 as usize) % (nn - i);
        all.swap(i, j);
    }
    all.truncate(k);
    all
}

/// What a cheating opener does differently from `zkp_core::pcs::open_zk`.
#[derive(Default, Clone)]
struct Cheat {
    /// added to the first PAD entry of the group vector (`v[n]`)
    group_pad: Option<Fp2>,
    /// added to the first pad entry of the proximity vector
    prox_pad: Option<Fp2>,
    /// open THESE columns instead of the ones the transcript draws
    preset: Option<Vec<usize>>,
    /// open as if row 0 of `[data | pads]` were moved by THIS whole vector
    /// (`n + q` entries): each clear vector moves by its own row-0 weight
    /// times it (`lambda` for the group vector, `rho_0` for the proximity
    /// vector) — control (f)'s close-case cheater and control (d)'s
    /// forgeries (review F1)
    row0_shift: Option<Vec<Fp>>,
}

/// `open_zk`'s transcript order, written out so a cheater can deviate: the
/// group's lambda, the proximity rho, `rho^T [data | pads]` for both, the
/// two absorbs, the indices, the columns with their salts and paths. With
/// `Cheat::default()` it reproduces `open_zk` byte for byte (asserted by the
/// controls before any cheat is used).
fn open_as(c: &CommittedZk<NoExternal>, tr: &mut Transcript, cheat: &Cheat) -> (OpeningZk, Vec<usize>, [Vec<Fp2>; 2]) {
    let (rows, n, q, nn) = (c.cm.rows, c.cm.params.cols(), c.zk.q_pad, c.cm.params.enc_cols());
    let lam = tr.challenge_fp2_vec(1)[0];
    let rho_g: Vec<Fp2> = (0..rows).map(|i| if i <= DATA_ROWS { lam } else { Fp2::ZERO }).collect();
    let rho_p = tr.challenge_fp2_vec(rows);
    let fold = |rho: &[Fp2]| -> Vec<Fp2> {
        let mut v = vec![Fp2::ZERO; n + q];
        for i in 0..rows {
            for j in 0..n {
                v[j] = v[j].add(rho[i].mul_base(c.data[i * n + j]));
            }
            for k in 0..q {
                v[n + k] = v[n + k].add(rho[i].mul_base(c.pads[i * q + k]));
            }
        }
        v
    };
    let (mut g, mut p) = (fold(&rho_g), fold(&rho_p));
    if let Some(d) = cheat.group_pad {
        g[n] = g[n].add(d);
    }
    if let Some(d) = cheat.prox_pad {
        p[n] = p[n].add(d);
    }
    if let Some(d) = &cheat.row0_shift {
        assert_eq!(d.len(), n + q, "a row-0 shift is one whole clear vector");
        for (k, x) in d.iter().enumerate() {
            g[k] = g[k].add(rho_g[0].mul_base(*x));
            p[k] = p[k].add(rho_p[0].mul_base(*x));
        }
    }
    tr.absorb_fp2(b"pcs-vec", &g);
    tr.absorb_fp2(b"pcs-prox", &p);
    let drawn = tr.challenge_indices(c.cm.params.num_col_checks, nn);
    let idx = cheat.preset.clone().unwrap_or_else(|| drawn.clone());
    let Store::Host { encoded } = &c.cm.store else { panic!("a CPU commitment") };
    let columns = idx.iter().map(|&j| (j, (0..rows).map(|i| encoded[i * nn + j]).collect(), c.salts[j], c.cm.tree.path(j))).collect();
    (OpeningZk { group_vecs: vec![g], prox_vec: p, columns }, drawn, [rho_g, rho_p])
}

fn bytes_of(o: &OpeningZk) -> Vec<u8> {
    let mut b = Vec::new();
    o.write_bytes(&mut b);
    b
}

/// the replica opener IS `open_zk` when nothing is cheated (at this rig)
fn assert_the_replica_is_open_zk(rig: &Rig, seed: u64) {
    let data = rig.matrix(seed);
    let claims = [rig.claim(&data)];
    let c = rig.commit(data, seed);
    let root = c.commitment().root;
    let real = zpcs::open_zk(&c, &claims, &mut rig.transcript(&root));
    let (mine, _, _) = open_as(&c, &mut rig.transcript(&root), &Cheat::default());
    assert_eq!(bytes_of(&real), bytes_of(&mine), "the replica opener is not open_zk");
    rig.verify(&c.commitment(), &claims, &mine).expect("the honest replica opening verifies");
}

// ------------------------------------------------------------ control (a)

/// **D59 control (a): a far matrix.** A cheater commits a matrix whose
/// encoded rows are NOT close to codewords — `e + 1` columns off the honest
/// encoding, `e = floor((N - K)/2)`, i.e. just beyond the unique-decoding
/// radius the lemma counts at — and opens the honest clear vectors. At the
/// W16R2 profile's own geometry (`n = 2^14`, `N = 2^15`,
/// `Q = W16R2_OPENED_COLS`, its keys) the verifier must reject at the column
/// test; the miss probability is `(1 - (e+1)/N)^Q` (2^-113.93 at `Q = 280`).
/// Then at a toy rate-1/2 geometry (`n = 16`, `N = 32`, `Q = 4`, `e = 6`)
/// where that probability is 0.373, the empirical acceptance rate must sit
/// at the bound (for this attack the bound is exact) within 5 sigma; review
/// F7: 40,000 seeds (the first 4,000 sat 2 sigma low).
#[test]
fn w16r2_control_a_a_far_matrix_is_rejected_at_the_column_test() {
    let sh = built(shape::W16R2_RUNG_H24);
    let rig = Rig::profile(&sh);
    let (q, n) = (shape::W16R2_OPENED_COLS, 1usize << shape::W16R2_LOG_COLS);
    let nn = n * shape::W16R2_INV_RATE;
    assert_eq!((rig.n(), rig.nn(), rig.zko.q_pad, rig.e()), (n, nn, q, (nn - n - q) / 2));
    assert_the_replica_is_open_zk(&rig, 1);
    let data = rig.matrix(2);
    let claims = [rig.claim(&data)];
    let mut c = rig.commit(data, 2);
    let far = distinct_columns(rig.e() + 1, rig.nn(), 3);
    corrupt(&mut c, &rig.tag, &far, 4);
    let root = c.commitment().root;
    let (o, drawn, _) = open_as(&c, &mut rig.transcript(&root), &Cheat::default());
    let hit = drawn.iter().filter(|j| far.contains(j)).count();
    let e = rig.verify(&c.commitment(), &claims, &o).expect_err("CONTROL (a): A FAR MATRIX WAS ACCEPTED");
    assert!(e.contains("disagrees with clear vector"), "{e}");
    eprintln!("W16R2 control (a) far matrix ({} of {} columns off the code, e = {}), {hit} of {} sampled columns in the far set: REJECTED: {e}", far.len(), rig.nn(), rig.e(), drawn.len());
    // the same rejection at the W16R2 8B profile's keys (the same geometry)
    let rig8 = Rig::profile(&built(shape::W16R2_8B_T128_H24));
    let data = rig8.matrix(5);
    let claims = [rig8.claim(&data)];
    let mut c = rig8.commit(data, 5);
    corrupt(&mut c, &rig8.tag, &distinct_columns(rig8.e() + 1, rig8.nn(), 6), 7);
    let (o, _, _) = open_as(&c, &mut rig8.transcript(&c.commitment().root), &Cheat::default());
    let e = rig8.verify(&c.commitment(), &claims, &o).expect_err("CONTROL (a) at the 8B keys: ACCEPTED");
    assert!(e.contains("disagrees with clear vector"), "{e}");
    // THE MEASURABLE GEOMETRY
    let toy = Rig::at(&sh, PcsParams { log_cols: 4, inv_rate: 2, num_col_checks: 4 }, 4);
    assert_eq!((toy.n(), toy.nn(), toy.e()), (16, 32, 6));
    assert_the_replica_is_open_zk(&toy, 8);
    let trials = 40_000u64;
    let mut accepted = 0u64;
    for t in 0..trials {
        let data = toy.matrix(100 + t);
        let claims = [toy.claim(&data)];
        let mut c = toy.commit(data, 100 + t);
        corrupt(&mut c, &toy.tag, &distinct_columns(toy.e() + 1, toy.nn(), 20_000 + t), 40_000 + t);
        let (o, _, _) = open_as(&c, &mut toy.transcript(&c.commitment().root), &Cheat::default());
        accepted += u64::from(toy.verify(&c.commitment(), &claims, &o).is_ok());
    }
    let (rate, bound) = (accepted as f64 / trials as f64, toy.bound());
    let sigma = (bound * (1.0 - bound) / trials as f64).sqrt();
    eprintln!("W16R2 control (a) toy rate 1/2 (n 16, N 32, Q 4, e 6): {accepted} of {trials} far matrices accepted = {rate:.4}; the lemma's (1 - (e+1)/N)^Q = {bound:.4} (sigma {sigma:.4})");
    assert!(rate <= bound + 5.0 * sigma, "the far-matrix acceptance rate {rate} exceeds the lemma's bound {bound}");
    assert!(rate >= bound - 5.0 * sigma, "the far-matrix acceptance rate {rate} is far below the exact rate {bound}: the rig does not model the attack");
}

// ------------------------------------------------------------ control (b)

/// **D59 control (b): a wrong opened column.** At the profile geometry: a
/// sampled column whose entries are not the committed ones (Merkle), and a
/// committed column (valid path) at an index the transcript did not draw.
/// Then on a REAL W16R2 rung block proof, both edits on `A` and on `H`.
#[test]
fn w16r2_control_b_a_wrong_opened_column_is_rejected() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    let rig = Rig::profile(&sh);
    let data = rig.matrix(11);
    let claims = [rig.claim(&data)];
    let c = rig.commit(data, 11);
    let root = c.commitment().root;
    let (honest, drawn, _) = open_as(&c, &mut rig.transcript(&root), &Cheat::default());
    rig.verify(&c.commitment(), &claims, &honest).expect("the honest opening");
    let mut o = honest.clone();
    o.columns[0].1[2] = o.columns[0].1[2].add(Fp::ONE);
    let e = rig.verify(&c.commitment(), &claims, &o).expect_err("CONTROL (b): AN EDITED COLUMN WAS ACCEPTED");
    assert!(e.contains("Merkle path"), "{e}");
    eprintln!("W16R2 control (b) an opened column with one entry changed: REJECTED: {e}");
    let other = (0..rig.nn()).find(|j| !drawn.contains(j)).unwrap();
    let mut o = honest.clone();
    let Store::Host { encoded } = &c.cm.store else { panic!() };
    o.columns[0] = (other, (0..ROWS).map(|i| encoded[i * rig.nn() + other]).collect(), c.salts[other], c.cm.tree.path(other));
    let e = rig.verify(&c.commitment(), &claims, &o).expect_err("CONTROL (b): A COMMITTED COLUMN AT AN UNDRAWN INDEX WAS ACCEPTED");
    assert!(e.contains("!= sampled"), "{e}");
    eprintln!("W16R2 control (b) a committed column (valid path) at an undrawn index: REJECTED: {e}");
    // a real block proof
    let core = prove(&sh, &blk, w).unwrap();
    verify(&sh, &blk, &core).expect("the honest W16R2 rung core");
    for which in ["A", "H"] {
        let mut bad = CoreProof { b6b_open: None, slots: core.slots.clone(), mask_open: core.mask_open.clone(), a_open: core.a_open.clone(), h_open: core.h_open.clone(), io_claims: core.io_claims.clone(), order: core.order.clone(), ..core };
        let o = if which == "A" { &mut bad.a_open } else { &mut bad.h_open };
        o.columns[0].1[0] = o.columns[0].1[0].add(Fp::ONE);
        let e = verify(&sh, &blk, &bad).expect_err("CONTROL (b): AN EDITED BLOCK COLUMN WAS ACCEPTED");
        assert!(e.starts_with(&format!("{which}: pcs zk: Merkle path")), "{e}");
        eprintln!("W16R2 control (b) rung block, one {which} column entry changed: REJECTED: {e}");
        let mut bad = CoreProof { b6b_open: None, slots: core.slots.clone(), mask_open: core.mask_open.clone(), a_open: core.a_open.clone(), h_open: core.h_open.clone(), io_claims: core.io_claims.clone(), order: core.order.clone(), ..core };
        let o = if which == "A" { &mut bad.a_open } else { &mut bad.h_open };
        let k = (1..o.columns.len()).find(|&k| o.columns[k].0 != o.columns[0].0).unwrap();
        o.columns.swap(0, k);
        let e = verify(&sh, &blk, &bad).expect_err("CONTROL (b): SWAPPED BLOCK COLUMNS WERE ACCEPTED");
        assert!(e.starts_with(&format!("{which}: pcs zk: column index")), "{e}");
        eprintln!("W16R2 control (b) rung block, two {which} columns (each with its valid path) swapped: REJECTED: {e}");
    }
}

// ------------------------------------------------------------ control (c)

/// **D59 control (c): a column set chosen before the challenge.** The
/// cheater fixes `Q` column indices with no transcript at all, commits a
/// matrix that is honest on exactly those columns and off the code
/// everywhere else (far: `N - Q` columns), and opens its own set. Every
/// per-column check passes on that set (shown with the verifier's own
/// algebra: Merkle path under the keys, and `rho^T column = Enc(v)[j]` for
/// both vectors), so the ONLY objection is that the indices are not the
/// transcript's: the verifier must reject at the index check.
#[test]
fn w16r2_control_c_a_column_set_chosen_before_the_challenge_is_rejected() {
    let sh = built(shape::W16R2_RUNG_H24);
    let rig = Rig::profile(&sh);
    let q = rig.params.num_col_checks;
    let preset = distinct_columns(q, rig.nn(), 21);
    let data = rig.matrix(22);
    let claims = [rig.claim(&data)];
    let mut c = rig.commit(data, 22);
    let rest: Vec<usize> = (0..rig.nn()).filter(|j| !preset.contains(j)).collect();
    corrupt(&mut c, &rig.tag, &rest, 23);
    let com = c.commitment();
    let (o, drawn, [rho_g, rho_p]) = open_as(&c, &mut rig.transcript(&com.root), &Cheat { preset: Some(preset.clone()), ..Cheat::default() });
    // THE POSITIVE CONTROL: on its own set, every column check passes
    let pows = zpcs::coset_powers(rig.zko.coset, rig.nn());
    let enc = |v: &[Fp2]| -> (Vec<Fp>, Vec<Fp>) {
        let n = rig.n();
        let re: Vec<Fp> = v.iter().map(|x| x.c0).collect();
        let im: Vec<Fp> = v.iter().map(|x| x.c1).collect();
        let (mut a, mut b) = (vec![Fp::ZERO; rig.nn()], vec![Fp::ZERO; rig.nn()]);
        zpcs::encode_row_zk(&rig.ntt, &re[..n], &re[n..], &pows, &mut a);
        zpcs::encode_row_zk(&rig.ntt, &im[..n], &im[n..], &pows, &mut b);
        (a, b)
    };
    let encs = [enc(&o.group_vecs[0]), enc(&o.prox_vec)];
    for (j, col, salt, path) in &o.columns {
        let leaf = zpcs::salt_leaf_keyed(&zpcs::hash_columns_keyed(col, col.len(), 1, rig.tag.column_key())[0], salt, rig.tag.leaf_key());
        assert!(MerkleTree::verify_path_keyed(&com.root, *j, &leaf, path, rig.tag.node_key()), "a preset column's path fails");
        for (rho, (re, im)) in [&rho_g, &rho_p].into_iter().zip(encs.iter()) {
            let acc = (0..ROWS).fold(Fp2::ZERO, |a, i| a.add(rho[i].mul_base(col[i])));
            assert_eq!(acc, Fp2::new(re[*j], im[*j]), "a preset column disagrees with a clear vector: the positive control is broken");
        }
    }
    let caught = drawn.iter().filter(|j| !preset.contains(j)).count();
    let e = rig.verify(&com, &claims, &o).expect_err("CONTROL (c): A PRE-CHOSEN COLUMN SET WAS ACCEPTED");
    assert!(e.contains("!= sampled"), "{e}");
    eprintln!("W16R2 control (c) {q} columns chosen before any challenge, the matrix honest on them and off the code on the other {} (every per-column check passes on the preset: positive control); {caught} of the {q} transcript-drawn columns are off the code: REJECTED: {e}", rest.len());
}

// ------------------------------------------- the close-case machinery (F1)

/// The evaluation point of each encoded column at `rig`'s geometry: column
/// `j` of `encode_row_zk` is `f(h w^j)`, `h` the coset generator and `w` the
/// size-`N` root `NttTables::forward` evaluates at (natural order; the
/// tables' top root to the power `2^max_log / N`). Checked, not assumed:
/// [`close_case`] asserts that a polynomial built from these points vanishes
/// exactly where it was built to, through the production encoder.
fn coset_points(rig: &Rig) -> Vec<Fp> {
    let (nn, top) = (rig.nn(), rig.ntt.max_log as usize);
    let w = rig.ntt.roots[top].pow(((1usize << top) / nn) as u64);
    let mut x = rig.zko.coset;
    (0..nn)
        .map(|_| {
            let v = x;
            x = x.mul(w);
            v
        })
        .collect()
}

/// `prod_{j in at} (X - xs[j])`, coefficients lowest first
fn vanishing_on(xs: &[Fp], at: &[usize]) -> Vec<Fp> {
    let mut c = Vec::with_capacity(at.len() + 1);
    c.push(Fp::ONE);
    for &j in at {
        let x = xs[j];
        c.push(Fp::ZERO);
        for i in (1..c.len()).rev() {
            c[i] = c[i - 1].sub(c[i].mul(x));
        }
        c[0] = c[0].mul(x).neg();
    }
    c
}

/// the `N` coset evaluations of a polynomial of degree `< N` (coefficients
/// lowest first): `encode_row_zk`'s last two steps
fn coset_evals(rig: &Rig, coeffs: &[Fp]) -> Vec<Fp> {
    let pows = zpcs::coset_powers(rig.zko.coset, rig.nn());
    let mut out = vec![Fp::ZERO; rig.nn()];
    for (i, c) in coeffs.iter().enumerate() {
        out[i] = c.mul(pows[i]);
    }
    rig.ntt.forward(&mut out);
    out
}

/// `encode_row_zk` of one base-field clear vector `[message | pads]`
fn encode_vec(rig: &Rig, v: &[Fp]) -> Vec<Fp> {
    let n = rig.n();
    let pows = zpcs::coset_powers(rig.zko.coset, rig.nn());
    let mut out = vec![Fp::ZERO; rig.nn()];
    zpcs::encode_row_zk(&rig.ntt, &v[..n], &v[n..], &pows, &mut out);
    out
}

/// A polynomial of degree `< K = n + q` as the clear vector
/// `[message | pads]` whose `encode_row_zk` it is. The encoder writes
/// `f = f_data + (X^n - 1) g` with `f_data` the message's interpolant on
/// `G_n` and `g` the pads as coefficients, so `g = f[n..n+q]`,
/// `f_data = f[..n] + g` (on the low `q` coefficients), and the message is
/// `f_data` on `G_n`.
fn as_clear_vector(rig: &Rig, f: &[Fp]) -> Vec<Fp> {
    let (n, q) = (rig.n(), rig.zko.q_pad);
    assert!(f.len() <= n + q && q <= n, "a polynomial of {} coefficients is not below K = {}", f.len(), n + q);
    let mut f = f.to_vec();
    f.resize(n + q, Fp::ZERO);
    let pads = f[n..].to_vec();
    let mut msg = f[..n].to_vec();
    for (m, p) in msg.iter_mut().zip(pads.iter()) {
        *m = m.add(*p);
    }
    rig.ntt.forward(&mut msg);
    msg.extend(pads);
    msg
}

/// **THE POSITIVE CONTROL'S MEASUREMENT:** every encoded column at which
/// either clear vector of `o` disagrees with `rho^T U`, `U` the COMMITTED
/// encoded matrix — the columns `verify_zk_tagged` objects to when it draws
/// one, computed over all `N` with the verifier's own algebra
fn disagreeing_columns(rig: &Rig, c: &CommittedZk<NoExternal>, o: &OpeningZk, rhos: &[Vec<Fp2>; 2]) -> Vec<usize> {
    let (rows, nn) = (c.cm.rows, rig.nn());
    let Store::Host { encoded } = &c.cm.store else { panic!("a CPU commitment") };
    let enc2 = |v: &[Fp2]| -> (Vec<Fp>, Vec<Fp>) {
        let re: Vec<Fp> = v.iter().map(|x| x.c0).collect();
        let im: Vec<Fp> = v.iter().map(|x| x.c1).collect();
        (encode_vec(rig, &re), encode_vec(rig, &im))
    };
    let encs = [enc2(&o.group_vecs[0]), enc2(&o.prox_vec)];
    (0..nn)
        .filter(|&j| {
            rhos.iter().zip(encs.iter()).any(|(rho, (re, im))| {
                let acc = (0..rows).fold(Fp2::ZERO, |a, i| a.add(rho[i].mul_base(encoded[i * nn + j])));
                acc != Fp2::new(re[j], im[j])
            })
        })
        .collect()
}

/// a CLOSE matrix: row 0 of every listed encoded column moved by `by[j]`,
/// then committed (re-rooted); the data, pads and salts are the honest ones
fn shift_row0(c: &mut CommittedZk<NoExternal>, tag: &HashTag, cols: &[usize], by: &[Fp]) {
    let Store::Host { encoded } = &mut c.cm.store else { panic!("a CPU commitment") };
    for &j in cols {
        encoded[j] = encoded[j].add(by[j]);
    }
    reroot(c, tag);
}

/// **The lemma's close case at one geometry** (the review's
/// `review_logs/close_case_attack.py`, in the zkp-core encoder's own
/// convention): the `N` columns split at random into `Z` (`K - 1` of them),
/// `S` (`s_len`) and `R` (the rest, `N - K + 1 - s_len`), and
/// `D0 = prod_{z in Z} (X - x_z)`, the codeword of degree `K - 1` that
/// vanishes on `Z` and nowhere else.
struct CloseCase {
    s: Vec<usize>,
    /// sorted
    r: Vec<usize>,
    /// `D0` on the coset (zero exactly on `Z`)
    d0: Vec<Fp>,
    /// `D0` as a clear vector `[message | pads]` (`n + q` entries)
    dec: Vec<Fp>,
}

fn close_case(rig: &Rig, xs: &[Fp], s_len: usize, seed: u64) -> CloseCase {
    let (nn, k) = (rig.nn(), rig.k());
    let perm = distinct_columns(nn, nn, seed);
    let (z, rest) = perm.split_at(k - 1);
    let (s, r) = rest.split_at(s_len);
    let coeffs = vanishing_on(xs, z);
    assert_eq!(coeffs.len(), k, "D0 is not of degree K - 1");
    let d0 = coset_evals(rig, &coeffs);
    let mut zs = z.to_vec();
    zs.sort_unstable();
    let zeros: Vec<usize> = (0..nn).filter(|&j| d0[j].is_zero()).collect();
    assert_eq!(zeros, zs, "D0 does not vanish exactly on Z: these are not the encoder's evaluation points");
    let dec = as_clear_vector(rig, &coeffs);
    assert_eq!(encode_vec(rig, &dec), d0, "dec(D0) does not encode to D0 under encode_row_zk's convention");
    let mut r = r.to_vec();
    r.sort_unstable();
    CloseCase { s: s.to_vec(), r, d0, dec }
}

/// One attempt of the close-case cheater (control (f)), or, with `S` empty,
/// of the max-agreement forger against an honest matrix (control (d)), at
/// `rig`: a fresh honest matrix, its row 0 moved by `D0` on `S` and
/// committed; a FALSE claim (the true value plus `<dec(D0)[..n], 1>`, which
/// the moved group vector satisfies); both clear vectors moved by their
/// row-0 weight times `dec(D0)`, absorbed, the drawn columns opened. Returns
/// the verifier's verdict, the positive control (every column where a clear
/// vector disagrees with `rho^T U`) and the drawn indices.
fn close_attempt(rig: &Rig, cc: &CloseCase, seed: u64) -> (Result<(), String>, Vec<usize>, Vec<usize>) {
    let n = rig.n();
    let data = rig.matrix(seed);
    let mut claim = rig.claim(&data);
    let t0 = cc.dec[..n].iter().fold(Fp::ZERO, |a, x| a.add(*x));
    assert!(!t0.is_zero(), "<dec(D0), 1> is zero: the moved claim would be the true one");
    claim.value = claim.value.add(Fp2::from_base(t0));
    let mut c = rig.commit(data, seed);
    if !cc.s.is_empty() {
        shift_row0(&mut c, &rig.tag, &cc.s, &cc.d0);
    }
    let com = c.commitment();
    let (o, drawn, rhos) = open_as(&c, &mut rig.transcript(&com.root), &Cheat { row0_shift: Some(cc.dec.clone()), ..Cheat::default() });
    let bad = disagreeing_columns(rig, &c, &o, &rhos);
    (rig.verify(&com, &[claim], &o), bad, drawn)
}

/// `(rate, sigma)` of `accepted` of `trials` against an exact probability
fn rate_and_sigma(accepted: u64, trials: u64, exact: f64) -> (f64, f64) {
    (accepted as f64 / trials as f64, (exact * (1.0 - exact) / trials as f64).sqrt())
}

// ------------------------------------------------------------ control (d)

/// **D59 control (d): a forged clear vector against an honest matrix.** The
/// pads are message symbols of the row code (`K = n + Q`), so a clear
/// vector's pad entries are bound like its data entries. At the profile
/// geometry, and on a real block proof: the first pad entry of a clear
/// vector + 1 (which `<v[..n], c>` never reads, so the claim check passes),
/// absorbed and the columns redrawn, is rejected at the column test.
///
/// **Review F1 (iii): that edit measures nothing as a rate.** It moves the
/// encoding by `delta (x^n - 1)`, which is nonzero at EVERY point of the
/// coset, so its acceptance is exactly 0 — asserted as such below (all `N`
/// columns disagree), no longer as "below the bound". The forgeries whose
/// rates DO measure the column test, at the toy rate-1/2 geometry over
/// 20,000 seeds each, with the positive control (the disagreeing columns are
/// exactly the predicted set) on every seed:
/// * **the max-agreement forgery** (the review's fix): the honest matrix, a
///   FALSE claim, both clear vectors moved by `dec(D0)`, `D0` the codeword
///   vanishing on `K - 1` chosen columns: accepted at exactly
///   `((K - 1)/N)^Q` (0.1243 at the toy), within 5 sigma both ways;
/// * **the best PAD-ONLY forgery**: the pad halves moved by `delta`,
///   `delta = prod (X - x_z)` over `q - 1` chosen columns — the most zeros a
///   pad-only change can have, since `x^n - 1` has none on the coset — with
///   the (true) claim: accepted at exactly `((q - 1)/N)^Q` (7.7e-5 at the
///   toy, 1.5 expected acceptances), at most 5 sigma above.
///
/// At the profile geometry the max-agreement forgery is rejected too, its
/// exact rate printed from `W16R2_OPENED_COLS`.
#[test]
fn w16r2_control_d_a_forged_pad_half_is_rejected() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    let rig = Rig::profile(&sh);
    let n = rig.n();
    for (what, cheat, vec) in [
        ("the group vector's first pad entry + 1", Cheat { group_pad: Some(Fp2::ONE), ..Cheat::default() }, 0),
        ("the proximity vector's first pad entry + 1", Cheat { prox_pad: Some(Fp2::ONE), ..Cheat::default() }, 1),
    ] {
        let data = rig.matrix(31);
        let claims = [rig.claim(&data)];
        let c = rig.commit(data, 31);
        let (o, _, _) = open_as(&c, &mut rig.transcript(&c.commitment().root), &cheat);
        let e = rig.verify(&c.commitment(), &claims, &o).expect_err("CONTROL (d): A FORGED PAD HALF WAS ACCEPTED");
        assert!(e.contains(&format!("disagrees with clear vector {vec}")), "{e}");
        eprintln!("W16R2 control (d) {what} (absorbed, columns redrawn; the claim check passes): REJECTED: {e}");
    }
    // the max-agreement forgery at the profile geometry
    let (nn, k, q) = (rig.nn(), rig.k(), rig.zko.q_pad);
    assert_eq!((rig.params.num_col_checks, q), (shape::W16R2_OPENED_COLS, shape::W16R2_OPENED_COLS));
    let cc = close_case(&rig, &coset_points(&rig), 0, 32);
    let (v, bad, _) = close_attempt(&rig, &cc, 33);
    assert_eq!(bad, cc.r, "POSITIVE CONTROL: the max-agreement forgery does not fail exactly on the N - K + 1 columns outside Z");
    let e = v.expect_err("CONTROL (d): THE MAX-AGREEMENT FORGERY WAS ACCEPTED AT THE PROFILE");
    assert!(e.contains("disagrees with clear vector 0"), "{e}");
    eprintln!(
        "W16R2 control (d) profile geometry (n {n}, N {nn}, Q {q}, K {k}): the max-agreement forgery (honest U, a false claim, both vectors + dec(D0), D0 zero on K - 1 = {} columns) disagrees on exactly {} columns; accepted with probability ((K - 1)/N)^Q = 2^{:.3}: REJECTED: {e}",
        k - 1,
        bad.len(),
        q as f64 * ((k - 1) as f64 / nn as f64).log2()
    );
    // ---- the measurable geometry
    let toy = Rig::at(&sh, PcsParams { log_cols: 4, inv_rate: 2, num_col_checks: 4 }, 4);
    let (tn, tnn, tk, tq) = (toy.n(), toy.nn(), toy.k(), toy.zko.q_pad);
    assert_eq!((tn, tnn, tk, tq), (16, 32, 20, 4));
    let xs = coset_points(&toy);
    // (1) the +1 pad edit: every column disagrees, so the rate is exactly 0
    let mut accepted = 0u64;
    for t in 0..4000u64 {
        let data = toy.matrix(200 + t);
        let claims = [toy.claim(&data)];
        let c = toy.commit(data, 200 + t);
        let delta = Fp2::new(Fp::new(1 + t), Fp::new(t / 3));
        let (o, _, rhos) = open_as(&c, &mut toy.transcript(&c.commitment().root), &Cheat { group_pad: Some(delta), ..Cheat::default() });
        assert_eq!(disagreeing_columns(&toy, &c, &o, &rhos).len(), tnn, "toy seed {t}: a pad entry + delta agrees with the matrix at some column (x^n - 1 vanishes nowhere on the coset)");
        accepted += u64::from(toy.verify(&c.commitment(), &claims, &o).is_ok());
    }
    assert_eq!(accepted, 0, "a pad entry + delta was accepted although it disagrees at every column");
    eprintln!("W16R2 control (d) toy rate 1/2 (n 16, N 32, Q 4): the first pad entry + delta disagrees at all {tnn} columns on each of 4000 seeds, so it is accepted exactly never: {accepted} of 4000");
    let trials = 20_000u64;
    // (2) the max-agreement forgery
    let mut accepted = 0u64;
    for t in 0..trials {
        let cc = close_case(&toy, &xs, 0, 500_000 + t);
        let (v, bad, _) = close_attempt(&toy, &cc, 600_000 + t);
        assert_eq!(bad, cc.r, "toy seed {t}: POSITIVE CONTROL: the max-agreement forgery does not fail exactly outside Z");
        accepted += u64::from(v.is_ok());
    }
    let exact = ((tk - 1) as f64 / tnn as f64).powi(tq as i32);
    let (rate, sigma) = rate_and_sigma(accepted, trials, exact);
    eprintln!("W16R2 control (d) toy rate 1/2: the max-agreement forgery (both vectors + dec(D0), D0 zero on K - 1 = {} of {tnn} columns, a false claim): {accepted} of {trials} accepted = {rate:.4}; exact ((K - 1)/N)^Q = {exact:.4} (sigma {sigma:.4}; tolerance 5 sigma both ways)", tk - 1);
    assert!(rate <= exact + 5.0 * sigma, "the max-agreement forgery is accepted ABOVE its exact rate: the column test is weaker than counted");
    assert!(rate >= exact - 5.0 * sigma, "the max-agreement forgery is accepted BELOW its exact rate: the rig does not model it");
    // (3) the best pad-only forgery
    let mut accepted = 0u64;
    for t in 0..trials {
        let perm = distinct_columns(tnn, tnn, 700_000 + t);
        let (zp, rest) = perm.split_at(tq - 1);
        let mut shift = vec![Fp::ZERO; tn];
        shift.extend(vanishing_on(&xs, zp));
        let data = toy.matrix(800_000 + t);
        let claims = [toy.claim(&data)];
        let c = toy.commit(data, 800_000 + t);
        let (o, _, rhos) = open_as(&c, &mut toy.transcript(&c.commitment().root), &Cheat { row0_shift: Some(shift), ..Cheat::default() });
        let mut want = rest.to_vec();
        want.sort_unstable();
        assert_eq!(disagreeing_columns(&toy, &c, &o, &rhos), want, "toy seed {t}: POSITIVE CONTROL: the pad-only forgery does not agree on exactly its q - 1 chosen columns");
        accepted += u64::from(toy.verify(&c.commitment(), &claims, &o).is_ok());
    }
    let exact = ((tq - 1) as f64 / tnn as f64).powi(tq as i32);
    let (mean, sd) = (exact * trials as f64, (exact * (1.0 - exact) * trials as f64).sqrt());
    eprintln!("W16R2 control (d) toy rate 1/2: the best pad-only forgery (the pad halves + delta, delta zero on q - 1 = {} columns, the true claim): {accepted} of {trials} accepted; exact ((q - 1)/N)^Q = {exact:.3e}, {mean:.2} expected (sd {sd:.2}; tolerance 5 sd above)", tq - 1);
    assert!(accepted as f64 <= mean + 5.0 * sd, "the pad-only forgery is accepted above its exact rate: a pad half is not bound like a data half");
    // a real block proof
    let core = prove(&sh, &blk, w).unwrap();
    let mut bad = CoreProof { b6b_open: None, slots: core.slots.clone(), mask_open: core.mask_open.clone(), a_open: core.a_open.clone(), h_open: core.h_open.clone(), io_claims: core.io_claims.clone(), order: core.order.clone(), ..core };
    bad.a_open.group_vecs[0][n] = bad.a_open.group_vecs[0][n].add(Fp2::ONE);
    let e = verify(&sh, &blk, &bad).expect_err("CONTROL (d): A FORGED PAD ENTRY IN A BLOCK PROOF WAS ACCEPTED");
    assert!(e.starts_with("A: pcs zk"), "{e}");
    eprintln!("W16R2 control (d) rung block, A group vector 0's first pad entry + 1: REJECTED: {e}");
}

// ------------------------------------------------------------ control (e)

/// **D59 control (e): a receipt at another rate or `Q` under the W16R2
/// profile.** On real rung block proofs: the honest W16 (rate 1/4, `Q` 256)
/// proof of the same block handed to the W16R2 verifier; the honest W16R2
/// proof with one opened column dropped (`Q - 1`) or added (`Q + 1`), or
/// with its clear vectors cut to `n + 256` (256 pads, W16's count). At the
/// PCS level, honest openings genuinely made at rate 1/2 with `Q` 256, at
/// `Q - 1` with `Q` pads, and at rate 1/4 with `Q`, each handed to the
/// profile's verifier (`Q = W16R2_OPENED_COLS` throughout since the review
/// of 2026-11-02). Every one is rejected, because the verifier's rate and
/// `Q` are the profile's and the receipt carries no say in them.
#[test]
fn w16r2_control_e_a_receipt_at_another_rate_or_q_is_rejected() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    let (s4, b4, w4) = rung_case(shape::W16_RUNG_H24);
    let quarter = prove(&s4, &b4, w4).unwrap();
    verify(&s4, &b4, &quarter).expect("the honest W16 rung core verifies under its own profile");
    let e = verify(&sh, &blk, &quarter).expect_err("CONTROL (e): A RATE-1/4 RECEIPT VERIFIED UNDER W16R2");
    assert!(e.contains("Merkle path of 16 entries") && e.contains("15 deep"), "{e}");
    eprintln!("W16R2 control (e) the honest rate-1/4 (Q 256) W16 proof of the same block under the W16R2 verifier: REJECTED: {e}");
    let core = prove(&sh, &blk, w).unwrap();
    let n = 1usize << sh.log_cols;
    let edits: [(&str, fn(&mut OpeningZk, usize), &str); 3] = [
        ("one A column dropped (Q - 1)", |o, _| { o.columns.pop(); }, "A: pcs zk: wrong number of columns"),
        ("one A column added (Q + 1)", |o, _| { let c = o.columns[0].clone(); o.columns.push(c); }, "A: pcs zk: wrong number of columns"),
        ("every A clear vector cut to n + 256 (256 pads)", |o, n| { for v in o.group_vecs.iter_mut() { v.truncate(n + 256); } o.prox_vec.truncate(n + 256); }, "A: pcs zk: group vector 0 has length 16640"),
    ];
    for (what, edit, want) in edits {
        let mut bad = CoreProof { b6b_open: None, slots: core.slots.clone(), mask_open: core.mask_open.clone(), a_open: core.a_open.clone(), h_open: core.h_open.clone(), io_claims: core.io_claims.clone(), order: core.order.clone(), ..core };
        edit(&mut bad.a_open, n);
        let e = verify(&sh, &blk, &bad).expect_err("CONTROL (e): A RECEIPT WITH ANOTHER Q VERIFIED");
        assert!(e.starts_with(want), "{what}: {e}");
        eprintln!("W16R2 control (e) rung block, {what}: REJECTED: {e}");
    }
    verify(&sh, &blk, &core).expect("the unedited W16R2 core verifies");
    // genuinely re-proved openings at another geometry, under the W16R2 keys
    let rig = Rig::profile(&sh);
    let q = shape::W16R2_OPENED_COLS;
    for (what, params, q_pad, want) in [
        ("rate 1/2, Q 256, 256 pads".to_string(), PcsParams { log_cols: 14, inv_rate: 2, num_col_checks: 256 }, 256, "group vector 0 has length 16640"),
        (format!("rate 1/2, Q {}, {q} pads", q - 1), PcsParams { log_cols: 14, inv_rate: 2, num_col_checks: q - 1 }, q, "wrong number of columns"),
        (format!("rate 1/4, Q {q}, {q} pads"), PcsParams { log_cols: 14, inv_rate: 4, num_col_checks: q }, q, "Merkle path of 16 entries"),
    ] {
        let other = Rig::at(&sh, params, q_pad);
        let data = other.matrix(41);
        let claims = [other.claim(&data)];
        let c = other.commit(data, 41);
        let com = c.commitment();
        let o = zpcs::open_zk(&c, &claims, &mut other.transcript(&com.root));
        other.verify(&com, &claims, &o).expect("the opening verifies at its own geometry");
        let e = rig.verify(&com, &claims, &o).expect_err("CONTROL (e): AN OPENING AT ANOTHER GEOMETRY VERIFIED UNDER W16R2");
        assert!(e.contains(want), "{what}: {e}");
        eprintln!("W16R2 control (e) an honest opening made at {what}, under the W16R2 profile's verifier: REJECTED: {e}");
    }
}

// ------------------------------------------------------------ control (f)

/// **D59 control (f) (review F1): THE LEMMA'S CLOSE CASE, which delta/2
/// makes load-bearing.** Under delta/3 the consistency half of the column
/// round was 2^-248; under delta/2 it equals the column term, and it is
/// ATTAINED (`review_logs/close_case_attack.py`):
///
/// 1. the cheater commits `U = Enc[M | P] + E`, `E` nonzero on row 0 only,
///    equal to `D0` on `e` columns `S` — so `U` is within the unique-decoding
///    radius — where `D0 = prod_{z in Z} (X - x_z)` over `K - 1` OTHER
///    columns `Z`;
/// 2. it opens `y_g = honest + lambda dec(D0)` and `y_p = honest + rho_0
///    dec(D0)`;
/// 3. it claims `value + <dec(D0)[..n], c>`, which is FALSE.
///
/// Both vectors then agree with `rho^T U` on `Z` (both sides zero) and on
/// `S` (both sides `D0`), and disagree on the `N - K + 1 - e` columns of `R`,
/// which is `e + 1` when `N - K` is even: the false claim is accepted with
/// probability EXACTLY `(1 - (e + 1)/N)^Q`, the lemma's count.
///
/// * **Profile geometry** (`n = 2^14`, `N = 2^15`, `Q = q_pad =
///   W16R2_OPENED_COLS`, at each W16R2 profile's keys): the positive control
///   — the columns where either vector disagrees with `rho^T U` are exactly
///   `R`, all `e + 1` of them — then `verify_zk_tagged` rejects at a column
///   of `R` with "disagrees with clear vector 0", and the per-opening
///   probability computed from the measured `R` equals the counted
///   `column_term_log2(UniqueDecoding, ..)`.
/// * **Toy rate-1/2 geometry** (`n = 16`, `N = 32`, `Q = 4`, `e = 6`), 20,000
///   seeds, the positive control on every one: the acceptance rate must lie
///   within 5 sigma of the exact `(1 - (e + 1)/N)^Q = 0.3725`. Above means
///   the lemma is broken; below means the rig does not model the attack.
#[test]
fn w16r2_control_f_the_lemmas_close_case_is_accepted_at_exactly_the_counted_rate() {
    // ---- the profile geometry
    let q = shape::W16R2_OPENED_COLS;
    let base = built(shape::W16R2_RUNG_H24);
    assert_eq!((base.log_cols, base.inv_rate, base.opened_cols), (shape::W16R2_LOG_COLS, shape::W16R2_INV_RATE, q));
    let rig = Rig::profile(&base);
    let (n, nn, k, e) = (rig.n(), rig.nn(), rig.k(), rig.e());
    assert_eq!(
        (n, nn, rig.params.num_col_checks, rig.zko.q_pad, k, e),
        (1 << base.log_cols, (1 << base.log_cols) * base.inv_rate, q, q, (1 << base.log_cols) + q, ((1 << base.log_cols) * (base.inv_rate - 1) - q) / 2),
        "the rig is not at the profile's own PCS geometry with q_pad = Q"
    );
    assert_the_replica_is_open_zk(&rig, 60);
    let t = std::time::Instant::now();
    let cc = close_case(&rig, &coset_points(&rig), e, 61);
    let build_s = t.elapsed().as_secs_f64();
    assert_eq!((cc.s.len(), cc.r.len()), (e, nn - (k - 1) - e));
    // the counted figure, and the one the measured R attains
    let counted = shape::column_term_log2(ColumnRegime::UniqueDecoding, base.log_cols, base.inv_rate, q);
    assert!((counted - base.regular_column_terms_log2().0).abs() < 1e-12, "the profile does not count its regular openings at the unique-decoding term");
    let attained = q as f64 * (1.0 - cc.r.len() as f64 / nn as f64).log2();
    if (nn - k) % 2 == 0 {
        assert_eq!(cc.r.len(), e + 1, "N - K is even, so the cheater should fail on exactly e + 1 columns");
        assert!((attained - counted).abs() < 1e-9, "the close case attains 2^{attained} per opening, the count is 2^{counted}");
    } else {
        assert!(attained <= counted + 1e-9, "the close case is accepted MORE often than counted: 2^{attained} > 2^{counted}");
    }
    for (i, spec) in shape::W16R2_PROFILES.iter().enumerate() {
        let rig = Rig::profile(&built(spec.profile));
        assert_eq!((rig.n(), rig.nn(), rig.k(), rig.e()), (n, nn, k, e), "{}: another geometry", spec.name);
        let (v, bad, drawn) = close_attempt(&rig, &cc, 62 + i as u64);
        assert_eq!(bad, cc.r, "{}: POSITIVE CONTROL: the cheater does not fail exactly on the columns outside Z and S", spec.name);
        let err = v.expect_err("CONTROL (f): A FALSE CLAIM ON A CLOSE MATRIX WAS ACCEPTED AT THE PROFILE GEOMETRY");
        assert!(err.contains("disagrees with clear vector 0"), "{}: {err}", spec.name);
        let at: usize = err.strip_prefix("pcs zk: column ").and_then(|s| s.split(' ').next()).and_then(|s| s.parse().ok()).unwrap_or_else(|| panic!("{}: no column in `{err}`", spec.name));
        assert!(cc.r.binary_search(&at).is_ok(), "{}: rejected at column {at}, which is not one of the e + 1 columns outside Z and S", spec.name);
        let hit = drawn.iter().filter(|j| cc.r.binary_search(j).is_ok()).count();
        eprintln!(
            "W16R2 control (f) {} (n {n}, N {nn}, Q = q_pad {q}, K {k}, e {e}): U = Enc + D0 on |S| = {} columns of row 0 (inside the unique-decoding radius), D0 zero on |Z| = K - 1 = {} columns, both vectors + dec(D0), a FALSE claim; POSITIVE CONTROL: they disagree with rho^T U on exactly the {} columns of R; {hit} of {} drawn columns in R: REJECTED: {err}",
            spec.name,
            cc.s.len(),
            k - 1,
            cc.r.len(),
            drawn.len()
        );
    }
    let verdict = if (nn - k) % 2 == 0 { "EQUAL: the count is attained" } else { "the attack is one column short of the count (N - K odd)" };
    eprintln!("W16R2 control (f) profile geometry: per opening the close case is accepted with (1 - |R|/N)^Q = 2^{attained:.3} (|R| = {} measured), the counted unique-decoding term is 2^{counted:.3}: {verdict} (D0 built and checked in {build_s:.2} s)", cc.r.len());
    // ---- the measurable geometry
    let toy = Rig::at(&base, PcsParams { log_cols: 4, inv_rate: 2, num_col_checks: 4 }, 4);
    assert_the_replica_is_open_zk(&toy, 9);
    let (tnn, tk, te, tq) = (toy.nn(), toy.k(), toy.e(), toy.zko.q_pad);
    assert_eq!((toy.n(), tnn, tk, te, tq), (16, 32, 20, 6, 4));
    let xs = coset_points(&toy);
    let trials = 20_000u64;
    let mut accepted = 0u64;
    for t in 0..trials {
        let cc = close_case(&toy, &xs, te, 300_000 + t);
        let (v, bad, _) = close_attempt(&toy, &cc, 100_000 + t);
        assert_eq!(bad, cc.r, "toy seed {t}: POSITIVE CONTROL: the cheater does not fail exactly on R");
        accepted += u64::from(v.is_ok());
    }
    let r = tnn - (tk - 1) - te;
    let exact = (1.0 - r as f64 / tnn as f64).powi(tq as i32);
    let bound = toy.bound();
    assert!((tnn - tk) % 2 == 0 && r == te + 1 && (exact - bound).abs() < 1e-12, "the toy's exact rate {exact} is not the lemma's bound {bound}");
    let (rate, sigma) = rate_and_sigma(accepted, trials, exact);
    eprintln!("W16R2 control (f) toy rate 1/2 (n 16, N 32, Q 4, K {tk}, e {te}): {accepted} of {trials} close-case false claims accepted = {rate:.4}; exact (1 - (e+1)/N)^Q = {exact:.4} (sigma {sigma:.4}; tolerance 5 sigma both ways)");
    assert!(rate <= exact + 5.0 * sigma, "the close case is accepted ABOVE (1 - (e+1)/N)^Q: the lemma's bound is broken");
    assert!(rate >= exact - 5.0 * sigma, "the close case is accepted BELOW its exact rate: the rig does not model the attack");
}

// ------------------------------------------------------------ control (g)

/// **D59 control (g) (review F7): a replay at the SAME geometry under
/// another profile's keys.** Control (e) rejects a W16 receipt under W16R2
/// by its geometry (T-4 fires first). Here the geometry is W16R2's own —
/// rate 1/2, `Q = q_pad = W16R2_OPENED_COLS` — and only the profile's keys
/// differ, one mechanism at a time, each with its positive control (the same
/// opening ACCEPTED when the verifier is handed the key it was made under, so
/// the key is the only thing the rejection can be about):
/// 1. the Merkle keys (column, leaf, node): committed under W16's, opened on
///    W16R2's transcript: "Merkle path ... fails";
/// 2. the Fiat–Shamir key: committed under W16R2's keys, opened on a
///    transcript under W16's key: the group weight differs, so the claim
///    check objects;
/// 3. the transcript constructor's domain alone (W16R2's key, the W16
///    profile string against the W16R2 one): the same;
/// 4. all of them: a whole W16-keyed opening at W16R2's geometry.
#[test]
fn w16r2_control_g_a_replay_at_the_same_geometry_under_another_profiles_keys_is_rejected() {
    let (r2s, w16s) = (built(shape::W16R2_RUNG_H24), built(shape::W16_RUNG_H24));
    let r2 = Rig::profile(&r2s);
    let w16 = Rig::at(&w16s, r2.params, r2.zko.q_pad);
    let q = shape::W16R2_OPENED_COLS;
    assert_eq!((r2.params.inv_rate, r2.params.num_col_checks, r2.zko.q_pad), (shape::W16R2_INV_RATE, q, q));
    let (a, b) = (&r2.tag, &w16.tag);
    assert!(a.column_key() != b.column_key() && a.leaf_key() != b.leaf_key() && a.node_key() != b.node_key() && a.transcript_key() != b.transcript_key(), "the two profiles share a key");
    let data = r2.matrix(71);
    let claims = [r2.claim(&data)];
    let at_domain = |domain: &[u8], root: &[u8; 32]| {
        let mut tr = protocol::tagged_transcript(&r2s, domain);
        tr.absorb(b"root", root);
        tr
    };
    let under = |tag: &HashTag, com: &Commitment, o: &OpeningZk, tr: &mut Transcript| zpcs::verify_zk_tagged(&r2.params, &r2.zko, com, &claims, o, &r2.ntt, tr, tag);
    // 1. the Merkle keys alone
    let c = w16.commit(data.clone(), 72);
    let com = c.commitment();
    let o = zpcs::open_zk(&c, &claims, &mut r2.transcript(&com.root));
    under(b, &com, &o, &mut r2.transcript(&com.root)).expect("POSITIVE CONTROL: the opening verifies on W16R2's transcript with W16's Merkle keys");
    let e = r2.verify(&com, &claims, &o).expect_err("CONTROL (g): AN OPENING UNDER W16'S MERKLE KEYS VERIFIED UNDER W16R2");
    assert!(e.starts_with("pcs zk: Merkle path for column ") && e.ends_with(" fails"), "{e}");
    eprintln!("W16R2 control (g) 1. committed under W16's column/leaf/node keys, opened on W16R2's transcript, at W16R2's geometry (rate 1/2, Q {q}): REJECTED: {e}");
    // 2. the Fiat-Shamir key alone
    let c = r2.commit(data.clone(), 73);
    let com = c.commitment();
    let o = zpcs::open_zk(&c, &claims, &mut w16.transcript(&com.root));
    under(a, &com, &o, &mut w16.transcript(&com.root)).expect("POSITIVE CONTROL: the opening verifies under W16R2's Merkle keys on W16's transcript");
    let e = r2.verify(&com, &claims, &o).expect_err("CONTROL (g): AN OPENING ON W16'S FIAT-SHAMIR KEY VERIFIED UNDER W16R2");
    assert_eq!(e, "pcs zk: group 0: <v, c> != combined claim");
    eprintln!("W16R2 control (g) 2. committed under W16R2's keys, opened on a transcript under W16's Fiat-Shamir key: REJECTED: {e}");
    // 3. the constructor's domain alone
    let o = zpcs::open_zk(&c, &claims, &mut at_domain(w16s.profile.as_bytes(), &com.root));
    under(a, &com, &o, &mut at_domain(w16s.profile.as_bytes(), &com.root)).expect("POSITIVE CONTROL: the opening verifies on its own domain");
    let e = under(a, &com, &o, &mut at_domain(r2s.profile.as_bytes(), &com.root)).expect_err("CONTROL (g): AN OPENING ON THE W16 DOMAIN VERIFIED ON THE W16R2 DOMAIN");
    assert_eq!(e, "pcs zk: group 0: <v, c> != combined claim");
    eprintln!("W16R2 control (g) 3. W16R2's keys, the transcript constructed on the W16 profile string, verified on the W16R2 string: REJECTED: {e}");
    // 4. everything
    let c = w16.commit(data, 74);
    let com = c.commitment();
    let o = zpcs::open_zk(&c, &claims, &mut w16.transcript(&com.root));
    w16.verify(&com, &claims, &o).expect("POSITIVE CONTROL: the W16-keyed opening at this geometry verifies under W16's keys");
    let e = r2.verify(&com, &claims, &o).expect_err("CONTROL (g): A W16-KEYED OPENING AT THE W16R2 GEOMETRY VERIFIED UNDER W16R2");
    assert_eq!(e, "pcs zk: group 0: <v, c> != combined claim");
    eprintln!("W16R2 control (g) 4. a whole W16-keyed opening at W16R2's geometry: REJECTED: {e}");
}

// ------------------------------------------------ W16's controls, ported

/// W16's seven out-of-range limb cases (`range16_tests`) at the W16R2 rung
#[test]
fn w16r2_limbs_out_of_their_range_are_rejected_by_the_verifier() {
    super::range16_tests::limbs_out_of_their_range_are_rejected_at(shape::W16R2_RUNG_H24);
}

/// W16 review F3 (a) at the W16R2 rung: a remainder filed in a wider family
/// is refused by the tag fold, and with the tags collapsed it is accepted
#[test]
fn w16r2_f3_a_remainder_filed_in_a_wider_family_is_refused_by_the_tag_fold() {
    super::range16_tests::f3_a_remainder_filed_in_a_wider_family_at(shape::W16R2_RUNG_H24);
}

/// W16 review F3 (b) at the W16R2 rung: a 16-bit word at +32768
#[test]
fn w16r2_f3_b_a_word_at_plus_32768_is_rejected_by_the_verifier() {
    super::range16_tests::f3_b_a_word_at_plus_32768_at(shape::W16R2_RUNG_H24);
}

/// W16 review F3 (c) at the W16R2 rung: a count moved into a narrow range
/// family's padded copy
#[test]
fn w16r2_f3_c_a_count_moved_into_a_narrow_range_padded_copy_is_rejected() {
    super::range16_tests::f3_c_a_count_moved_into_a_narrow_range_padded_copy_at(shape::W16R2_RUNG_H24);
}

/// W16 review F3 (d) at the W16R2 rung: a direct softmax quotient of 2^13
#[test]
fn w16r2_f3_d_a_direct_quotient_of_2_13_is_rejected_by_the_verifier() {
    super::range16_tests::f3_d_a_direct_quotient_of_2_13_at(shape::W16R2_RUNG_H24);
}

// ------------------------------------------------ the lemma's invariants

/// One of this crate's (or zkp-core's) source files, read at test time.
fn source(rel: &str) -> String {
    let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(rel);
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// the text of one top-level `fn` (from its signature to its closing brace
/// in column 0)
fn body<'a>(text: &'a str, signature: &str) -> &'a str {
    let i = text.find(signature).unwrap_or_else(|| panic!("`{signature}` is gone"));
    let rest = &text[i..];
    let end = rest.find("\n}\n").map(|k| k + 2).unwrap_or_else(|| panic!("`{signature}` has no closing brace in column 0"));
    &rest[..end]
}

/// **The lemma check's §8 item 6: its load-bearing invariants, pinned.**
/// * The proximity weights are `rows` independent `challenge_fp2` draws,
///   never powers or a tensor of one challenge (that would cost a factor
///   `m - 1` under BCIKS20 Thm 1.6), and every row is weighted.
/// * The column indices are drawn after every vector is absorbed, in the
///   verifier as in the prover; and they DEPEND on the vectors (two openings
///   differing in one vector entry draw different sets).
/// * `q_pad >= Q` at every W16R2 commitment.
/// * A W16R2 block verifies its `A` and `H` (and a run its boundaries and
///   endpoints) only through `verify_zk_tagged`, which checks the Merkle path
///   length, under the profile's keys — in `protocol::verify_core`, in
///   `run.rs`, and (review F4 (d)) in the D55 fork verifier `run_fork.rs`.
#[test]
fn w16r2_the_lemmas_load_bearing_invariants_are_pinned() {
    let pcs = source("../zkp-core/src/pcs.rs");
    let rhos = body(&pcs, "fn zk_rhos(");
    assert!(rhos.contains("let prox_rho = tr.challenge_fp2_vec(rows);"), "the proximity rho is no longer `rows` independent draws:\n{rhos}");
    assert!(!rhos.contains(".pow(") && !rhos.contains("powers"), "the proximity rho is built from powers");
    let tr_src = source("../zkp-core/src/transcript.rs");
    assert!(body(&tr_src, "pub fn challenge_fp2_vec(").contains("(0..n).map(|_| self.challenge_fp2()).collect()"), "challenge_fp2_vec is no longer n independent squeezes");
    for f in ["pub fn verify_zk_tagged(", "pub fn open_zk<"] {
        let b = body(&pcs, f);
        let (v, p, i) = (b.find("absorb_fp2(b\"pcs-vec\"").expect("pcs-vec"), b.find("absorb_fp2(b\"pcs-prox\"").expect("pcs-prox"), b.find("challenge_indices(").expect("indices"));
        assert!(v < p && p < i, "{f}: the indices are not drawn after both vectors are absorbed");
    }
    // [OPT-NEXT-2b M1] Pin the Metal fast-opening prover body (`hashline/src/pcs.rs::open_zk_fast_metal`)
    // to the exact same soundness order and proximity-rho invariants, and guard against any unmirrored
    // drift in `zkp-core/src/pcs.rs`'s opening implementation (runs on CPU-only builds too).
    let hl_pcs = source("src/pcs.rs");
    let fast = body(&hl_pcs, "fn open_zk_fast_metal(");
    assert!(
        fast.contains("let prox_rho = tr.challenge_fp2_vec(rows);"),
        "open_zk_fast_metal: the proximity rho is no longer `rows` independent draws:\n{fast}"
    );
    assert!(
        !fast.contains(".pow(") && !fast.contains("powers"),
        "open_zk_fast_metal: the proximity rho is built from powers"
    );
    assert!(
        fast.contains("assert_mask_sites(cmz, &rhos)"),
        "open_zk_fast_metal: no longer runs assert_mask_sites"
    );
    {
        let (v, p, i) = (
            fast.find("absorb_fp2(b\"pcs-vec\"").expect("open_zk_fast_metal pcs-vec"),
            fast.find("absorb_fp2(b\"pcs-prox\"").expect("open_zk_fast_metal pcs-prox"),
            fast.find("challenge_indices(").expect("open_zk_fast_metal indices"),
        );
        assert!(v < p && p < i, "open_zk_fast_metal: the indices are not drawn after both vectors are absorbed");
    }
    {
        use sha2::Digest as _;
        let mut h = sha2::Sha256::new();
        for sig in [
            "struct ZKey {",
            "fn zpart_weights(",
            "fn group_zclaims(",
            "fn zk_rhos(",
            "fn fold_rows_multi_zk<",
            "pub fn open_zk<",
        ] {
            h.update(body(&pcs, sig).as_bytes());
            h.update(b"\0");
        }
        let hex: String = h.finalize().iter().map(|b| format!("{b:02x}")).collect();
        const CORE_OPEN_ZK_SHA256: &str = "84328f7bcbfab639ab6780abd8ba226604053647ac0c151d15fe75ed90f54fb9";
        assert_eq!(
            hex, CORE_OPEN_ZK_SHA256,
            "zkp-core/src/pcs.rs opening bodies changed ({hex} != {CORE_OPEN_ZK_SHA256}); mirror every protocol/mask/weight/order change in hashline/src/pcs.rs::open_zk_fast_metal before updating this pin"
        );
    }
    assert!(body(&pcs, "pub fn verify_zk_tagged(").contains("path.len() != depth"), "verify_zk_tagged no longer checks the path length");
    // the vectors decide the indices
    let sh = built(shape::W16R2_RUNG_H24);
    let rig = Rig::profile(&sh);
    let data = rig.matrix(51);
    let c = rig.commit(data, 51);
    let root = c.commitment().root;
    let (_, a, _) = open_as(&c, &mut rig.transcript(&root), &Cheat::default());
    let (_, b, _) = open_as(&c, &mut rig.transcript(&root), &Cheat { prox_pad: Some(Fp2::ONE), ..Cheat::default() });
    assert_ne!(a, b, "the column indices do not depend on the absorbed vectors");
    // the W16R2 verifier paths
    let proto = source("src/private_block/protocol.rs");
    let vc = body(&proto, "pub(crate) fn verify_core(");
    let vc_body: Vec<&str> = vc.lines().skip(1).take_while(|l| l.trim() != "}").map(str::trim).filter(|l| !l.is_empty()).collect();
    assert_eq!(
        vc_body,
        vec!["verify_core_inner(sh, lay, blk, v, ntt, tr, ph, None)"],
        "verify_core is no longer a direct delegation to verify_core_inner with the same arguments:\n{vc}"
    );
    let vci = body(&proto, "fn verify_core_inner(");
    assert_eq!(vci.matches("pcs::verify_zk_tagged(").count(), 2, "verify_core_inner does not verify A and H through verify_zk_tagged");
    assert!(!vci.contains("pcs::verify_zk("), "verify_core_inner calls the untagged verifier");
    let run = source("src/private_block/run.rs");
    assert!(!run.contains("pcs::verify_zk(&"), "a run verifies a boundary or an endpoint through the untagged verifier");
    // review F4 (d) / the re-check's finding 5: the D55 fork verifier too (a
    // D55 run can take a W16R2 base). Every boundary and both endpoints
    // through `verify_zk_tagged` after T-4, and each fork's A and H through
    // `verify_core` after T-4; never the untagged verifier
    let fork = source("src/private_block/run_fork.rs");
    assert!(!fork.contains("pcs::verify_zk(&") && !fork.contains("pcs::verify_zk("), "the D55 fork run calls the untagged verifier");
    let vf = body(&fork, "pub(crate) fn verify_run_with_forks(");
    assert_eq!(vf.matches("pcs::verify_zk_tagged(").count(), 3, "verify_run_with_forks does not open the boundaries, the input endpoint and the output endpoint through verify_zk_tagged (three sites)");
    let first_open = vf.find("pcs::verify_zk_tagged(").unwrap();
    for t4 in ["paths_are_the_tree_depth(&format!(\"boundary {k}\")", "paths_are_the_tree_depth(\"run input endpoint\"", "paths_are_the_tree_depth(\"run output endpoint\""] {
        assert!(vf.find(t4).is_some_and(|i| i < first_open), "verify_run_with_forks: T-4 `{t4}` is gone or comes after an opening is verified");
    }
    let one = body(&fork, "fn verify_one_fork(");
    let (t4a, t4h, vc) = (one.find("paths_are_the_tree_depth(\"A\"").expect("T-4 for A in a fork"), one.find("paths_are_the_tree_depth(\"H\"").expect("T-4 for H in a fork"), one.find("protocol::verify_core(").expect("a fork's verify_core"));
    assert!(t4a < vc && t4h < vc && one.matches("protocol::verify_core(").count() == 1, "verify_one_fork does not check T-4 before its one verify_core");
    for spec in shape::W16R2_PROFILES.iter() {
        let s = built(spec.profile);
        let p = protocol::pcs_params_at(&s);
        assert!(ZkOpts::standard(&p).q_pad >= p.num_col_checks && ZkOpts::standard(&protocol::endpoint_pcs_params(&s)).q_pad >= p.num_col_checks);
        assert!(!s.hashes_under_the_legacy_rule() && s.hash_tag().column_key().is_some(), "{}: not a tagged profile", spec.name);
    }
    eprintln!("W16R2 invariants: proximity weights = rows independent challenge_fp2 draws; indices after both absorbs in open_zk and verify_zk_tagged, and they move with the vectors; q_pad >= Q; A/H through verify_zk_tagged (path length checked) under each profile's keys");
}

// ------------------------------------------------ F2's ruling: the privacy argument at Q = 280

/// **The privacy argument's hypotheses at the ruled `Q = 280`, checked on the
/// production encoder** (D59 condition (5), re-checked for F2's ruling). The
/// argument (`results/zk60_w16r2_20261101/PRIVACY_RECHECK_20261102.md`): a
/// regular row is `f = f_data + Z_n g`, `Z_n = X^n - 1`, `g` the row's
/// `q_pad` uniform pads as coefficients, evaluated on the coset `7 G_N`; the
/// opened entries of a row are uniform given its message exactly when the pad
/// block at the DISTINCT opened positions has full rank, and `Q` draws give at
/// most `Q` distinct positions. Checked here, not assumed:
/// 1. `Q = q_pad` BY CONSTRUCTION at every W16R2 shape, at both geometries
///    (`pcs_params_at`, `endpoint_pcs_params`, and `ZkOpts::standard`, whose
///    text is read), and an honest opening draws exactly `Q` indices;
/// 2. the pad block of `pcs::encode_row_zk`, at ALL `N` encoded positions and
///    for every one of the `q_pad` unit pads, IS `diag(Z_n(x_j)) V` with
///    `V_{j,i} = x_j^i` (`i < q_pad`); the `x_j` are pairwise distinct and
///    `Z_n(x_j) != 0` at every one of the `N` positions (no opened column is
///    pad-free). A Vandermonde block times a nonzero diagonal has full rank
///    on ANY `<= q_pad` distinct rows, which is the claim;
/// 3. as a measurement on that encoder: rank `Q` at `Q`-point sets chosen to
///    stress it (the first and the last `Q` positions, a stride, positions in
///    one small sub-coset, positions sharing `x^n`, random sets, a real
///    opening's draw), and rank exactly `q_pad` at `q_pad + 1` points — the
///    reason `Q` may never exceed the pad count.
#[test]
fn w16r2_at_q_280_the_pad_block_is_full_rank_on_any_q_distinct_opened_points() {
    use super::w16_privacy_gate_tests::{pad_codewords, pad_rank};
    let q = shape::W16R2_OPENED_COLS;
    assert_eq!(q, 280, "F2's ruling");
    // 1. Q = q_pad by construction
    let pcs = source("../zkp-core/src/pcs.rs");
    assert!(pcs.contains("ZkOpts { q_pad: params.num_col_checks, coset: Fp::new(7) }"), "ZkOpts::standard no longer takes its pad count from the column count");
    for spec in shape::W16R2_PROFILES.iter() {
        let s = built(spec.profile);
        for (what, p) in [("pcs_params_at", protocol::pcs_params_at(&s)), ("endpoint_pcs_params", protocol::endpoint_pcs_params(&s))] {
            assert_eq!((p.inv_rate, p.num_col_checks, ZkOpts::standard(&p).q_pad, s.opened_cols), (2, q, q, q), "{}: {what}", spec.name);
        }
    }
    let rig = Rig::profile(&built(shape::W16R2_RUNG_H24));
    let (n, nn) = (rig.n(), rig.nn());
    assert_eq!((n, nn, rig.zko.q_pad, rig.params.num_col_checks), (1 << 14, 1 << 15, q, q));
    let c = rig.commit(rig.matrix(61), 61);
    let (o, drawn, _) = open_as(&c, &mut rig.transcript(&c.commitment().root), &Cheat::default());
    let mut real: Vec<usize> = drawn.clone();
    real.sort_unstable();
    real.dedup();
    assert!(drawn.len() == q && o.columns.len() == q && real.len() <= rig.zko.q_pad, "an opening draws {} indices ({} distinct) against {} pads", drawn.len(), real.len(), rig.zko.q_pad);
    // 2. the pad block's structure, every unit pad at every position
    let t = std::time::Instant::now();
    let xs = coset_points(&rig);
    let mut keys: Vec<u64> = xs.iter().map(|x| x.0).collect();
    keys.sort_unstable();
    keys.dedup();
    assert_eq!(keys.len(), nn, "two encoded positions share an evaluation point");
    let z: Vec<Fp> = xs.iter().map(|x| x.pow(n as u64).sub(Fp::ONE)).collect();
    assert!(z.iter().all(|v| !v.is_zero()), "Z_n vanishes at an encoded position: that opened column would carry no pad randomness");
    let cw = pad_codewords(shape::W16R2_LOG_COLS, shape::W16R2_INV_RATE, rig.zko.q_pad, Some(rig.zko.coset), &rig.ntt);
    assert_eq!(cw.len(), rig.zko.q_pad);
    let mut pw = z.clone(); // Z_n(x_j) x_j^i, i = 0 first
    for (i, row) in cw.iter().enumerate() {
        assert_eq!(row.len(), nn);
        if let Some(j) = (0..nn).find(|&j| row[j] != pw[j]) {
            panic!("unit pad {i}: the encoder's entry at position {j} is not Z_n(x_j) x_j^{i}");
        }
        for (p, x) in pw.iter_mut().zip(&xs) {
            *p = p.mul(*x);
        }
    }
    let structure_s = t.elapsed().as_secs_f64();
    // 3. the rank, measured
    let mut rng = ZkRng::new(20261103, b"w16r2 q280 pad rank");
    let mut random_set = || -> Vec<usize> {
        let mut s: Vec<usize> = Vec::new();
        while s.len() < q {
            let j = (rng.fp().0 % nn as u64) as usize;
            if !s.contains(&j) {
                s.push(j);
            }
        }
        s
    };
    let sets: Vec<(&str, Vec<usize>)> = vec![
        ("the first Q positions", (0..q).collect()),
        ("the last Q positions", (nn - q..nn).collect()),
        ("a stride of N / Q", (0..q).map(|k| k * (nn / q)).collect()),
        ("the sub-coset 7 G_512 (stride 64)", (0..q).map(|k| k * 64).collect()),
        ("the even positions (x^n all equal 7^n)", (0..q).map(|k| 2 * k).collect()),
        ("the odd positions (x^n all equal -7^n)", (0..q).map(|k| 2 * k + 1).collect()),
        ("random 1", random_set()),
        ("random 2", random_set()),
        ("random 3", random_set()),
    ];
    let mut lines = Vec::new();
    for (what, set) in &sets {
        let mut d = set.clone();
        d.sort_unstable();
        d.dedup();
        assert_eq!(d.len(), q, "{what}: not {q} distinct positions");
        let r = pad_rank(&cw, &d, rig.zko.q_pad);
        assert_eq!(r, q, "{what}: the pad block at {q} distinct positions has rank {r}");
        lines.push(format!("{what} {r}"));
    }
    let r = pad_rank(&cw, &real, rig.zko.q_pad);
    assert_eq!(r, real.len(), "an honest opening's {} distinct positions: rank {r}", real.len());
    let over: Vec<usize> = (0..q + 1).collect();
    let r_over = pad_rank(&cw, &over, rig.zko.q_pad);
    assert_eq!(r_over, q, "q_pad + 1 positions: rank {r_over}, not the pad count");
    eprintln!(
        "W16R2 PRIVACY Q = q_pad = {q} (n {n}, N {nn}, coset {}): Q = q_pad by construction at every W16R2 shape and both geometries; an honest opening draws {} indices, {} distinct; the encoder's pad block = diag(Z_n(x_j)) x_j^i at all {nn} positions for all {} unit pads, the x_j pairwise distinct and Z_n(x_j) != 0 at every position ({structure_s:.2} s): so full rank on ANY <= {q} distinct points; measured rank at {q}-point sets: {}; at the opening's draw {r}; at {} points {r_over} (= q_pad)",
        rig.zko.coset.0,
        drawn.len(),
        real.len(),
        cw.len(),
        lines.join(", "),
        over.len()
    );
}

// ------------------------------------------------ review F6: the production counters take the regime

/// **Review F6 (pre-registration): the production whole-run counters price a
/// block opening by the lemma that covers its profile** — the token run's
/// `whole_run_of` and the classifier run's `whole_run_of_classifier`, through
/// `token_io::run::push_block_openings` / `omitted_bound` /
/// `whole_run_words`. Before F6 both priced every block and boundary opening
/// at D15's delta/3 (`hiding_opening_log2`), about 2^-72 at a W16R2 shape.
/// * At EVERY other profile this lane builds: the regime is `GeneralCode`,
///   and each term is the old float BIT FOR BIT — the per-opening column
///   term, the field term, the pushed sequence (the column sum is a float sum,
///   so its order matters), the omitted bound, and the parameter-line words.
///   That is why no registered statement's whole-run floor, which its
///   parameter line binds, can move.
/// * At each W16R2 shape: BCIKS20 Thm 3.1, 2^-113.93 per opening at Q = 280,
///   field `(N + 4096)/p^2`; the 8B T128 run's 32 blocks give the block
///   part of `ACCOUNTING.md`'s column term (97 regular openings and 32 `M`),
///   and the parameter-line words name the regime and its count.
#[test]
fn w16r2_f6_the_whole_run_counters_price_each_block_opening_under_its_profiles_regime() {
    use super::token_io::run::{omitted_bound, push_block_openings, whole_run_words, WholeRun, PCS_FIELD_PER_OPENING_LOG2, SUMCHECK_PER_STAGE_LOG2};
    use super::token_io::{hiding_opening_log2, mask_opening_log2, regular_opening_field_log2, regular_opening_log2};
    let bits = |v: &[f64]| -> Vec<u64> { v.iter().map(|x| x.to_bits()).collect() };
    let old_block_openings = |sh: &Shape, l: usize| -> Vec<f64> {
        let mut c = Vec::new();
        for _ in 0..l {
            c.push(hiding_opening_log2(sh.log_cols, sh.inv_rate, sh.opened_cols));
            c.push(hiding_opening_log2(sh.log_cols, sh.inv_rate, sh.opened_cols));
            c.push(mask_opening_log2());
        }
        for _ in 0..=l {
            c.push(hiding_opening_log2(sh.endpoint_log_n, sh.endpoint_inv_rate, sh.opened_cols));
        }
        c
    };
    let wr = |regime: ColumnRegime, special: usize| WholeRun { openings: 141, column_log2: -100.0, logup_log2: -98.0, omitted_log2: -106.0, total_log2: -97.5, floor_bits: 97, block_regime: regime, block_regime_openings: special };
    // every other profile: bit for bit
    let mut others: Vec<Shape> = vec![Shape::toy(), Shape::rung(), Shape::rung_g(), Shape::rung_k4(), Shape::rung_p2(), Shape::rung_c6(), Shape::rung_w14(), Shape::rung_e32(), Shape::m125()];
    others.extend(super::trained_calib_tests::registered_trained_shapes());
    others.extend(super::accuracy_profile_tests::registered_shapes());
    others.extend(shape::W16_PROFILES.iter().map(|s| built(s.profile)));
    for sh in &others {
        assert_eq!(sh.column_regime(), ColumnRegime::GeneralCode, "{}", sh.name);
        for (ln, ir) in [(sh.log_cols, sh.inv_rate), (sh.endpoint_log_n, sh.endpoint_inv_rate)] {
            assert_eq!(regular_opening_log2(sh.column_regime(), ln, ir, sh.opened_cols).to_bits(), hiding_opening_log2(ln, ir, sh.opened_cols).to_bits(), "{}: the column term moved", sh.name);
            assert_eq!(regular_opening_field_log2(sh.column_regime(), ln, ir).to_bits(), PCS_FIELD_PER_OPENING_LOG2.to_bits(), "{}: the field term moved", sh.name);
        }
        for l in [1usize, 3, 22, 32] {
            let mut col = vec![-103.69, -106.25];
            let (special, field) = push_block_openings(sh, l, &mut col);
            let mut old = vec![-103.69, -106.25];
            old.extend(old_block_openings(sh, l));
            assert_eq!(bits(&col), bits(&old), "{} L{l}: the pushed sequence moved", sh.name);
            assert_eq!((special, field.to_bits()), (0, 0.0f64.to_bits()), "{} L{l}", sh.name);
            let was = col.len() as f64 * PCS_FIELD_PER_OPENING_LOG2.exp2() + (l + 2) as f64 * SUMCHECK_PER_STAGE_LOG2.exp2();
            assert_eq!(omitted_bound(col.len(), special, field, l + 2).to_bits(), was.to_bits(), "{} L{l}: the omitted bound moved", sh.name);
        }
    }
    let figure = "column-plus-logup-derived-plus-pcs-field-and-sumcheck-bound";
    assert_eq!(whole_run_words(&wr(ColumnRegime::GeneralCode, 0), figure), format!("whole-run-floor-97-bits-141-openings-{figure}"), "the registered parameter-line words moved");
    // the W16R2 shapes: Thm 3.1
    let p2 = 2.0 * (crate::field::P as f64).log2();
    for spec in shape::W16R2_PROFILES.iter() {
        let sh = built(spec.profile);
        assert_eq!(sh.column_regime(), ColumnRegime::UniqueDecoding);
        let (ud, d3) = (regular_opening_log2(sh.column_regime(), sh.log_cols, sh.inv_rate, sh.opened_cols), hiding_opening_log2(sh.log_cols, sh.inv_rate, sh.opened_cols));
        assert!((ud + 113.932).abs() < 0.001, "{}: {ud}", spec.name);
        assert_eq!(ud.to_bits(), shape::column_term_log2(ColumnRegime::UniqueDecoding, sh.log_cols, sh.inv_rate, sh.opened_cols).to_bits());
        assert!(d3 > -73.0 && d3 < -72.0, "{}: the delta/3 figure F6 replaces is {d3}", spec.name);
        let f = regular_opening_field_log2(sh.column_regime(), sh.endpoint_log_n, sh.endpoint_inv_rate);
        assert!((f - ((32768.0f64 + 4096.0).log2() - p2)).abs() < 1e-12 && f > PCS_FIELD_PER_OPENING_LOG2, "{}: field {f}", spec.name);
        let l = 32;
        let mut col = Vec::new();
        let (special, field) = push_block_openings(&sh, l, &mut col);
        assert_eq!((col.len(), special), (4 * l + 1, 3 * l + 1), "{}", spec.name);
        let column: f64 = col.iter().map(|x| x.exp2()).sum();
        let want = (97.0 * ud.exp2() + 32.0 * mask_opening_log2().exp2()).log2();
        assert!((column.log2() - want).abs() < 1e-9 && (column.log2() + 101.228).abs() < 0.001, "{}: block column part 2^{}", spec.name, column.log2());
        assert!((field.log2() - (97.0f64.log2() + f)).abs() < 1e-9, "{}: block field part 2^{}", spec.name, field.log2());
        let w = whole_run_words(&wr(sh.column_regime(), special), figure);
        assert_eq!(w, format!("whole-run-floor-97-bits-141-openings-{figure}-with-97-block-and-boundary-openings-at-the-unique-decoding-radius-d59"));
        eprintln!("W16R2 F6 {}: a block/boundary opening is priced 2^{ud:.3} (Thm 3.1; delta/3 said 2^{d3:.3}), field 2^{f:.3}; at L = {l}: {} block openings, {special} at the unique-decoding radius, block column part 2^{:.3}, block field part 2^{:.3}; the statement words end \"...{}\"", spec.name, col.len(), column.log2(), field.log2(), &w[w.len() - 72..]);
    }
    eprintln!("W16R2 F6: {} other profiles' counters unchanged bit for bit (column, field, sequence, omitted bound, words)", others.len());
}

// ------------------------------------------------ the codec against the count (F4 (b))

/// the counted bytes of one hiding opening at a W16R2 commitment of row
/// width `2^log_n` and rate `1/inv_rate`: `groups + 1` clear vectors of
/// `n + Q` Fp2 words, then `Q` columns, each its index, `rows` words, a salt
/// and a path of the tree's depth (`OpeningZk::size_bytes`'s terms), `Q`
/// being `W16R2_OPENED_COLS`
fn w16r2_opening_bytes(log_n: usize, inv_rate: usize, groups: usize, rows: usize) -> usize {
    let (q, n) = (shape::W16R2_OPENED_COLS, 1usize << log_n);
    let depth = (n * inv_rate).trailing_zeros() as usize;
    (groups + 1) * (n + q) * 16 + q * (8 + rows * 8 + 32 + depth * 32)
}

/// `M`'s counted opening, from its OWN `zk.rs` geometry (never the block's `Q`)
fn mask_opening_bytes(m_rows: usize) -> usize {
    use crate::zk::{MASK_LOG_DOM, MASK_LOG_MSG, MASK_Q};
    2 * (2usize << MASK_LOG_MSG) * 16 + MASK_Q * (8 + m_rows * 8 + 32 + MASK_LOG_DOM as usize * 32)
}

/// **Review F4 (b): the codec length IS the count at every W16R2 shape.**
/// `receipt_bytes` reads the shape's own `opened_cols` since D59, and
/// `wire::encoded_len == receipt_bytes().total` was asserted only at four
/// `Q = 256` shapes (`grow_tests::the_codec_length_is_the_models_at_every_shape`).
/// Here at each W16R2 shape, and each opening's part against the formula
/// from `W16R2_OPENED_COLS`, the row width and the tree depth; `M`'s part
/// is its own `zk.rs` geometry. (W16R2 refuses a single-block receipt, so
/// the frames a W16R2 proof really ships are a run's: their lengths are
/// asserted against the same counts by the run-level tests below.)
#[test]
fn w16r2_the_codec_length_is_the_count_at_every_w16r2_shape() {
    for spec in shape::W16R2_PROFILES.iter() {
        let sh = built(spec.profile);
        let lay = Layout::for_shape(&sh).unwrap();
        let rb = sh.receipt_bytes();
        assert_eq!(sh.opened_cols, shape::W16R2_OPENED_COLS, "{}", spec.name);
        assert_eq!(wire::encoded_len(&lay), rb.total, "{}: the codec's frame length is not the counted receipt", spec.name);
        assert_eq!(rb.a_opening, w16r2_opening_bytes(sh.log_cols, sh.inv_rate, sh.a_groups(), lay.a_rows), "{}: A", spec.name);
        assert_eq!(rb.h_opening, w16r2_opening_bytes(sh.log_cols, sh.inv_rate, sh.h_groups(), lay.h_rows), "{}: H", spec.name);
        let e_open = w16r2_opening_bytes(sh.endpoint_log_n, sh.endpoint_inv_rate, 1, sh.endpoint_rows);
        assert_eq!(rb.endpoint_openings, 2 * e_open, "{}: the endpoints", spec.name);
        assert_eq!(rb.mask_opening, mask_opening_bytes(lay.m_rows()), "{}: M", spec.name);
        eprintln!("W16R2 F4(b) {}: encoded_len = receipt_bytes().total = {} B (A {}, H {}, M {}, one endpoint opening {} B at Q {})", spec.name, rb.total, rb.a_opening, rb.h_opening, rb.mask_opening, e_open, sh.opened_cols);
    }
}

// ------------------------------------------------ run-level controls (F3)

/// a padded `[t_pad, d_pad]` plane's true `[T, width]` words
fn unpad(sh: &Shape, plane: &[i16]) -> Vec<i16> {
    (0..sh.tokens).flat_map(|t| (0..sh.width).map(move |i| (t, i))).map(|(t, i)| plane[t * sh.d_pad + i]).collect()
}

/// a run's private inputs, every witness built before the run (the sealing
/// pass)
struct Chain {
    witnesses: Vec<Option<Witness>>,
    planes: Vec<Vec<i16>>,
}

impl super::run::RunWitnessSource for Chain {
    fn witness(&mut self, k: usize) -> Result<Witness, String> {
        self.witnesses.get_mut(k).and_then(Option::take).ok_or_else(|| format!("witness {k} was consumed"))
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
        self.planes.get(k).cloned().ok_or_else(|| format!("no boundary {k}"))
    }
}

/// **A W16-family rung run of `l` blocks at its own geometry** — the recipe
/// of `run_fork_tests::d55_ab_one_request_serial_against_forks`, which is
/// how the builder proved and verified the honest W16R2 `L = 3` run: ONE
/// public synthetic block at every layer (`range16_tests::case`), the
/// profile's test-only run identity (`W16_TEST_RUN_PROFILES`), a synthetic
/// trained-model statement, and an honest witness chain from M10's
/// admissible input. The run's transcript is the profile's tagged one
/// (`RunStatement::transcript`, `ForkRun::transcript`).
struct RungRun {
    sh: Shape,
    blk: BlockPublic,
    data: super::accuracy_public::AccuracyPublic,
    public: AttentionPublic,
    ff: FeedForwardPublic,
    l: usize,
    run_profile: &'static str,
    model: TrainedModelStatement,
    xs: Vec<Vec<i16>>,
    planes: Vec<Vec<i16>>,
    input: Vec<i16>,
    output: Vec<i16>,
}

impl RungRun {
    fn new(profile: &str, l: usize) -> RungRun {
        let (sh, data, public, ff) = super::range16_tests::case(built(profile), 3);
        let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
        let build = |x: &[i16]| super::witness::build_accuracy(&sh, &public, &ff, &data, x);
        // M10's admissible input, then the honest chain through every layer
        let mut s = 0usize;
        let x0 = loop {
            let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + s) % (41 + 20 * (s % 3))) as i16 - 20).collect();
            match build(&input) {
                Ok(_) => break input,
                Err(_) if s < 6 => s += 1,
                Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
            }
        };
        let ids = Ids::new(&sh).unwrap();
        let (mut xs, mut planes, mut input, mut output) = (vec![x0], Vec::new(), Vec::new(), Vec::new());
        for k in 0..l {
            let w = build(&xs[k]).unwrap_or_else(|e| panic!("{}: layer {k} of the synthetic chain is not admissible: {e}", sh.name));
            if k == 0 {
                input = w.planes[ids.at(A_X)].iter().map(|&v| v as i16).collect();
            }
            let out = w.output().unwrap();
            xs.push(unpad(&sh, &out));
            if k + 1 < l {
                planes.push(out);
            } else {
                output = out;
            }
        }
        let run_profile = super::w16_privacy_gate_tests::W16_TEST_RUN_PROFILES.iter().find(|(_, b)| *b == sh.profile).map(|(r, _)| *r).expect("a W16-family test-only run identity");
        let mut prov = Provenance::recipe("W16R2 review F3 fixture (public synthetic)", 1.0, [3; 32], [4; 32]);
        prov.rope_theta = shape::trained_rope_theta(sh.profile).expect("the profile's pinned RoPE base");
        prov.rope_scaling = shape::trained_rope_scaling(sh.profile).expect("the profile's pinned RoPE transform");
        let source = ModelSource { kind: SourceKind::PublicSyntheticRecipe, repo: "synthetic/w16r2-f3".into(), revision: "f3".into(), weights_sha256: [0; 32], config_sha256: [0; 32], checkpoint_parameters: 0, checkpoint_layers: l as u32 };
        let r0 = LayerRecord::of_block(0, &blk, vec![]);
        let records: Vec<LayerRecord> = (0..l)
            .map(|i| {
                let mut r = r0.clone();
                r.index = i as u32;
                r
            })
            .collect();
        let model = TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(&sh, run_profile, source, IntegerCalibration::as_the_code_proves(&sh, &prov), records).unwrap_or_else(|e| panic!("the synthetic {l}-layer statement: {e}"));
        RungRun { sh, blk, data, public, ff, l, run_profile, model, xs, planes, input, output }
    }
    fn blocks(&self) -> Vec<BlockPublic> {
        vec![self.blk.clone(); self.l]
    }
    /// every witness of one proof, built before the call
    fn chain(&self) -> Chain {
        let witnesses = (0..self.l).map(|k| Some(super::witness::build_accuracy(&self.sh, &self.public, &self.ff, &self.data, &self.xs[k]).expect("the chain was admissible"))).collect();
        Chain { witnesses, planes: self.planes.clone() }
    }
    /// the run statement on an endpoint policy `expected` (ruling CS-4 runs
    /// inside the constructor, before the run's header exists)
    fn statement_on(&self, context: u8, expected: ExpectedIo) -> Result<RunStatement, String> {
        RunStatement::new_bound_from_digests(RunShape::new(self.sh.clone(), self.l, self.run_profile)?, [context; 32], expected, vec![self.blk.digest(); self.l], &vec![(0, 0); self.l], &self.model)
    }
    /// the honest statement and its endpoint owners, at this profile's own policy
    fn statement(&self, context: u8) -> (RunStatement, Endpoints) {
        let (expected, owners) = prepare_endpoints(IoSpec::new_shaped(&self.sh, [context; 32], 0, 0).unwrap(), &self.input, &self.output).unwrap();
        (self.statement_on(context, expected).expect("the honest run statement"), owners)
    }
    /// an honest D12a run: its statement and its `L` segments
    fn d12a(&self, context: u8) -> (RunStatement, Vec<Vec<u8>>) {
        let (st, owners) = self.statement(context);
        let mut src = self.chain();
        let mut segs: Vec<Vec<u8>> = Vec::new();
        super::run::prove_run(&st, &self.blocks(), &mut src, owners, &mut |k, b| {
            assert_eq!(k, segs.len());
            segs.push(b);
            Ok(())
        })
        .expect("the honest D12a run proves");
        (st, segs)
    }
    /// an honest D55 fork run on `l` workers: its statement and its receipt
    fn d55(&self, context: u8) -> (RunStatement, ForkReceipt) {
        let (st, owners) = self.statement(context);
        let mut src = self.chain();
        let blocks = self.blocks();
        let rc = {
            let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
            super::run::fork::prove_run_with_forks(&fr, &blocks, &mut src, owners, self.l).expect("the honest D55 fork run proves").0
        };
        (st, rc)
    }
    /// the rate, `Q` and keys every control below relies on
    fn assert_the_profile(&self, inv_rate: usize, q: usize) {
        let sh = &self.sh;
        assert_eq!((sh.inv_rate, sh.endpoint_inv_rate, sh.opened_cols), (inv_rate, inv_rate, q), "{}: not the geometry this control is about", sh.name);
        assert!(!sh.hashes_under_the_legacy_rule() && sh.hash_tag().transcript_key().is_some() && sh.hash_tag().column_key().is_some(), "{}: the run's transcript and hashes are not keyed", sh.name);
    }
}

/// `(one internal boundary opening, one external endpoint opening)`, their
/// counted bytes at a run of `st`: a boundary carries its two claim sites
/// (`BOUNDARY_SITES` groups) over its own derived rows, an endpoint one
fn run_opening_counts(st: &RunStatement) -> (usize, usize) {
    let sh = st.rs().sh();
    let b_rows = st.boundary_spec(0).unwrap().commitment_rows();
    (w16r2_opening_bytes(sh.endpoint_log_n, sh.endpoint_inv_rate, super::run::BOUNDARY_SITES, b_rows), w16r2_opening_bytes(sh.endpoint_log_n, sh.endpoint_inv_rate, 1, sh.endpoint_rows))
}

/// One D12a segment, decoded with the verifier's own counts; its binding
/// and start tag are read from its own header (`decode_segment` compares
/// them, and the verifier compares them again), so an edit re-encoded here
/// carries the honest header and trailer.
struct SegFrame {
    seg: wire::Segment,
    lay: Layout,
    g: wire::SegGeom,
    binding: [u8; 32],
    start: [u8; 32],
    end: [u8; 32],
}

impl SegFrame {
    fn decode(st: &RunStatement, bytes: &[u8], k: usize) -> SegFrame {
        let l = st.rs().l();
        let lay = Layout::for_shape(&st.stage_shape(k).unwrap()).unwrap();
        let g = wire::SegGeom { l, k, boundary_rows: if l > 1 { st.boundary_spec(0).unwrap().commitment_rows() } else { 0 }, sites: super::run::BOUNDARY_SITES };
        let binding: [u8; 32] = bytes[8..40].try_into().unwrap();
        assert_eq!(binding, st.binding().unwrap(), "segment {k}'s binding is not where this harness reads it");
        let start: [u8; 32] = bytes[wire::RUN_HEADER - 32..wire::RUN_HEADER].try_into().unwrap();
        let (seg, end) = wire::decode_segment(bytes, &lay, g, &binding, &start).unwrap_or_else(|e| panic!("segment {k} does not decode: {e}"));
        let f = SegFrame { seg, lay, g, binding, start, end };
        assert_eq!(f.encode(), bytes, "segment {k} does not re-encode to its own bytes");
        f
    }
    fn try_encode(&self) -> Result<Vec<u8>, String> {
        wire::encode_segment(&self.seg, &self.lay, self.g, &self.binding, &self.start, &self.end)
    }
    fn encode(&self) -> Vec<u8> {
        self.try_encode().unwrap()
    }
}

/// `bytes` with the opening `old` (asserted to be at `at`) replaced by `new`
fn splice_opening(bytes: &[u8], at: usize, old: &OpeningZk, new: &OpeningZk) -> Vec<u8> {
    let (o, w) = (bytes_of(old), bytes_of(new));
    assert_eq!(&bytes[at..at + o.len()], &o[..], "the opening is not at the offset this harness computed");
    let mut b = bytes[..at].to_vec();
    b.extend(w);
    b.extend_from_slice(&bytes[at + o.len()..]);
    b
}

/// one opened column's first entry + 1 (its Merkle path no longer opens it)
fn bump_column(o: &mut OpeningZk) {
    o.columns[0].1[0] = o.columns[0].1[0].add(Fp::ONE);
}

/// the proximity vector's first PAD entry + 1 (absorbed: the verifier
/// redraws the columns, and the encoding moves at every coset point)
fn bump_prox_pad(o: &mut OpeningZk, n: usize) {
    o.prox_vec[n] = o.prox_vec[n].add(Fp2::ONE);
}

/// a column-test objection at `site`: the redrawn indices (`!= sampled`), or
/// with probability `1/N` the disagreement the moved encoding has at EVERY
/// column (both are `verify_zk_tagged`'s column round at that commitment)
fn is_the_column_round_at(e: &str, site: &str) -> bool {
    e.starts_with(&format!("{site}: pcs zk: ")) && (e.contains(" != sampled ") || e.contains(" disagrees with clear vector "))
}

/// **Review F3, the D12a run verifier.** A W16R2 rung run (`L = 3`: two
/// internal boundaries and both endpoints at rate 1/2, `Q =
/// W16R2_OPENED_COLS`, under the profile's tagged transcript and keys) and
/// the same run at W16 (rate 1/4) for the splices. The honest receipt
/// verifies, and so does its decode-and-re-encode; every frame has its
/// counted length (F4 (b)). Each control is a complete receipt that the
/// verifier REJECTS, at the site it asserts:
/// * (i) W16's rate-1/4 `B_1` opening, and its rate-1/4 output-endpoint
///   opening, spliced into the W16R2 receipt: the frame is not the counted
///   length the verifier's OWN shape gives, so the wire refuses it before a
///   byte is hashed; the frame format cannot even carry a 16-entry path, and
///   handed the decoded opening the verifier's T-4 refuses "16 entries ... 15
///   deep" (and the encoder will not write it);
/// * (ii) one entry of one opened column of `B_1`, `B_0`, the input
///   endpoint and the output endpoint: "Merkle path" at that site;
/// * (iii) one pad entry of `B_1`'s, and of the output endpoint's, proximity
///   vector + 1: the column round at that site.
#[test]
fn w16r2_f3_run_level_controls_under_the_d12a_run_verifier() {
    let (r2, w16) = (RungRun::new(shape::W16R2_RUNG_H24, 3), RungRun::new(shape::W16_RUNG_H24, 3));
    r2.assert_the_profile(shape::W16R2_INV_RATE, shape::W16R2_OPENED_COLS);
    w16.assert_the_profile(4, 256);
    let (st, segs) = r2.d12a(91);
    let blocks = r2.blocks();
    super::run::verify_run(&st, &blocks, &segs).expect("the honest W16R2 L3 D12a run verifies");
    let l = st.rs().l();
    // ---- F4 (b): every segment is the codec's length and the count's
    let rb = r2.sh.receipt_bytes();
    let (b_open, e_open) = run_opening_counts(&st);
    let frames: Vec<SegFrame> = (0..l).map(|k| SegFrame::decode(&st, &segs[k], k)).collect();
    for (k, f) in frames.iter().enumerate() {
        let counted = wire::RUN_HEADER
            + (if k + 1 < l { 32 } else { 0 })
            + 3 * 32
            + rb.slots
            + mask_opening_bytes(f.lay.m_rows())
            + w16r2_opening_bytes(r2.sh.log_cols, r2.sh.inv_rate, r2.sh.a_groups(), f.lay.a_rows)
            + w16r2_opening_bytes(r2.sh.log_cols, r2.sh.inv_rate, r2.sh.h_groups(), f.lay.h_rows)
            + (if k == 0 { e_open } else { b_open })
            + (if k + 1 == l { e_open } else { 0 })
            + wire::RUN_TRAILER;
        assert_eq!((segs[k].len(), wire::segment_len(&f.lay, f.g)), (counted, counted), "segment {k}: the frame, the codec's segment_len and the count disagree");
        assert_eq!((f.seg.a_open.size_bytes(), f.seg.h_open.size_bytes(), f.seg.mask_open.size_bytes()), (rb.a_opening, rb.h_opening, rb.mask_opening), "segment {k}: an opening is not its counted size");
        assert_eq!(f.seg.in_open.size_bytes(), if k == 0 { e_open } else { b_open }, "segment {k}: the opening it closes");
    }
    let fresh: Vec<Vec<u8>> = frames.iter().map(SegFrame::encode).collect();
    super::run::verify_run(&st, &blocks, &fresh).expect("the decoded and re-encoded honest receipt verifies");
    eprintln!("W16R2 F3 D12a | honest W16R2 rung L{l} run: verifies (and re-encoded); segments {:?} B = the codec's segment_len = the count (boundary opening {b_open} B, endpoint opening {e_open} B at Q {})", segs.iter().map(Vec::len).collect::<Vec<_>>(), r2.sh.opened_cols);
    // ---- the rate-1/4 run whose openings are spliced in
    let (st4, segs4) = w16.d12a(92);
    super::run::verify_run(&st4, &w16.blocks(), &segs4).expect("the honest W16 (rate 1/4) L3 run verifies under its own profile");
    let last4 = SegFrame::decode(&st4, &segs4[l - 1], l - 1);
    let (w16_b1, w16_out) = (last4.seg.in_open.clone(), last4.seg.out_open.clone().unwrap());
    let reject = |what: &str, k: usize, bytes: Vec<u8>| -> String {
        let mut bad = segs.clone();
        bad[k] = bytes;
        let e = super::run::verify_run(&st, &blocks, &bad).err().unwrap_or_else(|| panic!("RUN CONTROL (D12a) {what}: ACCEPTED"));
        eprintln!("W16R2 F3 D12a | {what} | REJECTED: {e}");
        e
    };
    let edited = |k: usize, edit: &dyn Fn(&mut wire::Segment)| -> Vec<u8> {
        let mut f = SegFrame::decode(&st, &segs[k], k);
        edit(&mut f.seg);
        f.encode()
    };
    // ---- (i) the rate-1/4 openings spliced in
    let (d4, d2) = (wire::path_len(&protocol::endpoint_pcs_params(&w16.sh)), wire::path_len(&protocol::endpoint_pcs_params(&r2.sh)));
    assert_eq!((d4, d2), (16, 15));
    let last = &frames[l - 1];
    let out_len = last.seg.out_open.as_ref().unwrap().size_bytes();
    let out_at = segs[l - 1].len() - wire::RUN_TRAILER - out_len;
    let in_at = out_at - last.seg.in_open.size_bytes();
    for (what, at, old, new, t4_site) in [
        ("(i) W16's rate-1/4 B_1 opening spliced into segment 2", in_at, &last.seg.in_open, &w16_b1, "incoming boundary or endpoint"),
        ("(i) W16's rate-1/4 output-endpoint opening spliced into segment 2", out_at, last.seg.out_open.as_ref().unwrap(), &w16_out, "run output endpoint"),
    ] {
        let bytes = splice_opening(&segs[l - 1], at, old, new);
        let n_spliced = bytes.len();
        let e = reject(what, l - 1, bytes);
        assert_eq!(e, format!("private run wire: segment {} is {n_spliced} B, the counted length is {}", l - 1, segs[l - 1].len()), "{what}");
        // the decoded opening, handed to the verifier's own T-4 and encoder
        let mut f = SegFrame::decode(&st, &segs[l - 1], l - 1);
        if t4_site == "run output endpoint" {
            f.seg.out_open = Some(new.clone());
        } else {
            f.seg.in_open = new.clone();
        }
        let t4 = super::hash_domain::segment_paths_are_the_tree_depth(&f.seg, &r2.sh).expect_err("T-4 accepted a rate-1/4 path at a rate-1/2 commitment");
        assert_eq!(t4, format!("private block: opened column 0 of the {t4_site} commitment carries a Merkle path of {d4} entries; this commitment's tree is {d2} deep (T-4)"));
        assert_eq!(f.try_encode().err().as_deref(), Some("private run wire: opening shape"), "{what}: the encoder wrote it");
        eprintln!("W16R2 F3 D12a | {what}, as a decoded opening | T-4: {t4}; the encoder: private run wire: opening shape");
    }
    // ---- (ii) one entry of one opened column (`out`: the segment's output
    // endpoint opening, otherwise the opening it closes)
    for (what, k, site, out) in [
        ("(ii) one B_1 column entry + 1", 2usize, "boundary 1", false),
        ("(ii) one B_0 column entry + 1", 1, "boundary 0", false),
        ("(ii) one input-endpoint column entry + 1", 0, "run input endpoint", false),
        ("(ii) one output-endpoint column entry + 1", 2, "run output endpoint", true),
    ] {
        let e = reject(what, k, edited(k, &|s: &mut wire::Segment| bump_column(if out { s.out_open.as_mut().unwrap() } else { &mut s.in_open })));
        assert!(e.starts_with(&format!("{site}: pcs zk: Merkle path for column ")) && e.ends_with(" fails"), "{what}: rejected, but not at {site}'s Merkle path: {e}");
    }
    // ---- (iii) one pad entry of a proximity vector + 1
    let n_e = 1usize << r2.sh.endpoint_log_n;
    for (what, site, out) in [("(iii) B_1's proximity vector, first pad entry + 1", "boundary 1", false), ("(iii) the output endpoint's proximity vector, first pad entry + 1", "run output endpoint", true)] {
        let e = reject(what, 2, edited(2, &|s: &mut wire::Segment| bump_prox_pad(if out { s.out_open.as_mut().unwrap() } else { &mut s.in_open }, n_e)));
        assert!(is_the_column_round_at(&e, site), "{what}: rejected, but not at {site}'s column round: {e}");
    }
    super::run::verify_run(&st, &blocks, &segs).expect("the unedited receipt still verifies");
}

/// One D55 tail, decoded with the verifier's own counts (its binding and S1
/// tag read from its own header, compared by `decode_tail` and again by the
/// verifier), so an edit re-encoded here carries the honest header and end
/// tag.
struct TailBytes {
    t: super::wire::fork::TailFrame,
    sh: Shape,
    l: usize,
    boundary_rows: usize,
    binding: [u8; 32],
    s1: [u8; 32],
    end: [u8; 32],
}

impl TailBytes {
    fn decode(st: &RunStatement, rc: &ForkReceipt) -> TailBytes {
        let fr = ForkRun::new(st, D55OptIn::unreviewed_prototype()).unwrap();
        let (sh, l) = (st.rs().sh().clone(), st.rs().l());
        let boundary_rows = st.boundary_spec(0).unwrap().commitment_rows();
        let binding = fr.binding().unwrap();
        assert_eq!(&rc.tail[8..40], &binding[..], "the tail's binding is not where this harness reads it");
        let s1: [u8; 32] = rc.tail[48..80].try_into().unwrap();
        let (t, end) = wire::fork::decode_tail(&rc.tail, &sh, &binding, l, boundary_rows, super::run::BOUNDARY_SITES, &s1).unwrap_or_else(|e| panic!("the tail does not decode: {e}"));
        let b = TailBytes { t, sh, l, boundary_rows, binding, s1, end };
        assert_eq!(b.encode(), rc.tail, "the tail does not re-encode to its own bytes");
        b
    }
    fn try_encode(&self) -> Result<Vec<u8>, String> {
        wire::fork::encode_tail(&self.t, &self.sh, &self.binding, self.l, self.boundary_rows, super::run::BOUNDARY_SITES, &self.s1, &self.end)
    }
    fn encode(&self) -> Vec<u8> {
        self.try_encode().unwrap()
    }
}

/// a D55 tail's openings in frame order: `B_0 .. B_{L-2}`, then the input
/// endpoint (`L - 1`), then the output endpoint (`L`)
fn tail_opening(t: &mut wire::fork::TailFrame, which: usize) -> &mut OpeningZk {
    let b = t.boundary_opens.len();
    if which < b {
        &mut t.boundary_opens[which]
    } else if which == b {
        &mut t.in_open
    } else {
        &mut t.out_open
    }
}

/// **Review F3, the D55 fork verifier.** The same W16R2 rung run (`L = 3`)
/// proved as a D55 fork run, and the W16 one for the splices. The honest
/// receipt verifies (and its re-encoded tail); the head, every fork frame and
/// the tail have their counted lengths and `decode_fork`'s openings their
/// counted sizes (F4 (b)). The controls, on the tail (which carries every
/// boundary and endpoint opening), each REJECTED by `verify_run_with_forks`
/// at the site asserted:
/// * (i) W16's rate-1/4 `B_1` and output-endpoint openings spliced in: the
///   tail is not its counted length; as decoded openings, T-4 "16 entries
///   ... 15 deep" at the verifier's own site, and the encoder refuses them;
/// * (ii) one opened column entry of `B_1`, `B_0`, the input endpoint and the
///   output endpoint: "Merkle path" at that site;
/// * (iii) one pad entry of `B_1`'s and of the output endpoint's proximity
///   vector + 1: the column round at that site.
#[test]
fn w16r2_f3_run_level_controls_under_the_d55_fork_verifier() {
    let (r2, w16) = (RungRun::new(shape::W16R2_RUNG_H24, 3), RungRun::new(shape::W16_RUNG_H24, 3));
    r2.assert_the_profile(shape::W16R2_INV_RATE, shape::W16R2_OPENED_COLS);
    w16.assert_the_profile(4, 256);
    let (st, rc) = r2.d55(93);
    let blocks = r2.blocks();
    let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
    super::run::fork::verify_run_with_forks(&fr, &blocks, &rc, 3).expect("the honest W16R2 L3 D55 fork run verifies");
    let l = st.rs().l();
    // ---- F4 (b): the head, the fork frames and the tail at their counts
    let rb = r2.sh.receipt_bytes();
    let (b_open, e_open) = run_opening_counts(&st);
    let binding = fr.binding().unwrap();
    assert_eq!(rc.head.len(), wire::fork::head_len(l));
    assert_eq!(rc.head.len(), 8 + 32 + 8 + 32 * (l - 1) + 32);
    for (k, bytes) in rc.forks.iter().enumerate() {
        let lay = Layout::for_shape(&st.stage_shape(k).unwrap()).unwrap();
        let counted = 8 + 32 + 8 + 8 + 32 + 3 * 32 + rb.slots + mask_opening_bytes(lay.m_rows()) + w16r2_opening_bytes(r2.sh.log_cols, r2.sh.inv_rate, r2.sh.a_groups(), lay.a_rows) + w16r2_opening_bytes(r2.sh.log_cols, r2.sh.inv_rate, r2.sh.h_groups(), lay.h_rows) + 32;
        assert_eq!((bytes.len(), wire::fork::fork_len(&lay)), (counted, counted), "fork {k}: the frame, the codec's fork_len and the count disagree");
        let start: [u8; 32] = bytes[56..88].try_into().unwrap();
        let (f, _) = wire::fork::decode_fork(bytes, &lay, &binding, l, k, &start).unwrap_or_else(|e| panic!("fork {k} does not decode: {e}"));
        assert_eq!((f.a_open.size_bytes(), f.h_open.size_bytes(), f.mask_open.size_bytes()), (rb.a_opening, rb.h_opening, rb.mask_opening), "fork {k}: an opening is not its counted size");
    }
    let tb = TailBytes::decode(&st, &rc);
    let tail_counted = 8 + 32 + 8 + 32 + (l - 1) * b_open + 2 * e_open + 32;
    assert_eq!((rc.tail.len(), wire::fork::tail_len(&r2.sh, l, tb.boundary_rows, super::run::BOUNDARY_SITES)), (tail_counted, tail_counted), "the tail, the codec's tail_len and the count disagree");
    assert!(tb.t.boundary_opens.iter().all(|o| o.size_bytes() == b_open) && tb.t.in_open.size_bytes() == e_open && tb.t.out_open.size_bytes() == e_open);
    super::run::fork::verify_run_with_forks(&fr, &blocks, &ForkReceipt { tail: tb.encode(), ..rc.clone() }, 3).expect("the re-encoded honest tail verifies");
    eprintln!("W16R2 F3 D55 | honest W16R2 rung L{l} fork run: verifies (and re-encoded); head {} B, forks {:?} B, tail {} B = the codec's counts = the count (boundary opening {b_open} B, endpoint opening {e_open} B at Q {})", rc.head.len(), rc.forks.iter().map(Vec::len).collect::<Vec<_>>(), rc.tail.len(), r2.sh.opened_cols);
    // ---- the rate-1/4 fork run whose openings are spliced in
    let (st4, rc4) = w16.d55(94);
    let fr4 = ForkRun::new(&st4, D55OptIn::unreviewed_prototype()).unwrap();
    super::run::fork::verify_run_with_forks(&fr4, &w16.blocks(), &rc4, 3).expect("the honest W16 (rate 1/4) L3 fork run verifies under its own profile");
    let tb4 = TailBytes::decode(&st4, &rc4);
    let reject = |what: &str, tail: Vec<u8>| -> String {
        let e = super::run::fork::verify_run_with_forks(&fr, &blocks, &ForkReceipt { tail, ..rc.clone() }, 3).err().unwrap_or_else(|| panic!("RUN CONTROL (D55) {what}: ACCEPTED"));
        eprintln!("W16R2 F3 D55 | {what} | REJECTED: {e}");
        e
    };
    let edited = |edit: &dyn Fn(&mut wire::fork::TailFrame)| -> Vec<u8> {
        let mut b = TailBytes::decode(&st, &rc);
        edit(&mut b.t);
        b.encode()
    };
    // ---- (i) the rate-1/4 openings spliced in
    let (d4, d2) = (wire::path_len(&protocol::endpoint_pcs_params(&w16.sh)), wire::path_len(&protocol::endpoint_pcs_params(&r2.sh)));
    let ep = protocol::endpoint_pcs_params(&r2.sh);
    let b1_at = 80 + b_open;
    let out_at = rc.tail.len() - 32 - e_open;
    for (what, at, old, new, site) in [
        ("(i) W16's rate-1/4 B_1 opening spliced into the tail", b1_at, &tb.t.boundary_opens[1], &tb4.t.boundary_opens[1], "boundary 1"),
        ("(i) W16's rate-1/4 output-endpoint opening spliced into the tail", out_at, &tb.t.out_open, &tb4.t.out_open, "run output endpoint"),
    ] {
        let tail = splice_opening(&rc.tail, at, old, new);
        let n_spliced = tail.len();
        let e = reject(what, tail);
        assert_eq!(e, format!("D55 wire: the tail is {n_spliced} B, the counted length is {}", rc.tail.len()), "{what}");
        let t4 = super::hash_domain::paths_are_the_tree_depth(site, &ep, new).expect_err("T-4 accepted a rate-1/4 path at a rate-1/2 commitment");
        assert_eq!(t4, format!("private block: opened column 0 of the {site} commitment carries a Merkle path of {d4} entries; this commitment's tree is {d2} deep (T-4)"));
        let mut b = TailBytes::decode(&st, &rc);
        if site == "boundary 1" {
            b.t.boundary_opens[1] = new.clone();
        } else {
            b.t.out_open = new.clone();
        }
        assert_eq!(b.try_encode().err().as_deref(), Some("D55 wire: tail opening shape"), "{what}: the encoder wrote it");
        eprintln!("W16R2 F3 D55 | {what}, as a decoded opening | T-4 at the verifier's `{site}` site: {t4}; the encoder: D55 wire: tail opening shape");
    }
    // ---- (ii) one entry of one opened column (`which`: the tail's openings
    // in frame order, B_0 .. B_{L-2}, then the input and output endpoints)
    for (what, site, which) in [
        ("(ii) one B_1 column entry + 1", "D55: boundary 1", 1usize),
        ("(ii) one B_0 column entry + 1", "D55: boundary 0", 0),
        ("(ii) one input-endpoint column entry + 1", "D55: run input endpoint", l - 1),
        ("(ii) one output-endpoint column entry + 1", "D55: run output endpoint", l),
    ] {
        let e = reject(what, edited(&|t: &mut wire::fork::TailFrame| bump_column(tail_opening(t, which))));
        assert!(e.starts_with(&format!("{site}: pcs zk: Merkle path for column ")) && e.ends_with(" fails"), "{what}: rejected, but not at {site}'s Merkle path: {e}");
    }
    // ---- (iii) one pad entry of a proximity vector + 1
    let n_e = 1usize << r2.sh.endpoint_log_n;
    for (what, site, which) in [("(iii) B_1's proximity vector, first pad entry + 1", "D55: boundary 1", 1usize), ("(iii) the output endpoint's proximity vector, first pad entry + 1", "D55: run output endpoint", l)] {
        let e = reject(what, edited(&|t: &mut wire::fork::TailFrame| bump_prox_pad(tail_opening(t, which), n_e)));
        assert!(is_the_column_round_at(&e, site), "{what}: rejected, but not at {site}'s column round: {e}");
    }
    super::run::fork::verify_run_with_forks(&fr, &blocks, &rc, 3).expect("the unedited fork receipt still verifies");
}

/// **Review F3 (iv): an endpoint policy whose endpoints were committed at
/// rate 1/4** (W16's, at the same plane, under W16's keys) handed to a W16R2
/// run: refused by ruling CS-4 (`policy_fits_the_shape`) inside the run
/// statement's constructor — before the run's header transcript exists, so
/// before any hash of the run. Both verifiers take that statement (D12a's
/// `verify_run` and D55's `ForkRun::new`), so neither can be reached with
/// it. The same planes under W16R2's own policy build a statement.
#[test]
fn w16r2_f3_an_endpoint_policy_committed_at_rate_one_quarter_is_refused_by_cs4() {
    let r2 = RungRun::new(shape::W16R2_RUNG_H24, 3);
    let w16sh = super::range16_tests::case(built(shape::W16_RUNG_H24), 3).0;
    assert_eq!((w16sh.t_pad, w16sh.d_pad), (r2.sh.t_pad, r2.sh.d_pad), "the two rungs do not share the endpoint plane");
    let (quarter, _) = prepare_endpoints(IoSpec::new_shaped(&w16sh, [95; 32], 0, 0).unwrap(), &r2.input, &r2.output).expect("the rate-1/4 endpoints commit");
    let e = r2.statement_on(95, quarter).err().expect("RUN CONTROL (iv): A RATE-1/4 ENDPOINT POLICY WAS ACCEPTED BY A W16R2 RUN");
    let (mine, theirs) = ((w16sh.endpoint_log_n, w16sh.endpoint_inv_rate, w16sh.endpoint_rows, w16sh.opened_cols), (r2.sh.endpoint_log_n, r2.sh.endpoint_inv_rate, r2.sh.endpoint_rows, r2.sh.opened_cols));
    assert_eq!(e, format!("private run: {}: its endpoint commitment parameters (log_n, rate, rows, opened columns) are {mine:?}, this shape's are {theirs:?}", super::CS4_POLICY_REFUSAL));
    eprintln!("W16R2 F3 (iv) | an endpoint policy committed at rate 1/4 handed to a W16R2 run | REFUSED before the run header: {e}");
    let (st, _) = r2.statement(96);
    assert_eq!(st.rs().sh().opened_cols, shape::W16R2_OPENED_COLS);
}

// ------------------------------------------------ the accounting inputs

/// **The inputs of `results/zk60_w16r2_20261101/ACCOUNTING.md`, from the
/// code.** One `W16R2-ACCOUNTING` line per profile (each W16R2 profile and
/// its W16 sibling): the regular commitments' geometry, the masking
/// commitment's constants, the layout's rows, the lookup counts and range
/// families (the LogUp term's `N` and `T_d`), and the slot table's
/// `sum (main + ext) degree` (the sumcheck term). The 8B counts are asserted
/// equal to the W16 review's (`REVIEW_W16_20261101.md` §1), so the recount
/// rests on the same `N`.
#[test]
fn w16r2_accounting_inputs_are_printed_from_the_code() {
    let mut names = Vec::new();
    for (r2, w16) in PAIRS {
        for p in [r2, w16] {
            let sh = built(p);
            let lay = Layout::for_shape(&sh).unwrap();
            let lookup_words: usize = sh.lookup_doms().iter().map(|d| lay.lookups(*d).len() * sh.size(*d)).sum();
            let (exp, act) = (sh.size(Dom::S), sh.size(Dom::F));
            let fams: Vec<(u32, usize)> = sh.range_families().iter().map(|f| (f.width, f.sub)).collect();
            let mut widths: Vec<u32> = fams.iter().map(|f| f.0).collect();
            widths.dedup();
            let range_entries: usize = widths.iter().map(|w| 1usize << w).sum();
            let sl = sh.slots();
            let sc: usize = (0..sh.n_slots()).map(|s| (sl[s].0 + sl[s].1) * sl[s].2).sum();
            let zc: usize = (0..sh.n_slots()).map(|s| 3 * (sl[s].0 + sl[s].1) + 3).sum();
            let (col, ecol) = sh.regular_column_terms_log2();
            let n = 1usize << sh.log_cols;
            let nn = n * sh.inv_rate;
            let k = n + sh.opened_cols;
            if sh.tokens == 128 {
                assert_eq!((lookup_words, exp, act, range_entries), (32_276_480, 524_288, 2_097_152, 110_772), "{}: the lookup counts are not the W16 review's", sh.name);
            }
            // the statement's LogUp term is `N + 4 T_d - 1`, the range tables included
            let t_d = 512 + 4 * 4096 + range_entries;
            assert_eq!(super::token_io::run::r13_block_logup_numerator(&sh), Some((lookup_words + exp + act + 4 * t_d - 1) as u128), "{}: the LogUp numerator", sh.name);
            eprintln!(
                "W16R2-ACCOUNTING {{\"name\":\"{}\",\"profile\":\"{}\",\"tokens\":{},\"regime\":\"{:?}\",\"log_cols\":{},\"n\":{n},\"inv_rate\":{},\"N\":{nn},\"Q\":{},\"q_pad\":{},\"K\":{k},\"e_unique\":{},\"endpoint_log_n\":{},\"endpoint_inv_rate\":{},\"a_rows\":{},\"h_rows\":{},\"endpoint_rows\":{},\"m_rows\":{},\"mask_log_dom\":{},\"mask_log_msg\":{},\"mask_q\":{},\"lookup_words\":{lookup_words},\"exp_queries\":{exp},\"act_queries\":{act},\"range_families\":{:?},\"range_entries\":{range_entries},\"slots\":{},\"sumcheck_main_ext_degree\":{sc},\"zerocheck_allowance\":{zc},\"column_log2\":{col:.4},\"endpoint_column_log2\":{ecol:.4},\"receipt_bytes_counted\":{}}}",
                sh.name,
                sh.profile,
                sh.tokens,
                sh.column_regime(),
                sh.log_cols,
                sh.inv_rate,
                sh.opened_cols,
                ZkOpts::standard(&protocol::pcs_params_at(&sh)).q_pad,
                (nn - k) / 2,
                sh.endpoint_log_n,
                sh.endpoint_inv_rate,
                lay.a_rows,
                lay.h_rows,
                sh.endpoint_rows,
                lay.m_rows(),
                crate::zk::MASK_LOG_DOM,
                crate::zk::MASK_LOG_MSG,
                crate::zk::MASK_Q,
                fams,
                sh.n_slots(),
                sh.receipt_bytes().total,
            );
            names.push(sh.name);
        }
    }
    assert_eq!(names.len(), 6);
}

// ------------------------------------------------ the A/B on one binary

/// **THE A/B, W16 against W16R2 on one binary** (ignored; guarded, alone,
/// `HL_PB_ORACLE=0`). For each profile in `HL_W16R2_AB` (default the two 8B
/// T128 profiles), M4's trained recipe (synthetic diagonal weights, its
/// admissible input). One cold Metal pass each (kernel compiles), then
/// `HL_W16R2_AB_WARM` (default 3) warm passes INTERLEAVED across the arms;
/// the block core verified `HL_W16R2_AB_VERIFY` (default 3) times on the CPU
/// per arm; the core's bytes. `HL_METAL_TIMING=1` in a SEPARATE run gives
/// the GPU commit attribution (its `[ZK60-METAL] commit` lines).
#[cfg(feature = "gpu-metal")]
#[test]
#[ignore = "heavy: 8B T128 blocks on Metal, toggles HL_GPU in-process; run alone by name with HL_PB_ORACLE=0"]
fn w16r2_ab_w16_against_w16r2_on_one_binary() {
    use crate::private_block::shape::NormCalibration;
    let want = std::env::var("HL_W16R2_AB").unwrap_or_else(|_| "W16_8B_T128_H24,W16R2_8B_T128_H24".to_string());
    let warm: usize = std::env::var("HL_W16R2_AB_WARM").ok().and_then(|v| v.parse().ok()).unwrap_or(3).max(1);
    let verifies: usize = std::env::var("HL_W16R2_AB_VERIFY").ok().and_then(|v| v.parse().ok()).unwrap_or(3).max(1);
    struct Arm {
        sh: Shape,
        blk: BlockPublic,
        data: crate::private_block::accuracy_public::AccuracyPublic,
        public: AttentionPublic,
        ff: FeedForwardPublic,
        input: Vec<i16>,
        cores: Vec<f64>,
        last: Option<CoreProof>,
    }
    let mut arms: Vec<Arm> = Vec::new();
    for name in want.split(',') {
        let spec = shape::W16_PROFILES.iter().chain(shape::W16R2_PROFILES.iter()).find(|s| s.name == name).unwrap_or_else(|| panic!("{name}: not a W16 or W16R2 profile"));
        let cal = NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 100, cn_m: 100, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
        let original = Shape::accuracy_trained(spec.profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).unwrap();
        let (sh, data, public, ff) = super::range16_tests::case(original, 3);
        let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
        let mut seed = 0usize;
        let input = loop {
            let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
            match super::witness::build_accuracy(&sh, &public, &ff, &data, &input) {
                Ok(_) => break input,
                Err(_) if seed < 6 => seed += 1,
                Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
            }
        };
        arms.push(Arm { sh, blk, data, public, ff, input, cores: Vec::new(), last: None });
    }
    // one timed core proof on the device; the witness is built before the clock
    let pass = |a: &Arm| -> (f64, CoreProof) {
        let w = super::witness::build_accuracy(&a.sh, &a.public, &a.ff, &a.data, &a.input).unwrap();
        let lay = Layout::for_shape(&a.sh).unwrap();
        let (ein, eout) = io_planes(&a.sh, &w);
        let ntt = NttTables::new(protocol::ntt_log_at(&a.sh));
        let mut rng = ZkRng::new(20261101, b"zk60 W16R2 core");
        let mut tr = header(&a.sh, &lay);
        let mut ph = super::timing::Phases::start();
        let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
        std::env::set_var("HL_GPU", "1");
        let t = std::time::Instant::now();
        let core = protocol::prove_core(&a.sh, &lay, &a.blk, w, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick).expect("the A/B core proof");
        let s = t.elapsed().as_secs_f64();
        std::env::remove_var("HL_GPU");
        (s, core)
    };
    for a in arms.iter() {
        let (s, _) = pass(a);
        eprintln!("W16R2-AB {} cold (kernel compiles) prove core {s:.3} s", a.sh.name);
    }
    for p in 0..warm {
        for a in arms.iter_mut() {
            let (s, core) = pass(a);
            eprintln!("W16R2-AB {} warm pass {p} prove core {s:.3} s", a.sh.name);
            a.cores.push(s);
            a.last = Some(core);
        }
    }
    let med = |v: &[f64]| -> f64 {
        let mut c = v.to_vec();
        c.sort_by(|x, y| x.partial_cmp(y).unwrap());
        c[c.len() / 2]
    };
    for a in arms.iter() {
        let core = a.last.as_ref().unwrap();
        let mut vs = Vec::new();
        for _ in 0..verifies {
            let t = std::time::Instant::now();
            verify(&a.sh, &a.blk, core).expect("the A/B core verifies");
            vs.push(t.elapsed().as_secs_f64());
        }
        let (bytes, ao, ho, mo, slots) = core_bytes(core);
        let rb = a.sh.receipt_bytes();
        let (col, _) = a.sh.regular_column_terms_log2();
        eprintln!(
            "W16R2-AB SUMMARY {} rate 1/{} Q {} | prove core warm {:?} s, median {:.3} s | verify core (CPU) {:?} s, median {:.3} s | core bytes {bytes} (A open {ao}, H open {ho}, M open {mo}, slots {slots}) | one endpoint/boundary opening (counted) {} B | column term 2^{col:.3}",
            a.sh.name,
            a.sh.inv_rate,
            a.sh.opened_cols,
            a.cores.iter().map(|s| (s * 1000.0).round() / 1000.0).collect::<Vec<_>>(),
            med(&a.cores),
            vs.iter().map(|s| (s * 1000.0).round() / 1000.0).collect::<Vec<_>>(),
            med(&vs),
            rb.endpoint_openings / 2,
        );
    }
    let (compile, rounds) = crate::gpu::metal_sumcheck_stats();
    eprintln!("W16R2-AB device evidence: Metal kernel compile {compile:.3} s, device sumcheck rounds {rounds:.3} s");
}

/// **D63 L3 finding F16.** The run's context is never absorbed, so the run statement must bind it to
/// the context its endpoint spec carries, which is absorbed. A statement whose context differs from
/// its endpoint spec's is REFUSED; the matching one is built.
#[test]
fn f16_a_run_context_that_differs_from_the_endpoint_spec_is_refused() {
    let r = RungRun::new(shape::W16R2_RUNG_H24, 1);
    let (expected, _) = prepare_endpoints(IoSpec::new_shaped(&r.sh, [7; 32], 0, 0).unwrap(), &r.input, &r.output).unwrap();
    let e = r.statement_on(8, expected).err().expect("a run statement with a context other than its endpoint spec's was built");
    assert!(e.contains("differs from the context its endpoint spec binds"), "{e}");
    let (expected, _) = prepare_endpoints(IoSpec::new_shaped(&r.sh, [7; 32], 0, 0).unwrap(), &r.input, &r.output).unwrap();
    r.statement_on(7, expected).expect("the matching context builds");
}

// ------------------------------------------- A8: the openings' store folds

/// splitmix64, for the A8 fold tests' words and coefficients
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn a8_mix(x: &mut u64) -> u64 {
    *x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// the per-term reference (`fold_rows_host`, zkp-core's arithmetic) of
/// `rho^T [M | pads]`: the message fold, then the pad fold appended, as
/// `pcs::fold_rows_multi_zk` forms the hiding opening's vectors before A8
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn a8_reference(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>], pads: Option<(&[u64], usize)>) -> Vec<Vec<Fp2>> {
    let mut m = crate::gpu::metal_fold_rows_host_for_test(src, rows, n, nn, ir, rhos);
    if let Some((p, q)) = pads {
        let pf = crate::gpu::metal_fold_rows_host_for_test(p, rows, q, q, 1, rhos);
        for (a, b) in m.iter_mut().zip(pf) {
            a.extend(b);
        }
    }
    m
}

/// every A8 form at the chunk widths `widths` (and the rule's), with and
/// without the small-word path, against the per-term reference; and the M11
/// forms on the message part. Returns how many forms were compared.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[allow(clippy::too_many_arguments)]
fn a8_check_forms(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>], pads: Option<(&[u64], usize)>, widths: &[usize], what: &str) -> usize {
    use crate::gpu::MetalA8Seg as Seg;
    let want = a8_reference(src, rows, n, nn, ir, rhos, pads);
    let msg_want: Vec<Vec<Fp2>> = want.iter().map(|v| v[..n].to_vec()).collect();
    assert!(crate::gpu::metal_fold_rows_host_m11_for_test(src, rows, n, nn, ir, rhos) == msg_want, "{what}: the M11 forms differ from the per-term fold");
    let mut compared = 1;
    for small in [false, true] {
        // the production options (`a8_opts`), then each width without prefetch
        let prod = crate::gpu::metal_a8_opts(n, small);
        {
            let mut segs = vec![Seg { src, n, nn, ir }];
            if let Some((p, q)) = pads {
                segs.push(Seg { src: p, n: q, nn: q, ir: 1 });
            }
            assert!(crate::gpu::metal_fold_segments_a8_opts(&segs, rows, rhos, prod) == want, "{what}: the A8 fold at the production options ({prod:?}) differs from the per-term fold");
            assert!(crate::gpu::metal_fold_rows_host_a8(src, rows, n, nn, ir, rhos, prod) == msg_want, "{what}: the A8 message fold at the production options ({prod:?}) differs from the per-term fold");
            compared += 2;
        }
        for &w in widths.iter().chain(std::iter::once(&prod.w)) {
            let mut segs = vec![Seg { src, n, nn, ir }];
            if let Some((p, q)) = pads {
                segs.push(Seg { src: p, n: q, nn: q, ir: 1 });
            }
            let got = crate::gpu::metal_fold_segments_a8(&segs, rows, rhos, w, small);
            assert!(got == want, "{what}: the A8 fold (w {w}, small {small}) differs from the per-term fold");
            let got1 = crate::gpu::metal_fold_rows_host_a8(src, rows, n, nn, ir, rhos, crate::gpu::MetalA8Opts { w, small, pf: 0, neon: false });
            assert!(got1 == msg_want, "{what}: the A8 message fold (w {w}, small {small}) differs from the per-term fold");
            compared += 2;
            // the prefetch distances and the NEON small lanes
            for (pf, neon) in [(1usize, false), (2, true), (5, true)] {
                let opts = crate::gpu::MetalA8Opts { w, small, pf, neon };
                let got = crate::gpu::metal_fold_segments_a8_opts(&segs, rows, rhos, opts);
                assert!(got == want, "{what}: the A8 fold ({opts:?}) differs from the per-term fold");
                compared += 1;
            }
        }
    }
    compared
}

/// **[A8] every store fold form is the per-term fold, word for word.** Random
/// canonical words of every kind (full width, `p - 1`, small signed integers of
/// both signs, the small path's edges `2^15 - 1`, `2^15`, `p - 2^15`,
/// `p - 2^15 - 1`), rows that are all small, small but for the odd word, full
/// or zero; coefficient vectors dense, in blocks, sparse and nearly empty, with
/// entries `1`, `p - 1`, `p - 2` and random; strided (systematic) and plain
/// sources; with and without the pad segment (`q` 1, 7, 280); chunk widths
/// from 1 to wider than the rows; no vectors at all. Then the small path's
/// overflow edge: `2^16 - 1` rows of the largest small words against
/// coefficients whose 32-bit halves are both near `2^32`, and `2^16` rows,
/// where the path must stand aside.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
fn a8_store_fold_forms_equal_the_per_term_fold_word_for_word() {
    let p = crate::field::P;
    let h = 1u64 << 15;
    let small_edges = [0u64, 1, h - 1, p - h, p - 1];
    let edges = [0u64, 1, h - 1, h, p - h, p - h - 1, 1 << 16, (1 << 16) - 1, p - 1, p - 2];
    let mut seed = 0xA8A8_2026_1105u64;
    let mut compared = 0usize;
    let shapes: [(usize, usize, usize, usize, usize, Option<usize>); 9] = [
        (1, 1, 1, 1, 1, None),
        (37, 300, 300, 1, 3, Some(7)),
        (64, 513, 2052, 4, 2, None),
        (9, 256, 512, 2, 5, Some(280)),
        (300, 1024, 1024, 1, 37, Some(280)),
        (70, 100, 100, 1, 0, None),
        (40, 64, 64, 1, 10, Some(1)),
        (5, 33, 33, 1, 17, Some(280)),
        (128, 96, 96, 1, 1, None),
    ];
    for (si, &(rows, n, nn, ir, k, q)) in shapes.iter().enumerate() {
        let word = |kind: u64, s: &mut u64| -> u64 {
            let r = a8_mix(s);
            match kind {
                // all small: small signed integers of both signs and the small edges
                0 => match r % 4 {
                    0 => r % h,
                    1 => p - 1 - (r >> 8) % h,
                    2 => small_edges[(r >> 4) as usize % small_edges.len()],
                    _ => (r >> 9) % 256,
                },
                // small but for the odd word (an edge just outside the path)
                1 => {
                    if r % 29 == 0 {
                        edges[(r >> 5) as usize % edges.len()]
                    } else {
                        r % h
                    }
                }
                2 => match r % 3 {
                    0 => r % p,
                    1 => p - 1 - (r >> 3) % 4,
                    _ => (r >> 7) % (1 << 32),
                },
                _ => 0,
            }
        };
        let kinds: Vec<u64> = (0..rows).map(|i| [0u64, 0, 1, 2, 0, 3, 0, 2][(i + si) % 8]).collect();
        let src: Vec<u64> = (0..rows * nn).map(|e| word(kinds[e / nn], &mut seed)).collect();
        let pads: Option<Vec<u64>> = q.map(|q| (0..rows * q).map(|e| if e % 3 == 0 { word(0, &mut seed) } else { word(2, &mut seed) }).collect());
        let rhos: Vec<Vec<Fp2>> = (0..k)
            .map(|g| {
                (0..rows)
                    .map(|i| {
                        let on = match g % 4 {
                            0 => true,
                            1 => (i / 8) % 3 == g % 3,
                            2 => a8_mix(&mut seed) % 5 == 0,
                            _ => g % 8 == 3 && i == rows / 2,
                        };
                        if !on {
                            return Fp2::ZERO;
                        }
                        let r = a8_mix(&mut seed);
                        match r % 6 {
                            0 => Fp2::new(Fp(p - 1), Fp(p - 2)),
                            1 => Fp2::new(Fp(1), Fp(0)),
                            2 => Fp2::new(Fp(0), Fp(p - 1)),
                            _ => Fp2::new(Fp(a8_mix(&mut seed) % p), Fp(a8_mix(&mut seed) % p)),
                        }
                    })
                    .collect()
            })
            .collect();
        let pads_ref = pads.as_ref().map(|v| (v.as_slice(), q.unwrap()));
        compared += a8_check_forms(&src, rows, n, nn, ir, &rhos, pads_ref, &[1, 3, 32, 64, 512, 4096], &format!("shape {si} ({rows} x {n}, nn {nn}, ir {ir}, k {k}, q {q:?})"));
    }
    // the small path's overflow edge: every lane at its largest sum
    for rows in [(1usize << 16) - 1, 1 << 16] {
        let n = 3;
        let src: Vec<u64> = (0..rows * n).map(|e| [h - 1, h - 1, p - h][e % 3]).collect();
        let rhos = vec![vec![Fp2::new(Fp(p - 2), Fp(0xFFFF_FFFE_FFFF_FFFE)); rows], (0..rows).map(|i| if i % 2 == 0 { Fp2::new(Fp(0xFFFF_FFFF), Fp(p - 2)) } else { Fp2::ZERO }).collect()];
        compared += a8_check_forms(&src, rows, n, n, 1, &rhos, None, &[1, 2, 3], &format!("the overflow edge at {rows} rows"));
    }
    eprintln!("A8-FOLD-EQUAL: {compared} fold forms equal the per-term fold, word for word");
}

/// one seeded W16R2 core proof's digest (as [`seeded_digest`]) under a store
/// fold form, with the folds' inputs captured; restores the form
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn a8_digest_under(sh: &Shape, blk: &BlockPublic, w: Witness, form: crate::gpu::MetalA8Form) -> (String, Vec<crate::gpu::MetalFoldCapture>) {
    let own = crate::gpu::metal_set_a8_fold_for_test(Some(form));
    crate::gpu::metal_fold_capture_for_test(true);
    let d = seeded_digest(sh, blk, w);
    let caps = crate::gpu::metal_fold_capture_for_test(false);
    crate::gpu::metal_set_a8_fold_for_test(own);
    (d, caps)
}

/// **[A8] the W16R2 rung's golden under every store fold form, and every fold
/// of it word for word.** The seeded rung proof on the device under the M11
/// forms, the row-sparse form and the small-word form (the default): every
/// digest is the CPU's, which is the golden. Every fold each proof made is captured and folded
/// again by every form at several chunk widths, against the per-term fold,
/// word for word. Toggles `HL_GPU` in-process, so it is ignored and run alone
/// by name (`HL_GPU_REQUIRED=1`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A8: toggles HL_GPU and the store fold's form in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn a8_w16r2_rung_golden_under_every_store_fold_form() {
    use crate::gpu::MetalA8Form as F;
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu = seeded_digest(&sh, &blk, copy(&w));
    assert!(cpu.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's digest moved");
    std::env::set_var("HL_GPU", "1");
    for form in [F::M11, F::Sparse, F::Small] {
        let before = crate::gpu::metal_sumcheck_stats().1;
        let (d, caps) = a8_digest_under(&sh, &blk, copy(&w), form);
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        assert_eq!(d, cpu, "the Metal W16R2 rung proof under the store fold form {form:?} differs from the CPU's");
        assert!(ran > 0.0, "no sumcheck round ran on the device");
        assert!(!caps.is_empty(), "no store fold was captured under {form:?}");
        let mut compared = 0;
        for (ci, c) in caps.iter().enumerate() {
            let pads = c.pads.as_ref().map(|(p, q)| (p.as_slice(), *q));
            assert_eq!(pads.is_some(), form != F::M11, "the fold under {form:?} took the pads: {}", pads.is_some());
            compared += a8_check_forms(&c.src, c.rows, c.n, c.nn, c.ir, &c.rhos, pads, &[32, 64, 256], &format!("rung fold {ci} under {form:?}"));
        }
        eprintln!(
            "A8-RUNG {} form {form:?}: digest {} (the golden); {} folds captured ({}); {compared} forms equal the per-term fold word for word",
            sh.name,
            &d[..8],
            caps.len(),
            caps.iter().map(|c| format!("{} rho x {} rows x {}{}", c.rhos.len(), c.rows, c.n, c.pads.as_ref().map(|(_, q)| format!(" + {q}")).unwrap_or_default())).collect::<Vec<_>>().join(", ")
        );
    }
    std::env::remove_var("HL_GPU");
}

/// **[A8, census and bench, ignored]** one W16R2 8B T128 block
/// (`HL_A8_PROFILE`, w16r2_ab's recipe) proved on the device under each store
/// fold form (the phase clock on; every digest equal), the inputs of its two
/// store folds captured; then for each fold: its shape, the coefficient
/// vectors' sparsity, how many of its words are small signed integers, and
/// every fold form timed in rayon pools of `HL_A8_BENCH_THREADS` (default 6
/// and 32) threads, `HL_A8_BENCH_REPS` (default 7) times, each checked against
/// the per-term fold word for word.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A8: heavy (one 8B T128 block on Metal), toggles HL_GPU; run alone by name with HL_PB_ORACLE=0"]
fn a8_store_fold_census_and_bench_on_the_8b_block() {
    use crate::gpu::MetalA8Form as F;
    use crate::gpu::MetalA8Seg as Seg;
    use crate::private_block::shape::NormCalibration;
    let name = std::env::var("HL_A8_PROFILE").unwrap_or_else(|_| "W16R2_8B_T128_H24".to_string());
    let threads: Vec<usize> = std::env::var("HL_A8_BENCH_THREADS").unwrap_or_else(|_| "6,32".to_string()).split(',').map(|t| t.trim().parse().expect("HL_A8_BENCH_THREADS")).collect();
    let reps: usize = std::env::var("HL_A8_BENCH_REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(7).max(1);
    let spec = shape::W16_PROFILES.iter().chain(shape::W16R2_PROFILES.iter()).find(|s| s.name == name).unwrap_or_else(|| panic!("{name}: not a W16 or W16R2 profile"));
    let cal = NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 100, cn_m: 100, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
    let original = Shape::accuracy_trained(spec.profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).unwrap();
    let (sh, data, public, ff) = super::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    let mut seed = 0usize;
    let input = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
        match super::witness::build_accuracy(&sh, &public, &ff, &data, &input) {
            Ok(_) => break input,
            Err(_) if seed < 6 => seed += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let lay = Layout::for_shape(&sh).unwrap();
    eprintln!("A8-CENSUS {} A rows {} H rows {} n {}", sh.name, lay.a_rows, lay.h_rows, lay.n());
    // the block on the device: a cold pass, then each form with the phase clock
    std::env::set_var("HL_GPU", "1");
    let prove_once = |form: F, capture: bool| -> (f64, String, Vec<(String, f64)>, Vec<crate::gpu::MetalFoldCapture>) {
        let w = super::witness::build_accuracy(&sh, &public, &ff, &data, &input).unwrap();
        let (ein, eout) = io_planes(&sh, &w);
        let ntt = NttTables::new(protocol::ntt_log_at(&sh));
        let mut rng = ZkRng::new(20261101, b"zk60 W16R2 core");
        let mut tr = header(&sh, &lay);
        let own = crate::gpu::metal_set_a8_fold_for_test(Some(form));
        crate::gpu::metal_fold_capture_for_test(capture);
        super::timing::force(Some(true));
        let mut ph = super::timing::Phases::start();
        let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
        let t = std::time::Instant::now();
        let core = protocol::prove_core(&sh, &lay, &blk, w, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick).expect("the A8 core proof");
        let s = t.elapsed().as_secs_f64();
        super::timing::force(None);
        let caps = crate::gpu::metal_fold_capture_for_test(false);
        crate::gpu::metal_set_a8_fold_for_test(own);
        let text = format!("{:?}|{:?}|{:?}|{:?}|{:?}|{:?}", core.a_root, core.h_root, core.slots, core.a_open, core.h_open, tr.state());
        (s, blake3::hash(text.as_bytes()).to_hex().to_string(), ph.rows_for_test(), caps)
    };
    let (s, d0, _, _) = prove_once(F::M11, false);
    eprintln!("A8-CENSUS cold pass (M11 forms) prove core {s:.3} s digest {}", &d0[..16]);
    let mut caps = Vec::new();
    for (label, form) in [("m11", F::M11), ("sparse", F::Sparse), ("small", F::Small), ("m11", F::M11), ("sparse", F::Sparse), ("small", F::Small)] {
        let (s, d, rows, c) = prove_once(form, caps.is_empty() && form == F::Sparse);
        assert_eq!(d, d0, "the 8B block's proof under {label} differs");
        if !c.is_empty() {
            caps = c;
        }
        let open: Vec<String> = rows.iter().filter(|(l, _)| l.contains("open")).map(|(l, v)| format!("{l} {:.2} ms", v * 1e3)).collect();
        eprintln!("A8-CENSUS prove core [{label}] {s:.3} s (digest equal) | {}", open.join(" | "));
    }
    assert!(!caps.is_empty(), "no store fold was captured");
    eprintln!("A8-CENSUS {} store folds captured: {}", caps.len(), caps.iter().map(|c| format!("{} rho x {} rows", c.rhos.len(), c.rows)).collect::<Vec<_>>().join(", "));
    let p = crate::field::P;
    let half = 1u64 << 15;
    for (fi, c) in caps.iter().enumerate() {
        let (rows, n, k) = (c.rows, c.n, c.rhos.len());
        let (pw, q) = c.pads.as_ref().map(|(p, q)| (p.as_slice(), *q)).expect("the captured fold took the pads");
        // the coefficient vectors' sparsity
        let nnz: Vec<usize> = c.rhos.iter().map(|r| r[..rows].iter().filter(|x| !x.is_zero()).count()).collect();
        let per_row: Vec<usize> = (0..rows).map(|i| c.rhos.iter().filter(|r| !r[i].is_zero()).count()).collect();
        let total: usize = nnz.iter().sum();
        // the words: whole rows and 32-column chunks of small signed integers
        let small = |v: u64| v < half || v >= p - half;
        let small32 = |v: u64| v < (1 << 31) || v >= p - (1 << 31);
        let row_small = (0..rows).filter(|&i| c.src[i * n..(i + 1) * n].iter().all(|&v| small(v))).count();
        let row_small32 = (0..rows).filter(|&i| c.src[i * n..(i + 1) * n].iter().all(|&v| small32(v))).count();
        let chunk_small: Vec<usize> = (0..rows).map(|i| c.src[i * n..(i + 1) * n].chunks(32).filter(|ch| ch.iter().all(|&v| small(v))).count()).collect();
        let upd_small: usize = (0..rows).map(|i| per_row[i] * chunk_small[i]).sum();
        let upd_all: usize = total * n.div_ceil(32);
        let words_small = c.src.iter().filter(|&&v| small(v)).count();
        eprintln!(
            "A8-CENSUS fold {fi}: {k} rho x {rows} rows x ({n} + {q}) cols | nonzero coefficients {total} ({:.2} rows' worth; per vector {:?}) | per row max {}, rows with none {} | small16 rows {row_small} of {rows}, small32 rows {row_small32}; small16 words {:.1}%; small16 32-column chunks, weighted by coefficients, {:.1}% of the updates",
            total as f64 / rows as f64,
            nnz,
            per_row.iter().max().unwrap(),
            per_row.iter().filter(|&&x| x == 0).count(),
            100.0 * words_small as f64 / c.src.len() as f64,
            100.0 * upd_small as f64 / upd_all.max(1) as f64
        );
        let want = a8_reference(&c.src, rows, n, n, 1, &c.rhos, Some((pw, q)));
        // the forms: before A8 (the M11 message fold, then the pads per-term on
        // one chunk, appended), and the A8 forms over both segments; `true`
        // compares the whole vectors, `false` the message part
        type Run<'a> = Box<dyn Fn() -> Vec<Vec<Fp2>> + Sync + 'a>;
        let mut forms: Vec<(String, bool, Run)> = Vec::new();
        forms.push((
            "m11 + pads per-term (before A8)".into(),
            true,
            Box::new(|| {
                let mut m = crate::gpu::metal_fold_rows_host_m11_for_test(&c.src, rows, n, n, 1, &c.rhos);
                let pf = crate::gpu::metal_fold_rows_host_for_test(pw, rows, q, q, 1, &c.rhos);
                for (a, b) in m.iter_mut().zip(pf) {
                    a.extend(b);
                }
                m
            }),
        ));
        forms.push(("  of which the m11 message fold".into(), false, Box::new(|| crate::gpu::metal_fold_rows_host_m11_for_test(&c.src, rows, n, n, 1, &c.rhos))));
        let widths: Vec<usize> = std::env::var("HL_A8_BENCH_W").unwrap_or_else(|_| "128,256,512,1024".to_string()).split(',').map(|t| t.trim().parse().expect("HL_A8_BENCH_W")).collect();
        let pfs: Vec<usize> = std::env::var("HL_A8_BENCH_PF").unwrap_or_else(|_| "0,1,2".to_string()).split(',').map(|t| t.trim().parse().expect("HL_A8_BENCH_PF")).collect();
        for small in [false, true] {
            for &w in &widths {
                for &pf in &pfs {
                    for neon in if small { vec![false, true] } else { vec![false] } {
                        let segs = [Seg { src: &c.src, n, nn: n, ir: 1 }, Seg { src: pw, n: q, nn: q, ir: 1 }];
                        let opts = crate::gpu::MetalA8Opts { w, small, pf, neon };
                        forms.push((format!("a8 {} w {w} pf {pf}{}", if small { "small" } else { "sparse" }, if neon { " neon" } else { "" }), true, Box::new(move || crate::gpu::metal_fold_segments_a8_opts(&segs, rows, &c.rhos, opts))));
                    }
                }
            }
        }
        // six at once, each in its own pool of six threads (six forks folding together)
        let six: Vec<rayon::ThreadPool> = (0..6).map(|_| rayon::ThreadPoolBuilder::new().num_threads(6).build().expect("a rayon pool")).collect();
        for (label, _, f) in &forms {
            let mut ms = Vec::with_capacity(reps);
            for _ in 0..reps {
                let s = std::time::Instant::now();
                std::thread::scope(|sc| {
                    for p in &six {
                        sc.spawn(move || p.install(f).len());
                    }
                });
                ms.push(s.elapsed().as_secs_f64() * 1e3);
            }
            ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
            eprintln!("A8-BENCH fold {fi} ({k} rho x {rows} rows) six x 6: {label:<46} min {:>7.2} ms  median {:>7.2} ms  (six folds at once)", ms[0], ms[ms.len() / 2]);
        }
        // the pads alone, per-term: one chunk, so one thread whatever the pool
        let pads_alone = || crate::gpu::metal_fold_rows_host_for_test(pw, rows, q, q, 1, &c.rhos);
        for &t in &threads {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(t).build().expect("a rayon pool");
            let mut ms_p = Vec::new();
            for _ in 0..reps {
                let s = std::time::Instant::now();
                let got = pool.install(pads_alone);
                ms_p.push(s.elapsed().as_secs_f64() * 1e3);
                assert!(got.iter().zip(want.iter()).all(|(a, b)| a[..] == b[n..]), "fold {fi}: the per-term pad fold differs");
            }
            ms_p.sort_by(|a, b| a.partial_cmp(b).unwrap());
            eprintln!("A8-BENCH fold {fi} ({k} rho x {rows} rows) pool {t:>2}: {:<46} min {:>7.2} ms  median {:>7.2} ms  (equal: yes)", "  of which the pads per-term (one chunk)", ms_p[0], ms_p[ms_p.len() / 2]);
            for (label, whole, f) in &forms {
                let mut ms = Vec::with_capacity(reps);
                for _ in 0..reps {
                    let s = std::time::Instant::now();
                    let got = pool.install(f);
                    ms.push(s.elapsed().as_secs_f64() * 1e3);
                    if *whole {
                        assert!(got == want, "fold {fi}: {label} differs from the per-term fold");
                    } else {
                        assert!(got.len() == want.len() && got.iter().zip(want.iter()).all(|(a, b)| a[..] == b[..n]), "fold {fi}: {label} differs from the per-term fold");
                    }
                }
                ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
                eprintln!("A8-BENCH fold {fi} ({k} rho x {rows} rows) pool {t:>2}: {label:<46} min {:>7.2} ms  median {:>7.2} ms  (equal: yes)", ms[0], ms[ms.len() / 2]);
            }
        }
    }
    std::env::remove_var("HL_GPU");
}

// ------------------------------------------------------------ [A14] the forks' remaining host work

/// [A14] the six settings of A14's three forms: (label, the generator's XOF,
/// a long absorb in parallel, the lazy sums). `a14old` is the tree before A14,
/// `a14new` every form on; the default is `lazy1 only` (the parallel absorb and
/// the lane XOF are opt-in), and `xof8+lazy1` is the default A14 proposed.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
const A14_SETTINGS: [(&str, zkp_core::rng::XofForm, bool, bool); 6] = [
    ("a14old", zkp_core::rng::XofForm::Blake3, false, false),
    ("xof8 only", zkp_core::rng::XofForm::Lanes8, false, false),
    ("trpar only", zkp_core::rng::XofForm::Blake3, true, false),
    ("lazy1 only", zkp_core::rng::XofForm::Blake3, false, true),
    ("a14new", zkp_core::rng::XofForm::Lanes8, true, true),
    ("xof8+lazy1", zkp_core::rng::XofForm::Lanes8, false, true),
];

/// [A14] put one setting in force for the process, or (`None`) the environment's
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
fn a14_set(s: Option<(zkp_core::rng::XofForm, bool, bool)>) {
    zkp_core::rng::set_xof_form(s.map(|s| s.0));
    crate::transcript::set_absorb_parallel(s.map(|s| s.1));
    super::argument::set_lazy_for_test(s.map(|s| s.2));
}

/// **[A14] the W16R2 rung's golden under every setting of A14's forms.** The
/// seeded rung proof on the CPU under the tree before A14, every form on and
/// the A14 default, then on the device under all six settings (each form
/// alone, all off, all on, the default): every digest is the CPU's, which is
/// the golden `96e4f0b6`.
/// Toggles `HL_GPU` and the forms in-process, so it is ignored and run alone
/// by name (`HL_GPU_REQUIRED=1`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A14: toggles HL_GPU and the A14 forms in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn a14_w16r2_rung_golden_under_every_a14_setting() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let mut cpu: Option<String> = None;
    for (label, x, p, l) in [A14_SETTINGS[0], A14_SETTINGS[4], A14_SETTINGS[5]] {
        a14_set(Some((x, p, l)));
        let d = seeded_digest(&sh, &blk, copy(&w));
        a14_set(None);
        assert!(d.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's CPU digest under {label} moved: {}", &d[..8]);
        eprintln!("A14-RUNG {} CPU [{label}]: digest {} (the golden)", sh.name, &d[..8]);
        cpu.get_or_insert(d);
    }
    let cpu = cpu.unwrap();
    std::env::set_var("HL_GPU", "1");
    for (label, x, p, l) in A14_SETTINGS {
        let before = crate::gpu::metal_sumcheck_stats().1;
        a14_set(Some((x, p, l)));
        let d = seeded_digest(&sh, &blk, copy(&w));
        a14_set(None);
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        assert_eq!(d, cpu, "the Metal W16R2 rung proof under {label} differs from the CPU's");
        assert!(ran > 0.0, "no sumcheck round ran on the device under {label}");
        eprintln!("A14-RUNG {} Metal [{label}]: digest {} (the golden)", sh.name, &d[..8]);
    }
    std::env::remove_var("HL_GPU");
}

/// **[A14, ignored] one W16R2 8B T128 block's core proof under every setting
/// of A14's forms** (the 8B block's digest unchanged): a8's census recipe (the
/// trained calibration, a seeded generator, the tagged header), proved on the
/// device under each of the six settings, the digest of the whole core proof
/// and the transcript's final state equal in every one. At 8B every A14 form
/// is on the path: `fill_fp`'s parallel chunks, the openings' long absorbs and
/// the matmul planes' accumulating tables. Heavy; run alone by name with
/// `HL_PB_ORACLE=0`.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A14: heavy (one 8B T128 block on Metal, thirteen times), toggles HL_GPU; run alone by name with HL_PB_ORACLE=0"]
fn a14_the_8b_block_proves_the_same_under_every_a14_setting() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    use crate::private_block::shape::NormCalibration;
    let spec = shape::W16R2_PROFILES.iter().find(|s| s.name == "W16R2_8B_T128_H24").expect("the W16R2 8B profile");
    let cal = NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 100, cn_m: 100, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
    let original = Shape::accuracy_trained(spec.profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).unwrap();
    let (sh, data, public, ff) = super::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    let mut seed = 0usize;
    let input = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
        match super::witness::build_accuracy(&sh, &public, &ff, &data, &input) {
            Ok(_) => break input,
            Err(_) if seed < 6 => seed += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let lay = Layout::for_shape(&sh).unwrap();
    std::env::set_var("HL_GPU", "1");
    let prove_once = |s: (zkp_core::rng::XofForm, bool, bool)| -> (f64, String) {
        let w = super::witness::build_accuracy(&sh, &public, &ff, &data, &input).unwrap();
        let (ein, eout) = io_planes(&sh, &w);
        let ntt = NttTables::new(protocol::ntt_log_at(&sh));
        let mut rng = ZkRng::new(20261105, b"zk60 A14 core");
        let mut tr = header(&sh, &lay);
        let mut ph = super::timing::Phases::start();
        let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
        a14_set(Some(s));
        let t = std::time::Instant::now();
        let core = protocol::prove_core(&sh, &lay, &blk, w, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick).expect("the A14 core proof");
        let secs = t.elapsed().as_secs_f64();
        a14_set(None);
        let text = format!(
            "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
            core.a_root, core.h_root, core.mask_root, core.slots, core.mask_open, core.a_open, core.h_open, core.io_claims, core.order, core.lookups, tr.state()
        );
        (secs, blake3::hash(text.as_bytes()).to_hex().to_string())
    };
    let (s0, d0) = prove_once((A14_SETTINGS[0].1, A14_SETTINGS[0].2, A14_SETTINGS[0].3));
    eprintln!("A14-8B cold pass [a14old] prove core {s0:.3} s, digest {}", &d0[..16]);
    for (label, x, p, l) in A14_SETTINGS.iter().chain(A14_SETTINGS.iter()) {
        let (s, d) = prove_once((*x, *p, *l));
        assert_eq!(d, d0, "the 8B block's core proof under {label} differs");
        eprintln!("A14-8B prove core [{label}] {s:.3} s, digest {} (equal)", &d[..16]);
    }
    std::env::remove_var("HL_GPU");
}

// ---- [A15] the sealing pool: every witness plane, in every pool (efficiency plan A15) ----

/// [A15] where one witness of a chain is built: on the calling thread (the global
/// pool), inside a rayon pool, or in the trained stack's sealing pool
#[derive(Clone, Copy)]
enum A15At<'p> {
    Caller,
    Pool(&'p rayon::ThreadPool),
    Seal(&'p super::trained_block::SealPool),
}

/// [A15] a chain of up to `l` witnesses at `sh` from `x0` through the trained stack's
/// builder (`witness::build_for_block`, what `seal_and_record` and the stack source's
/// rebuild call), each built at `at`; block k + 1's input is block k's output, and a
/// refusal ends the chain (it is compared too)
fn a15_chain(at: A15At, sh: &Shape, blk: &BlockPublic, x0: &[i16], l: usize) -> Vec<Result<Witness, String>> {
    let mut out = Vec::with_capacity(l);
    let mut x = x0.to_vec();
    for _ in 0..l {
        let f = || super::witness::build_for_block(sh, blk, &x);
        let r = match at {
            A15At::Caller => f(),
            A15At::Pool(p) => p.install(f),
            A15At::Seal(s) => s.run(f),
        };
        let next = r.as_ref().ok().and_then(|w| w.output().ok()).map(|o| unpad(sh, &o));
        out.push(r);
        match next {
            Some(n) => x = n,
            None => break,
        }
    }
    out
}

/// [A15] one witness's digest: its output plane index, then every plane's length and words
fn a15_witness_digest(w: &Witness) -> String {
    let mut h = blake3::Hasher::new();
    h.update(&(w.output_plane as u64).to_le_bytes());
    let mut buf: Vec<u8> = Vec::with_capacity(1 << 16);
    for p in &w.planes {
        h.update(&(p.len() as u64).to_le_bytes());
        for c in p.chunks(1 << 13) {
            buf.clear();
            for v in c {
                buf.extend_from_slice(&v.to_le_bytes());
            }
            h.update(&buf);
        }
    }
    h.finalize().to_hex().to_string()
}

/// [A15] a chain as comparable text: per block, the digest of every plane or the refusal
fn a15_chain_digests(c: &[Result<Witness, String>]) -> Vec<Result<String, String>> {
    c.iter().map(|r| r.as_ref().map(a15_witness_digest).map_err(|e| e.clone())).collect()
}

/// [A15] the places to build at: the calling thread, rayon pools of 1, 4, 8 and 16
/// threads, and the trained stack's sealing pool set to 0 (the global pool), 1, 4, 8, 16
/// threads and its default rule; each with its label. `f` builds one chain at each.
fn a15_every_place(mut f: impl FnMut(&str, A15At)) {
    use super::trained_block::{set_seal_pool_auto_for_test, set_seal_pool_for_test, SealPool};
    f("the calling thread (global pool)", A15At::Caller);
    for t in [1usize, 4, 8, 16] {
        let p = rayon::ThreadPoolBuilder::new().num_threads(t).build().expect("a rayon pool");
        f(&format!("a rayon pool of {t}"), A15At::Pool(&p));
    }
    for t in [Some(0usize), Some(1), Some(4), Some(8), Some(16), None] {
        match t {
            Some(t) => set_seal_pool_for_test(Some(t)),
            None => set_seal_pool_auto_for_test(),
        }
        let sp = SealPool::get().expect("the sealing pool");
        set_seal_pool_for_test(None);
        if let Some(t) = t {
            assert_eq!(sp.threads(), t, "HL_SEAL_POOL's test override {t} gave a pool of {}", sp.threads());
        }
        f(&format!("the sealing pool, setting {t:?} ({} threads)", sp.threads()), A15At::Seal(&sp));
    }
}

/// **[A15] the sealing pool's size rule, and the pool a witness is built in changes no
/// word (CPU).** The default is a quarter of the logical CPUs, at least 1 and at most 8
/// (8 on the 32-core M3 Ultra); `0` is the global pool. At the W16R2 rung, a chain of
/// three witnesses through the trained stack's builder is built on the calling thread,
/// in rayon pools of 1, 4, 8 and 16 threads, and in the sealing pool at 0, 1, 4, 8, 16
/// threads and the default: every plane of every witness (or the refusal that ends the
/// chain) is the same everywhere, and the first witness is `rung_case`'s.
#[test]
fn a15_the_seal_pool_rule_and_the_rung_witness_planes_in_every_pool() {
    use super::trained_block::default_seal_pool_threads_for_test as rule;
    assert_eq!((rule(1), rule(4), rule(8), rule(16), rule(32), rule(64), rule(128)), (1, 1, 2, 4, 8, 8, 8));
    let (sh, blk, w0) = rung_case(shape::W16R2_RUNG_H24);
    let x0: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11) % 201) as i16 - 100).collect();
    let base = a15_chain(A15At::Caller, &sh, &blk, &x0, 3);
    match &base[0] {
        Ok(w) => assert!(w.planes == w0.planes && w.output_plane == w0.output_plane, "the trained builder's first witness is not rung_case's"),
        Err(e) => panic!("the rung's first witness refused: {e}"),
    }
    let want = a15_chain_digests(&base);
    let ok = want.iter().filter(|d| d.is_ok()).count();
    a15_every_place(|label, at| {
        let got = a15_chain(at, &sh, &blk, &x0, 3);
        assert_eq!(got.len(), base.len(), "{label}: the chain's length moved");
        for (k, (g, b)) in got.iter().zip(&base).enumerate() {
            match (g, b) {
                (Ok(g), Ok(b)) => assert!(g.planes == b.planes && g.output_plane == b.output_plane, "{label}: a plane of witness {k} differs"),
                (Err(g), Err(b)) => assert_eq!(g, b, "{label}: block {k}'s refusal differs"),
                _ => panic!("{label}: block {k} built in one place and refused in the other"),
            }
        }
        eprintln!("A15-RUNG {} {label}: {ok} witnesses ({} blocks), every plane equal", sh.name, got.len());
    });
}

/// **[A15, ignored] the same at the W16R2 8B T128 block, CPU and device products.**
/// A14's 8B recipe (`range16_tests::case`, the first admissible synthetic input), a
/// chain of three witnesses through the trained stack's builder, built at every place
/// of [`a15_every_place`] with `HL_GPU` unset (CPU products) and with `HL_GPU=1` (the A4
/// device products): one digest of every plane of every witness, equal everywhere.
/// Heavy; toggles `HL_GPU`; run alone by name (`HL_GPU_REQUIRED=1`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A15: heavy (a three-block W16R2 8B T128 chain built 22 times), toggles HL_GPU; run alone by name, HL_GPU_REQUIRED=1"]
fn a15_the_8b_witness_planes_in_every_sealing_pool() {
    use crate::private_block::shape::NormCalibration;
    let spec = shape::W16R2_PROFILES.iter().find(|s| s.name == "W16R2_8B_T128_H24").expect("the W16R2 8B profile");
    let cal = NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 100, cn_m: 100, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
    let original = Shape::accuracy_trained(spec.profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).unwrap();
    let (sh, data, public, ff) = super::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    std::env::remove_var("HL_GPU");
    let mut seed = 0usize;
    let x0 = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
        match super::witness::build_accuracy(&sh, &public, &ff, &data, &input) {
            Ok(_) => break input,
            Err(_) if seed < 6 => seed += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let want = a15_chain_digests(&a15_chain(A15At::Caller, &sh, &blk, &x0, 3));
    assert!(want.iter().all(|d| d.is_ok()), "the 8B chain refused: {want:?}");
    for gpu in [false, true] {
        if gpu {
            std::env::set_var("HL_GPU", "1");
        } else {
            std::env::remove_var("HL_GPU");
        }
        a15_every_place(|label, at| {
            let made = crate::gpu::witness_product_stats().0;
            let t = std::time::Instant::now();
            let got = a15_chain_digests(&a15_chain(at, &sh, &blk, &x0, 3));
            let secs = t.elapsed().as_secs_f64();
            let on_device = crate::gpu::witness_product_stats().0 - made;
            assert_eq!(got, want, "{label} ({}): a plane of the 8B chain's witnesses differs", if gpu { "device products" } else { "CPU products" });
            assert!(!gpu || on_device > 0, "{label}: no product ran on the device");
            eprintln!("A15-8B {} {label} [{}]: 3 witnesses in {secs:.2} s, {on_device} device products, every plane equal (digests {:?})", sh.name, if gpu { "device products" } else { "CPU products" }, got.iter().map(|d| d.as_ref().map(|s| s[..8].to_string()).unwrap_or_default()).collect::<Vec<_>>());
        });
    }
    std::env::remove_var("HL_GPU");
}

// ---- [A17] the forks' host work: the looked columns and the checked record (efficiency plan A17) ----

/// [A17] the four settings of A17's two forms: (label, the one-term looked
/// columns read from their planes, the preflight's record standing in for the
/// re-check). `a17old` is the code before A17.
const A17_SETTINGS: [(&str, bool, bool); 4] = [("a17old", false, false), ("looked1 only", true, false), ("checked1 only", false, true), ("a17new", true, true)];

/// [A17] [`seeded_digest`]'s recipe exactly, through `prove_core_with` as a D55
/// fork calls it: with the preflight's record of this block at this shape
fn a17_seeded_digest(sh: &Shape, blk: &BlockPublic, w: Witness) -> String {
    let lay = Layout::for_shape(sh).unwrap();
    let (ein, eout) = io_planes(sh, &w);
    let ntt = NttTables::new(protocol::ntt_log_at(sh));
    let mut rng = ZkRng::new(20261031, b"zk60 metal m4 accuracy");
    let mut tr = Transcript::new(b"zk60 metal m4 accuracy");
    tr.absorb(b"profile", sh.profile.as_bytes());
    tr.absorb(b"schedule", &lay.schedule_digest());
    let mut ph = super::timing::Phases::start();
    let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
    let record = protocol::CheckedPublic::check(blk, sh).expect("the block passes its public checks");
    let hints = protocol::CoreHints { checked: Some(&record), ..Default::default() };
    let core = protocol::prove_core_with(sh, &lay, blk, w, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick, hints).expect("the seeded A17 core proof");
    let text = format!(
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        core.a_root, core.h_root, core.mask_root, core.slots, core.mask_open, core.a_open, core.h_open, core.io_claims, core.order, core.lookups, tr.state()
    );
    blake3::hash(text.as_bytes()).to_hex().to_string()
}

/// [A17] one setting's two proofs of a block: through `prove_core` (no record)
/// and through `prove_core_with` beside the block's own record
fn a17_two(sh: &Shape, blk: &BlockPublic, w: &Witness, s: (bool, bool)) -> [String; 2] {
    protocol::set_a17_for_test(Some(s.0), Some(s.1));
    let plain = seeded_digest(sh, blk, copy(w));
    let with = a17_seeded_digest(sh, blk, copy(w));
    protocol::set_a17_for_test(None, None);
    [plain, with]
}

/// **[A17] the rung digests under A17's forms** (CPU, in the suite). The W16R2
/// rung (a W16 profile: the views) and the R13 rung (not W16: the looked
/// columns built as before whatever the switch): the code before A17
/// (`prove_core`, both forms off), then both forms on, through `prove_core` and
/// through `prove_core_with` beside the block's record: every digest is the
/// code before A17's, and the W16R2 rung's is the golden `96e4f0b6`. (Every
/// setting, on the CPU and the device: the ignored test below.)
#[test]
fn a17_the_rung_digests_under_a17_forms() {
    for profile in [shape::W16R2_RUNG_H24, shape::R13_RUNG_H24] {
        let (sh, blk, w) = rung_case(profile);
        protocol::set_a17_for_test(Some(false), Some(false));
        let want = seeded_digest(&sh, &blk, copy(&w));
        protocol::set_a17_for_test(None, None);
        if profile == shape::W16R2_RUNG_H24 {
            assert!(want.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's digest before A17 is not the golden: {}", &want[..8]);
        }
        for (label, l, c) in [A17_SETTINGS[0], A17_SETTINGS[3]] {
            let ds = a17_two(&sh, &blk, &w, (l, c));
            for (what, d) in ["prove_core", "prove_core_with and the record"].iter().zip(&ds) {
                assert_eq!(d, &want, "{} [{label}] through {what}: the digest moved", sh.name);
            }
            eprintln!("A17-RUNG {} CPU [{label}]: digest {} through prove_core and through prove_core_with beside the record (the code before A17's)", sh.name, &want[..8]);
        }
    }
}

/// **[A17] a preflight record covers only its own block object at its own
/// shape, and a modified block is still refused** (CPU, in the suite). At the
/// W16R2 rung: a record covers its block at its shape, not a copy of the block
/// and not another shape; no record can be made for a block that fails; and a
/// MODIFIED block (its accuracy data dropped; one weight at `i8::MIN`) handed to
/// `prove_core_with` beside the honest block's record is refused by CS-1 /
/// CS-4's own words, with the record switched on and off. (The same through the
/// fork run, with a block source that changes its answer:
/// `run_fork_tests::a17_a_fork_refuses_a_block_its_preflight_did_not_check`.)
#[test]
fn a17_a_record_covers_only_its_own_block_and_a_modified_block_is_refused() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    let lay = Layout::for_shape(&sh).unwrap();
    let record = protocol::CheckedPublic::check(&blk, &sh).expect("the honest rung block passes");
    assert!(record.covers(&blk, &sh), "a record does not cover its own block");
    let twin = blk.clone();
    assert!(!record.covers(&twin, &sh), "a record covers a copy of its block (another object)");
    let other = built(shape::W16_RUNG_H24);
    assert!(other != sh && !record.covers(&blk, &other), "a record covers its block at another shape");
    let bare = BlockPublic::new(blk.attention().clone(), blk.feed_forward().clone());
    let mut signed = blk.clone();
    signed.feed_forward.wd_t[0] = i8::MIN;
    for (what, bad) in [("without its accuracy data", &bare), ("with one weight at i8::MIN", &signed)] {
        let want = bad.check_for_shape(&sh).expect_err("the modified block fails CS-1 / CS-4");
        assert!(protocol::CheckedPublic::check(bad, &sh).is_err(), "a record was made for a block {what}");
        assert!(!record.covers(bad, &sh));
        for checked in [true, false] {
            protocol::set_a17_for_test(None, Some(checked));
            let (ein, eout) = io_planes(&sh, &w);
            let ntt = NttTables::new(protocol::ntt_log_at(&sh));
            let mut rng = ZkRng::new(20261031, b"zk60 metal m4 accuracy");
            let mut tr = header(&sh, &lay);
            let mut ph = super::timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let hints = protocol::CoreHints { checked: Some(&record), ..Default::default() };
            let got = protocol::prove_core_with(&sh, &lay, bad, copy(&w), [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick, hints);
            protocol::set_a17_for_test(None, None);
            let e = got.err().unwrap_or_else(|| panic!("A BLOCK {what} PROVED BESIDE THE HONEST BLOCK'S RECORD (record form {checked})"));
            assert_eq!(e, want, "the block {what}: the refusal is not CS-1 / CS-4's own (record form {checked})");
        }
        eprintln!("A17-RECORD {}: the block {what} is refused beside the honest block's record: {}", sh.name, want.chars().take(120).collect::<String>());
    }
}

/// **[A17] the W16R2 rung's golden under every setting of A17's forms, on the
/// CPU and on the device**, each through `prove_core` and through
/// `prove_core_with` beside the block's record. Toggles `HL_GPU` and the forms
/// in-process, so it is ignored and run alone by name (`HL_GPU_REQUIRED=1`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A17: toggles HL_GPU and the A17 forms in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn a17_w16r2_rung_golden_under_every_a17_setting() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    for gpu in [false, true] {
        if gpu {
            std::env::set_var("HL_GPU", "1");
        } else {
            std::env::remove_var("HL_GPU");
        }
        for (label, l, c) in A17_SETTINGS {
            let before = crate::gpu::metal_sumcheck_stats().1;
            let ds = a17_two(&sh, &blk, &w, (l, c));
            let ran = crate::gpu::metal_sumcheck_stats().1 - before;
            for (what, d) in ["prove_core", "prove_core_with and the record"].iter().zip(&ds) {
                assert!(d.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung under {label} through {what} ({}): digest {}", if gpu { "Metal" } else { "CPU" }, &d[..8]);
            }
            assert!(!gpu || ran > 0.0, "no sumcheck round ran on the device under {label}");
            eprintln!("A17-RUNG {} {} [{label}]: digest {} through prove_core and through prove_core_with beside the record (the golden)", sh.name, if gpu { "Metal" } else { "CPU" }, &ds[0][..8]);
        }
    }
    std::env::remove_var("HL_GPU");
}

/// **[A17, ignored] one W16R2 8B T128 block's core proof under every setting
/// of A17's forms**: A14's 8B recipe (the trained calibration, a seeded
/// generator) on the device, first through `prove_core` with both forms off
/// (the code before A17), then under each of the four settings through
/// `prove_core` and through `prove_core_with` beside the block's record, each
/// setting twice: one digest of the whole core proof and the transcript's
/// final state in all 17. Heavy; run alone by name with `HL_PB_ORACLE=0`.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A17: heavy (one 8B T128 block on Metal, 17 times), toggles HL_GPU; run alone by name with HL_PB_ORACLE=0"]
fn a17_the_8b_block_proves_the_same_under_every_a17_setting() {
    use crate::private_block::shape::NormCalibration;
    let spec = shape::W16R2_PROFILES.iter().find(|s| s.name == "W16R2_8B_T128_H24").expect("the W16R2 8B profile");
    let cal = NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 100, cn_m: 100, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
    let original = Shape::accuracy_trained(spec.profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).unwrap();
    let (sh, data, public, ff) = super::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    let mut seed = 0usize;
    let input = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
        match super::witness::build_accuracy(&sh, &public, &ff, &data, &input) {
            Ok(_) => break input,
            Err(_) if seed < 6 => seed += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let w = super::witness::build_accuracy(&sh, &public, &ff, &data, &input).unwrap();
    std::env::set_var("HL_GPU", "1");
    protocol::set_a17_for_test(Some(false), Some(false));
    let t = std::time::Instant::now();
    let want = seeded_digest(&sh, &blk, copy(&w));
    protocol::set_a17_for_test(None, None);
    eprintln!("A17-8B [a17old through prove_core] {:.3} s (cold), digest {}", t.elapsed().as_secs_f64(), &want[..16]);
    for (label, l, c) in A17_SETTINGS.iter().chain(A17_SETTINGS.iter()) {
        let t = std::time::Instant::now();
        let ds = a17_two(&sh, &blk, &w, (*l, *c));
        for (what, d) in ["prove_core", "prove_core_with and the record"].iter().zip(&ds) {
            assert_eq!(d, &want, "the 8B block's core proof under {label} through {what} differs");
        }
        eprintln!("A17-8B [{label}] two proofs in {:.3} s, digest {} each (equal)", t.elapsed().as_secs_f64(), &ds[0][..16]);
    }
    std::env::remove_var("HL_GPU");
}

// ---- [A16] the builder's serial remainder: every form, every plane (efficiency plan A16) ----

/// [A16] the form sets compared with the builder before A16 (no form): each form alone,
/// every form but one, all of them and the default
fn a16_form_sets() -> Vec<(String, u32)> {
    use super::witness::{A16_ALL, A16_CACHE, A16_DEFAULT, A16_KERNELS, A16_LOOPS, A16_NORM, A16_ONCE, A16_OVERLAP, A16_QUANT};
    let forms = [("cache", A16_CACHE), ("quant", A16_QUANT), ("norm", A16_NORM), ("loops", A16_LOOPS), ("once", A16_ONCE), ("overlap", A16_OVERLAP), ("kernels", A16_KERNELS)];
    let mut v: Vec<(String, u32)> = forms.iter().map(|(n, f)| (n.to_string(), *f)).collect();
    v.extend(forms.iter().map(|(n, f)| (format!("all but {n}"), A16_ALL & !f)));
    v.push(("all".into(), A16_ALL));
    v.push(("the default".into(), A16_DEFAULT));
    v
}

/// [A16] inputs at `sh`: the D55 recipe's synthetic four (admissible at most profiles)
/// and, with `extra`, wider ramps, the two extreme constants and their alternation
/// (which refuse at various sites of the builder)
fn a16_inputs(sh: &Shape, extra: bool) -> Vec<Vec<i16>> {
    let n = sh.tokens * sh.width;
    let mut v: Vec<Vec<i16>> = (0..4usize).map(|s| (0..n).map(|i| ((i * 37 + 11 + s) % (41 + 20 * (s % 3))) as i16 - 20).collect()).collect();
    if extra {
        for m in [201i64, 2001, 20001, 65535] {
            v.push((0..n).map(|i| (((i as i64) * 7919 + 13) % m - m / 2) as i16).collect());
        }
        v.push(vec![32767; n]);
        v.push(vec![-32768; n]);
        v.push((0..n).map(|i| if i % 2 == 0 { 32767 } else { -32768 }).collect());
    }
    v
}

/// [A16] two builds are the same: every plane and the output plane, or the same refusal
fn a16_same(a: &Result<Witness, String>, b: &Result<Witness, String>, what: &str) {
    match (a, b) {
        (Ok(a), Ok(b)) => {
            assert_eq!(a.planes.len(), b.planes.len(), "{what}: plane count");
            for (k, (pa, pb)) in a.planes.iter().zip(&b.planes).enumerate() {
                assert!(pa == pb, "{what}: plane {k} differs");
            }
            assert_eq!(a.output_plane, b.output_plane, "{what}: output plane");
        }
        (Err(a), Err(b)) => assert_eq!(a, b, "{what}: the refusals differ"),
        (a, b) => panic!("{what}: {:?} against {:?}", a.as_ref().err(), b.as_ref().err()),
    }
}

/// [A16] an outcome's name for the record: `ok` or the refusal's site
fn a16_outcome(r: &Result<Witness, String>) -> String {
    match r {
        Ok(_) => "ok".into(),
        Err(e) => e.rsplit(": ").next().unwrap_or(e).to_string(),
    }
}

/// [A16] `range16_tests::case` at `profile` with its norm calibration changed by `edit`
/// (`None` where the shape or its public data cannot be built at that calibration): the
/// same tame public block, so that a build refuses at the site the change pushes past its
/// class (a small shift: the requantizations; a large multiplier: the norms and residuals)
fn a16_variant(profile: &'static str, edit: &dyn Fn(&mut shape::NormCalibration)) -> Option<(Shape, super::accuracy_public::AccuracyPublic, AttentionPublic, FeedForwardPublic)> {
    use super::accuracy_groups::Group;
    use super::accuracy_public::{AccuracyPublic, Geometry, Multipliers};
    let spec = shape::accuracy_spec(profile)?;
    let mut cal = shape::NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 4000, cn_m: 4000, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
    edit(&mut cal);
    let sh = Shape::accuracy_trained(profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).ok()?;
    let geometry = Geometry { width: sh.width, query_width: sh.q_width(), kv_width: sh.kv_heads * sh.head_dim, hidden: sh.hidden };
    let sequence = |n, max| (0..n).map(|i| 1 + (i % max) as u16).collect();
    let m = Multipliers { q: sequence(geometry.query_width, 32), k: sequence(geometry.kv_width, 32), v: sequence(geometry.kv_width, 64), o: sequence(geometry.width, 256), g: sequence(geometry.hidden, 64), u: sequence(geometry.hidden, 16), d: sequence(geometry.width, 64) };
    let groups = vec![Group { e_in: -4, e_out: -13 }, Group { e_in: -3, e_out: -12 }, Group { e_in: -2, e_out: -11 }];
    let tables = groups.iter().map(|g| super::accuracy_tables::silu_table(g.e_in, g.e_out, 12)).collect::<Result<Vec<_>, _>>().ok()?;
    let data = AccuracyPublic::new_with_registry(sh.accuracy_registry(), sh.accuracy_stack(), geometry, sh.accuracy_base(), (-3, -11), m, groups, (0..geometry.hidden).map(|i| i % 3).collect(), tables).ok()?;
    let sh = sh.with_accuracy_gate_shift(data.folds().gate.shift).ok()?;
    let (public, ff, _) = super::grow_tests::tame_case(&sh);
    Some((sh, data, public, ff))
}

/// [A16] the calibration changes of [`a16_variant`], each named
fn a16_variant_edits() -> Vec<(&'static str, Box<dyn Fn(&mut shape::NormCalibration)>)> {
    vec![
        ("cn 30000", Box::new(|c: &mut shape::NormCalibration| {
            c.cn_a = 30000;
            c.cn_m = 30000;
        })),
        ("sh_qkv 1", Box::new(|c: &mut shape::NormCalibration| c.sh_qkv = 1)),
        ("sh_s 1", Box::new(|c: &mut shape::NormCalibration| c.sh_s = 1)),
        ("sh_o 1", Box::new(|c: &mut shape::NormCalibration| c.sh_o = 1)),
        ("sh_ao 1", Box::new(|c: &mut shape::NormCalibration| c.sh_ao = 1)),
        ("sh_g 1", Box::new(|c: &mut shape::NormCalibration| c.sh_g = 1)),
        ("sh_h 5", Box::new(|c: &mut shape::NormCalibration| c.sh_h = 5)),
        ("sh_z 1", Box::new(|c: &mut shape::NormCalibration| c.sh_z = 1)),
    ]
}

/// **[A16] the forms refuse exactly as the builder before A16, at every site the
/// calibration variants reach (CPU).** At the W16R2 and R13 rungs, each variant of
/// [`a16_variant_edits`] that can be built, each of [`a16_inputs`], production's
/// `build_for_block` and `build_accuracy` with no form and under every set of
/// [`a16_form_sets`]: the same planes or the same refusal. At least three different
/// refusal sites must be reached (they are printed).
#[test]
fn a16_every_form_refuses_as_the_builder_before_a16_at_every_site() {
    use super::witness::{build_accuracy, build_for_block, with_a16};
    let sets = a16_form_sets();
    let mut sites: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for profile in [shape::W16R2_RUNG_H24, shape::R13_RUNG_H24] {
        for (vname, edit) in a16_variant_edits() {
            let Some((sh, data, public, ff)) = a16_variant(profile, &*edit) else {
                eprintln!("A16-REFUSALS {profile} [{vname}]: this calibration does not build (skipped)");
                continue;
            };
            let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
            for (xi, x) in a16_inputs(&sh, true).iter().enumerate() {
                let base_acc = with_a16(0, || build_accuracy(&sh, &public, &ff, &data, x));
                let base_blk = with_a16(0, || build_for_block(&sh, &blk, x));
                a16_same(&base_acc, &base_blk, &format!("{profile} [{vname}] input {xi}: the two entries, no form"));
                for (label, m) in &sets {
                    a16_same(&base_acc, &with_a16(*m, || build_accuracy(&sh, &public, &ff, &data, x)), &format!("{profile} [{vname}] input {xi} [{label}] build_accuracy"));
                    a16_same(&base_blk, &with_a16(*m, || build_for_block(&sh, &blk, x)), &format!("{profile} [{vname}] input {xi} [{label}] build_for_block"));
                }
                *sites.entry(a16_outcome(&base_acc)).or_insert(0) += 1;
            }
        }
    }
    let refusals = sites.keys().filter(|k| *k != "ok").count();
    eprintln!("A16-REFUSALS: {} form sets x 2 entries, every plane and refusal equal; outcomes {sites:?}", sets.len());
    assert!(refusals >= 3, "only {refusals} refusal sites reached: {sites:?}");
}

/// **[A16] every form of the builder builds the same planes and refuses the same as the
/// builder before A16 (CPU).** At the W16 and R13 rungs, the R13 DD rung (the dictionary
/// branch) and R13 TinyLlama T128 (whose domains are large enough for every chunked form),
/// each of [`a16_inputs`] is built through `build_accuracy` and through production's
/// `build_for_block` with no form, then under every set of [`a16_form_sets`] by both
/// entries: every plane of every witness, or the refusal, is the same. The refusing
/// inputs' sites are printed.
#[test]
fn a16_every_form_builds_the_same_planes_and_refuses_the_same() {
    use super::range16_tests::case;
    use super::witness::{build_accuracy, build_for_block, with_a16};
    let sets = a16_form_sets();
    for name in ["W16R2_RUNG_H24", "R13_RUNG_H24", "R13_RUNG_H24_DD", "R13_TINY_T128_LOW"] {
        let spec = shape::ACCURACY_PROFILES.iter().chain(shape::W16_PROFILES.iter()).chain(shape::W16R2_PROFILES.iter()).find(|s| s.name == name).expect("a listed profile");
        let (sh, data, public, ff) = case(built(spec.profile), 3);
        let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
        let mut outcomes: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
        let inputs = a16_inputs(&sh, true);
        for (xi, x) in inputs.iter().enumerate() {
            let base_acc = with_a16(0, || build_accuracy(&sh, &public, &ff, &data, x));
            let base_blk = with_a16(0, || build_for_block(&sh, &blk, x));
            a16_same(&base_acc, &base_blk, &format!("{name} input {xi}: build_accuracy against build_for_block, no form"));
            for (label, m) in &sets {
                a16_same(&base_acc, &with_a16(*m, || build_accuracy(&sh, &public, &ff, &data, x)), &format!("{name} input {xi} [{label}] build_accuracy"));
                a16_same(&base_blk, &with_a16(*m, || build_for_block(&sh, &blk, x)), &format!("{name} input {xi} [{label}] build_for_block"));
            }
            *outcomes.entry(a16_outcome(&base_acc)).or_insert(0) += 1;
        }
        assert!(outcomes.contains_key("ok") || name.ends_with("_DD"), "{name}: no admissible input");
        eprintln!("A16-FORMS {name}: {} inputs x {} form sets x 2 entries, every plane and refusal equal; outcomes {outcomes:?}", inputs.len(), sets.len());
    }
}

/// [A16] a chain of up to `l` witnesses through production's builder, each built at `at`
/// in the forms `forms` (set on the thread the build enters on)
fn a16_chain(at: A15At, forms: u32, sh: &Shape, blk: &BlockPublic, x0: &[i16], l: usize) -> Vec<Result<Witness, String>> {
    let mut out = Vec::with_capacity(l);
    let mut x = x0.to_vec();
    for _ in 0..l {
        let f = || super::witness::with_a16(forms, || super::witness::build_for_block(sh, blk, &x));
        let r = match at {
            A15At::Caller => f(),
            A15At::Pool(p) => p.install(f),
            A15At::Seal(s) => s.run(f),
        };
        let next = r.as_ref().ok().and_then(|w| w.output().ok()).map(|o| unpad(sh, &o));
        out.push(r);
        match next {
            Some(n) => x = n,
            None => break,
        }
    }
    out
}

/// **[A16] the rung chain (three different blocks' inputs) in every form and every pool
/// (CPU).** A15's chain at the W16R2 rung (`rung_case`), built with no form on the calling
/// thread, then under every set of [`a16_form_sets`] at every place of
/// [`a15_every_place`] (rayon pools of 1, 4, 8, 16 threads; the sealing pool at 0, 1, 4,
/// 8, 16 and the default): every plane of every witness is the same; the first is
/// `rung_case`'s.
#[test]
fn a16_the_rung_chain_in_every_form_and_every_pool() {
    let (sh, blk, w0) = rung_case(shape::W16R2_RUNG_H24);
    let x0: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11) % 201) as i16 - 100).collect();
    let base = a16_chain(A15At::Caller, 0, &sh, &blk, &x0, 3);
    match &base[0] {
        Ok(w) => assert!(w.planes == w0.planes && w.output_plane == w0.output_plane, "the first witness is not rung_case's"),
        Err(e) => panic!("the rung's first witness refused: {e}"),
    }
    let sets = a16_form_sets();
    a15_every_place(|label, at| {
        for (fl, m) in &sets {
            let got = a16_chain(at, *m, &sh, &blk, &x0, 3);
            assert_eq!(got.len(), base.len(), "{label} [{fl}]: the chain's length moved");
            for (k, (g, b)) in got.iter().zip(&base).enumerate() {
                a16_same(b, g, &format!("{label} [{fl}] block {k}"));
            }
        }
        eprintln!("A16-RUNG {} {label}: {} form sets, {} witnesses each, every plane equal", sh.name, sets.len(), base.len());
    });
}

/// **[A16, ignored] the W16R2 8B T128 block in every form, CPU and device products.**
/// A15's 8B recipe and chain of three through production's builder: built with no form
/// on the calling thread (CPU products), then with no form and under every set of
/// [`a16_form_sets`] on the calling thread and in the default sealing pool with CPU
/// products, and on the calling thread and in sealing pools of 8 and 16 and the default
/// with the A4 device products: one digest of every plane of every witness, equal
/// everywhere; `build_accuracy` (the harness's entry) under no form, every form and the
/// default; and the refusing inputs of [`a16_inputs`] under every set, refused
/// identically. Heavy; toggles `HL_GPU`; run alone by name (`HL_GPU_REQUIRED=1`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A16: heavy (W16R2 8B T128 chains in 15 form sets, CPU and device products), toggles HL_GPU; run alone by name, HL_GPU_REQUIRED=1"]
fn a16_the_8b_witness_planes_in_every_form() {
    use super::trained_block::{set_seal_pool_auto_for_test, set_seal_pool_for_test, SealPool};
    use super::witness::{build_accuracy, build_for_block, with_a16, A16_ALL, A16_DEFAULT};
    use crate::private_block::shape::NormCalibration;
    let spec = shape::W16R2_PROFILES.iter().find(|s| s.name == "W16R2_8B_T128_H24").expect("the W16R2 8B profile");
    let cal = NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 100, cn_m: 100, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
    let original = Shape::accuracy_trained(spec.profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).unwrap();
    let (sh, data, public, ff) = super::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    std::env::remove_var("HL_GPU");
    let mut seed = 0usize;
    let x0 = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
        match with_a16(0, || build_accuracy(&sh, &public, &ff, &data, &input)) {
            Ok(_) => break input,
            Err(_) if seed < 6 => seed += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let want = a15_chain_digests(&a16_chain(A15At::Caller, 0, &sh, &blk, &x0, 3));
    assert!(want.iter().all(|d| d.is_ok()), "the 8B chain refused: {want:?}");
    let sets = a16_form_sets();
    let pool = |t: Option<usize>| {
        match t {
            Some(t) => set_seal_pool_for_test(Some(t)),
            None => set_seal_pool_auto_for_test(),
        }
        let sp = SealPool::get().expect("the sealing pool");
        set_seal_pool_for_test(None);
        sp
    };
    let (sp_def, sp8, sp16) = (pool(None), pool(Some(8)), pool(Some(16)));
    for gpu in [false, true] {
        if gpu {
            std::env::set_var("HL_GPU", "1");
        } else {
            std::env::remove_var("HL_GPU");
        }
        let products = if gpu { "device products" } else { "CPU products" };
        let places: Vec<(String, A15At)> = if gpu {
            vec![("the calling thread".into(), A15At::Caller), (format!("the default sealing pool ({})", sp_def.threads()), A15At::Seal(&sp_def)), ("a sealing pool of 8".into(), A15At::Seal(&sp8)), ("a sealing pool of 16".into(), A15At::Seal(&sp16))]
        } else {
            vec![("the calling thread".into(), A15At::Caller), (format!("the default sealing pool ({})", sp_def.threads()), A15At::Seal(&sp_def))]
        };
        for (pl, at) in &places {
            for (fl, m) in std::iter::once(("no form".to_string(), 0u32)).chain(sets.iter().cloned()) {
                let made = crate::gpu::witness_product_stats().0;
                let t = std::time::Instant::now();
                let got = a15_chain_digests(&a16_chain(*at, m, &sh, &blk, &x0, 3));
                let secs = t.elapsed().as_secs_f64();
                let on_device = crate::gpu::witness_product_stats().0 - made;
                assert_eq!(got, want, "{pl} [{fl}] ({products}): a plane of the 8B chain's witnesses differs");
                assert!(!gpu || on_device > 0, "{pl} [{fl}]: no product ran on the device");
                eprintln!("A16-8B {} {pl} [{fl}] [{products}]: 3 witnesses in {secs:.2} s, {on_device} device products, every plane equal (digests {:?})", sh.name, got.iter().map(|d| d.as_ref().map(|s| s[..8].to_string()).unwrap_or_default()).collect::<Vec<_>>());
            }
        }
        // the harness's entry, `build_accuracy`, on the calling thread
        let base = a15_witness_digest(&with_a16(0, || build_accuracy(&sh, &public, &ff, &data, &x0)).expect("admissible"));
        assert_eq!(Ok(base.clone()), want[0], "build_accuracy against build_for_block ({products})");
        for (fl, m) in [("all", A16_ALL), ("the default", A16_DEFAULT)] {
            let d = a15_witness_digest(&with_a16(m, || build_accuracy(&sh, &public, &ff, &data, &x0)).expect("admissible"));
            assert_eq!(d, base, "build_accuracy [{fl}] ({products})");
        }
        // the refusing inputs: the same refusal in every form
        let mut outcomes: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
        for (xi, x) in a16_inputs(&sh, true).iter().enumerate().skip(4) {
            let b = with_a16(0, || build_for_block(&sh, &blk, x));
            for (fl, m) in &sets {
                let g = with_a16(*m, || build_for_block(&sh, &blk, x));
                match (&b, &g) {
                    (Ok(a), Ok(c)) => assert_eq!(a15_witness_digest(a), a15_witness_digest(c), "input {xi} [{fl}] ({products})"),
                    (Err(a), Err(c)) => assert_eq!(a, c, "input {xi} [{fl}] ({products}): the refusals differ"),
                    (a, c) => panic!("input {xi} [{fl}] ({products}): {:?} against {:?}", a.as_ref().err(), c.as_ref().err()),
                }
            }
            *outcomes.entry(a16_outcome(&b)).or_insert(0) += 1;
        }
        eprintln!("A16-8B {} refusing inputs [{products}]: {} form sets each, refused identically; outcomes {outcomes:?}", sh.name, sets.len());
        if !gpu {
            continue;
        }
        // the calibration variants at the 8B shape, device products: every chunked form's
        // refusal at the sizes it runs at
        let mut sites: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
        for (vname, edit) in a16_variant_edits() {
            let Some((vsh, vdata, vpublic, vff)) = a16_variant(spec.profile, &*edit) else {
                eprintln!("A16-8B [{vname}]: this calibration does not build (skipped)");
                continue;
            };
            let vblk = BlockPublic::new(vpublic, vff).with_accuracy(vdata);
            for (xi, x) in a16_inputs(&vsh, true).iter().enumerate() {
                let b = with_a16(0, || build_for_block(&vsh, &vblk, x));
                for (fl, m) in &sets {
                    let g = with_a16(*m, || build_for_block(&vsh, &vblk, x));
                    match (&b, &g) {
                        (Ok(a), Ok(c)) => assert_eq!(a15_witness_digest(a), a15_witness_digest(c), "[{vname}] input {xi} [{fl}]"),
                        (Err(a), Err(c)) => assert_eq!(a, c, "[{vname}] input {xi} [{fl}]: the refusals differ"),
                        (a, c) => panic!("[{vname}] input {xi} [{fl}]: {:?} against {:?}", a.as_ref().err(), c.as_ref().err()),
                    }
                }
                *sites.entry(a16_outcome(&b)).or_insert(0) += 1;
            }
        }
        eprintln!("A16-8B calibration variants [{products}]: {} form sets each, every plane and refusal equal; outcomes {sites:?}", sets.len());
    }
    std::env::remove_var("HL_GPU");
}

// ---- [A18] the forks' host work after A16 and A17, and A13's split core (efficiency plan A18) ----

/// [A18] the four settings of A18's two forms: (label, (the table helpers from
/// the inverse tables already made, the preflight's record standing in for
/// `define`'s registry re-check)). `a18old` is the code before A18.
const A18_SETTINGS: [(&str, (bool, bool)); 4] = [("a18old", (false, false)), ("tabinv1 only", (true, false)), ("registry1 only", (false, true)), ("a18new", (true, true))];

/// [A18] the A17 recipe ([`a17_seeded_digest`], beside the block's record) with
/// the core SPLIT as a parked D55 fork runs it (A13): the before-challenge part
/// on another thread in a rayon pool of `threads`, the generator moved there
/// and back, then the rest here. The A17 and A18 forms are as the process says.
fn a18_split_digest(sh: &Shape, blk: &BlockPublic, w: Witness, threads: usize) -> String {
    let lay = Layout::for_shape(sh).unwrap();
    let (ein, eout) = io_planes(sh, &w);
    let ntt = NttTables::new(protocol::ntt_log_at(sh));
    let rng = ZkRng::new(20261031, b"zk60 metal m4 accuracy");
    let mut tr = Transcript::new(b"zk60 metal m4 accuracy");
    tr.absorb(b"profile", sh.profile.as_bytes());
    tr.absorb(b"schedule", &lay.schedule_digest());
    let record = protocol::CheckedPublic::check(blk, sh).expect("the block passes its public checks");
    let hints = protocol::CoreHints { checked: Some(&record), ..Default::default() };
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().expect("a rayon pool");
    let (ahead, mut rng) = std::thread::scope(|s| {
        let (lay, ntt, pool) = (&lay, &ntt, &pool);
        s.spawn(move || {
            pool.install(move || {
                let mut rng = rng;
                let mut ph = super::timing::Phases::start();
                let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
                let a = protocol::prove_core_before_with(sh, lay, blk, w, ntt, &mut rng, &mut ph, &mut phases, &mut tick, hints).expect("the before-challenge part");
                (a, rng)
            })
        })
        .join()
        .expect("the before-challenge part's thread")
    });
    let mut ph = super::timing::Phases::start();
    let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
    let core = protocol::prove_core_after_with(sh, &lay, blk, ahead, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick, hints).expect("the rest of the split core");
    let text = format!(
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        core.a_root, core.h_root, core.mask_root, core.slots, core.mask_open, core.a_open, core.h_open, core.io_claims, core.order, core.lookups, tr.state()
    );
    blake3::hash(text.as_bytes()).to_hex().to_string()
}

/// [A18] one setting's three proofs of a block: through `prove_core` (no
/// record), through `prove_core_with` beside the block's record, and split
/// across two threads (the before-challenge part in a pool of `threads`)
fn a18_three(sh: &Shape, blk: &BlockPublic, w: &Witness, s: (bool, bool), threads: usize) -> [String; 3] {
    protocol::set_a18_for_test(Some(s.0), Some(s.1));
    let plain = seeded_digest(sh, blk, copy(w));
    let with = a17_seeded_digest(sh, blk, copy(w));
    let split = a18_split_digest(sh, blk, copy(w), threads);
    protocol::set_a18_for_test(None, None);
    [plain, with, split]
}

const A18_ENTRIES: [&str; 3] = ["prove_core", "prove_core_with and the record", "the core split across threads"];

/// **[A18] the rung digests under A18's forms, and the split core** (CPU, in the
/// suite). The W16R2 rung (a W16 profile: every A18 form acts) and the R13 rung
/// (not W16: the range tables do not exist; the other forms act), the code
/// before A18 (`prove_core`, every form off) against every form off and on,
/// through `prove_core`, `prove_core_with` beside the record, and the core split
/// with its before-challenge part in pools of 1 and 6 threads on another
/// thread: one digest each, and the W16R2 rung's is the golden `96e4f0b6`. A
/// before-challenge state continued with another block object (an equal copy)
/// or at another shape is refused before anything is absorbed. (Every setting,
/// on the CPU and the device: the ignored test below.)
#[test]
fn a18_the_rung_digests_under_a18_forms_and_the_split_core() {
    for profile in [shape::W16R2_RUNG_H24, shape::R13_RUNG_H24] {
        let (sh, blk, w) = rung_case(profile);
        protocol::set_a18_for_test(Some(false), Some(false));
        let want = seeded_digest(&sh, &blk, copy(&w));
        protocol::set_a18_for_test(None, None);
        if profile == shape::W16R2_RUNG_H24 {
            assert!(want.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's digest before A18 is not the golden: {}", &want[..8]);
        }
        for (label, s) in [A18_SETTINGS[0], A18_SETTINGS[3]] {
            for threads in [1usize, 6] {
                let ds = a18_three(&sh, &blk, &w, s, threads);
                for (what, d) in A18_ENTRIES.iter().zip(&ds) {
                    assert_eq!(d, &want, "{} [{label}] through {what} (pool of {threads}): the digest moved", sh.name);
                }
            }
            eprintln!("A18-RUNG {} CPU [{label}]: digest {} through prove_core, prove_core_with beside the record and the split core (pools of 1 and 6): the code before A18's", sh.name, &want[..8]);
        }
        // a before-challenge state is continued only with its own block object, at its own shape
        let lay = Layout::for_shape(&sh).unwrap();
        let (ein, eout) = io_planes(&sh, &w);
        let ntt = NttTables::new(protocol::ntt_log_at(&sh));
        let twin = blk.clone();
        {
            let mut rng = ZkRng::new(20261031, b"zk60 metal m4 accuracy");
            let mut ph = super::timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let ahead = protocol::prove_core_before_with(&sh, &lay, &blk, copy(&w), &ntt, &mut rng, &mut ph, &mut phases, &mut tick, protocol::CoreHints::default()).unwrap();
            let mut tr = header(&sh, &lay);
            let s0 = tr.state();
            let got = protocol::prove_core_after_with(&sh, &lay, &twin, ahead, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick, protocol::CoreHints::default());
            let e = got.err().unwrap_or_else(|| panic!("A BEFORE-CHALLENGE STATE WAS CONTINUED WITH AN EQUAL COPY OF ITS BLOCK"));
            assert!(e.contains("another block"), "an equal copy of its block: {e}");
            assert_eq!(tr.state(), s0, "the transcript moved before the refusal");
        }
        let other = built(if profile == shape::W16R2_RUNG_H24 { shape::W16_RUNG_H24 } else { shape::R13_RUNG_LOW });
        {
            let mut rng = ZkRng::new(20261031, b"zk60 metal m4 accuracy");
            let mut ph = super::timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let ahead = protocol::prove_core_before_with(&sh, &lay, &blk, copy(&w), &ntt, &mut rng, &mut ph, &mut phases, &mut tick, protocol::CoreHints::default()).unwrap();
            let olay = Layout::for_shape(&other).unwrap();
            let mut tr = header(&other, &olay);
            let got = protocol::prove_core_after_with(&other, &olay, &blk, ahead, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick, protocol::CoreHints::default());
            let e = got.err().unwrap_or_else(|| panic!("A BEFORE-CHALLENGE STATE WAS CONTINUED AT ANOTHER SHAPE"));
            assert!(e.contains("another shape or layout"), "another shape: {e}");
        }
        eprintln!("A18-SPLIT {}: a before-challenge state continued with an equal copy of its block, or at another shape, is refused", sh.name);
    }
}

/// **[A18] the record's cover of `define`'s registry re-check, and the table
/// forms' words and refusals** (CPU, in the suite).
/// * At the W16R2 rung a record covers its own block's accuracy data at its
///   shape, and not a copy's data (another object), not another shape, not a
///   block without accuracy data.
/// * The range table helper from the family's table equals the column
///   inverted the old way on every sub-plane of the rung, and refuses with the
///   old string where the old column refuses.
/// * The table helper on periodic and non-periodic tables (and a "periodic" one
///   that is not) equals the old inversion word for word, and refuses with the
///   old string, wherever the zero entry lies.
#[test]
fn a18_the_record_covers_only_its_own_data_and_the_table_forms_equal_the_old_code() {
    use crate::private_block::range16;
    let (sh, blk, _) = rung_case(shape::W16R2_RUNG_H24);
    let record = protocol::CheckedPublic::check(&blk, &sh).expect("the honest rung block passes");
    assert!(record.covers_accuracy(blk.accuracy(), &sh), "a record does not cover its own block's accuracy data");
    let twin = blk.clone();
    assert!(!record.covers_accuracy(twin.accuracy(), &sh), "a record covers a copy's accuracy data (another object)");
    let other = built(shape::W16_RUNG_H24);
    assert!(!record.covers_accuracy(blk.accuracy(), &other), "a record covers its data at another shape");
    assert!(!record.covers_accuracy(None, &sh), "a record covers no data");
    let k = |a: u64, b: u64| Fp2::new(Fp::new(a), Fp::new(b));
    let old_inv = |den: &[Fp2]| protocol::inverses(den.to_vec());
    let zero_text = "zero LogUp denominator; discard attempt";
    // the range table helpers, every sub-plane of the rung's families
    let lc = sh.log_cols;
    for f in sh.range_families() {
        let g = k(13, 7).mul_base(Fp::new(range16::tag_value(f.width)));
        for (alpha, refuses) in [(k(91, 2), false), (Fp2::from_i64(1).add(g), true)] {
            let tbl = range16::denominator_inverses(f.width, alpha, g);
            for s in 0..f.sub {
                let (base, sup) = (s << lc, range16::support(f, lc));
                let m: Vec<u64> = (0..(f.sub << lc)).map(|i| (i as u64 * 7 + 3) % 11).collect();
                let tv = range16::table_column(f, s, lc, g);
                let want = old_inv(&tv.iter().map(|t| alpha.sub(*t)).collect::<Vec<_>>()).map(|inv| inv.iter().enumerate().map(|(i, x)| if i < sup { x.mul_base(Fp::new(m[base + i])) } else { Fp2::ZERO }).collect::<Vec<_>>());
                let got = protocol::range_table_helper(f, s, lc, &tbl, &m, base, sup).expect("every entry of the sub-plane is in its family's table");
                assert!(got == want, "width {} sub-plane {s}: the range table helper differs from the old column (or its refusal)", f.width);
                assert_eq!(want.is_err(), refuses && s == 0, "width {} sub-plane {s}: the refusal case", f.width);
                if let Err(e) = &want {
                    assert_eq!(e, zero_text);
                }
            }
        }
    }
    // the three table helpers: periodic (one period of distinct entries, padded
    // copies) and not, with no zero, a zero in the first period, and a zero in
    // the last entry
    for len in [64usize, 256, 1024, 16384] {
        let periodic: Vec<Fp2> = (0..len).map(|i| k((i % 256) as u64 * 3 + 1, 9)).collect();
        let flat: Vec<Fp2> = (0..len).map(|i| k(i as u64 * 5 + 2, 1)).collect();
        for (tv, per) in [(&periodic, true), (&flat, false), (&periodic, false), (&flat, true)] {
            for zero_at in [None, Some(len.min(256) / 2), Some(len - 1)] {
                let alpha = match zero_at {
                    Some(z) => tv[z],
                    None => k(1_000_003, 17),
                };
                for mlen in [len.min(256), len] {
                    let m: Vec<u64> = (0..mlen).map(|i| (i as u64 * 13 + 1) % 17).collect();
                    let want = old_inv(&tv.iter().map(|t| alpha.sub(*t)).collect::<Vec<_>>()).map(|inv| inv.iter().zip(m.iter()).map(|(x, c)| x.mul_base(Fp::new(*c))).collect::<Vec<_>>());
                    let got = protocol::table_helper(tv, &m, alpha, per);
                    assert!(got == want, "len {len} periodic {per} zero {zero_at:?} m {mlen}: the table helper differs from the old one (or its refusal)");
                }
            }
        }
    }
    eprintln!("A18-FORMS: the record covers only its own block's data at its shape; the range table helpers and the table helpers equal the old code word for word and refusal for refusal");
}

/// **[A18] the W16R2 rung's golden under every setting of A18's forms, on the
/// CPU and on the device**, each through `prove_core`, `prove_core_with` beside
/// the block's record, and the core split across threads (pools of 1, 2 and
/// 6). Toggles `HL_GPU` and the forms in-process, so it is ignored and run
/// alone by name (`HL_GPU_REQUIRED=1`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A18: toggles HL_GPU and the A18 forms in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn a18_w16r2_rung_golden_under_every_a18_setting() {
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    for gpu in [false, true] {
        if gpu {
            std::env::set_var("HL_GPU", "1");
        } else {
            std::env::remove_var("HL_GPU");
        }
        for (label, s) in A18_SETTINGS {
            for threads in [1usize, 2, 6] {
                let before = crate::gpu::metal_sumcheck_stats().1;
                let ds = a18_three(&sh, &blk, &w, s, threads);
                let ran = crate::gpu::metal_sumcheck_stats().1 - before;
                for (what, d) in A18_ENTRIES.iter().zip(&ds) {
                    assert!(d.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung under {label} through {what}, pool of {threads} ({}): digest {}", if gpu { "Metal" } else { "CPU" }, &d[..8]);
                }
                assert!(!gpu || ran > 0.0, "no sumcheck round ran on the device under {label}");
                eprintln!("A18-RUNG {} {} [{label}] split pool {threads}: digest {} through all three entries (the golden)", sh.name, if gpu { "Metal" } else { "CPU" }, &ds[0][..8]);
            }
        }
    }
    std::env::remove_var("HL_GPU");
}

/// **[A18, ignored] one W16R2 8B T128 block's core proof under every setting of
/// A18's forms**: A17's 8B recipe on the device, first through `prove_core`
/// with every form off (the code before A18), then under each of the four
/// settings through `prove_core`, `prove_core_with` beside the block's record
/// and the core split across threads (a pool of 6), each setting twice: one
/// digest of the whole core proof and the transcript's final state in all 25,
/// and it is the post-F12 8B digest `90003b760eb7ad80`. Heavy; run alone by name
/// with `HL_PB_ORACLE=0`.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A18: heavy (one 8B T128 block on Metal, 25 times), toggles HL_GPU; run alone by name with HL_PB_ORACLE=0"]
fn a18_the_8b_block_proves_the_same_under_every_a18_setting() {
    use crate::private_block::shape::NormCalibration;
    let spec = shape::W16R2_PROFILES.iter().find(|s| s.name == "W16R2_8B_T128_H24").expect("the W16R2 8B profile");
    let cal = NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 100, cn_m: 100, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
    let original = Shape::accuracy_trained(spec.profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).unwrap();
    let (sh, data, public, ff) = super::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    let mut seed = 0usize;
    let input = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
        match super::witness::build_accuracy(&sh, &public, &ff, &data, &input) {
            Ok(_) => break input,
            Err(_) if seed < 6 => seed += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let w = super::witness::build_accuracy(&sh, &public, &ff, &data, &input).unwrap();
    std::env::set_var("HL_GPU", "1");
    protocol::set_a18_for_test(Some(false), Some(false));
    let t = std::time::Instant::now();
    let want = seeded_digest(&sh, &blk, copy(&w));
    protocol::set_a18_for_test(None, None);
    eprintln!("A18-8B [a18old through prove_core] {:.3} s (cold), digest {}", t.elapsed().as_secs_f64(), &want[..16]);
    assert!(want.starts_with("90003b760eb7ad80"), "the 8B block's core proof before A18 is not the post-F12 digest: {}", &want[..16]);
    for (label, s) in A18_SETTINGS.iter().chain(A18_SETTINGS.iter()) {
        let t = std::time::Instant::now();
        let ds = a18_three(&sh, &blk, &w, *s, 6);
        for (what, d) in A18_ENTRIES.iter().zip(&ds) {
            assert_eq!(d, &want, "the 8B block's core proof under {label} through {what} differs");
        }
        eprintln!("A18-8B [{label}] three proofs in {:.3} s, digest {} each (equal)", t.elapsed().as_secs_f64(), &ds[0][..16]);
    }
    std::env::remove_var("HL_GPU");
}

// ------------------------------------------- Opt 1 & Quick C3 byte-parity tests

/// **[Opt 1] `k_fold_sparse_partial` + `k_fold_sparse_reduce` equal the per-term
/// host fold word-for-word** on all 9 A8 shapes PLUS edge cases: `rows = 0`,
/// `k = 0`, `k = 1, 2, 10, 37, 64` (32 KiB TG cap), `k = 65` (clean `Ok(None)`
/// fallback), `q = 0`, `n = 33 + q = 280`, all-zero `rhos`, and `blocks == 1` vs
/// `blocks > 1` with skewed per-row NNZ.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "Opt 1: runs Metal sparse-fold kernels directly; run alone by name on a Mac with HL_GPU=1 HL_GPU_REQUIRED=1"]
fn sparse_fold_device_equals_per_term_fold_word_for_word() {
    struct Reg8OffGuard(Option<bool>);
    impl Drop for Reg8OffGuard {
        fn drop(&mut self) {
            crate::gpu::metal_set_sparse_fold_reg8_for_test(self.0);
        }
    }
    let _reg8_off = Reg8OffGuard(crate::gpu::metal_set_sparse_fold_reg8_for_test(Some(false)));
    let reg8_before = crate::gpu::metal_sparse_fold_reg8_calls_for_test();
    let p = crate::field::P;
    let h = 1u64 << 15;
    let small_edges = [0u64, 1, h - 1, p - h, p - 1];
    let edges = [0u64, 1, h - 1, h, p - h, p - h - 1, 1 << 16, (1 << 16) - 1, p - 1, p - 2];
    let mut seed = 0x0104_2026_1120u64;

    let make_case = |rows: usize, n: usize, nn: usize, ir: usize, k: usize, q: Option<usize>, skewed: bool, seed: &mut u64| -> (Vec<u64>, Option<Vec<u64>>, Vec<Vec<Fp2>>) {
        let word = |kind: u64, s: &mut u64| -> u64 {
            let r = a8_mix(s);
            match kind {
                0 => match r % 4 {
                    0 => r % h,
                    1 => p - 1 - (r >> 8) % h,
                    2 => small_edges[(r >> 4) as usize % small_edges.len()],
                    _ => (r >> 9) % 256,
                },
                1 => {
                    if r % 29 == 0 {
                        edges[(r >> 5) as usize % edges.len()]
                    } else {
                        r % h
                    }
                }
                2 => match r % 3 {
                    0 => r % p,
                    1 => p - 1 - (r >> 3) % 4,
                    _ => (r >> 7) % (1 << 32),
                },
                _ => 0,
            }
        };
        let _ = (n, ir);
        let kinds: Vec<u64> = (0..rows).map(|i| [0u64, 0, 1, 2, 0, 3, 0, 2][i % 8]).collect();
        let mut src = Vec::with_capacity(rows * nn);
        for e in 0..rows * nn {
            src.push(word(kinds[e / nn], seed));
        }
        let pads: Option<Vec<u64>> = match q {
            None => None,
            Some(qv) => {
                let mut pv = Vec::with_capacity(rows * qv);
                for e in 0..rows * qv {
                    pv.push(if e % 3 == 0 { word(0, seed) } else { word(2, seed) });
                }
                Some(pv)
            }
        };
        let mut rhos: Vec<Vec<Fp2>> = Vec::with_capacity(k);
        for g in 0..k {
            let mut row = Vec::with_capacity(rows);
            for i in 0..rows {
                let on = if skewed {
                    // Concentrate dense rows at the start and sparse rows at the tail
                    i < rows / 8 || (i % 7 == 0 && (g + i) % 3 == 0)
                } else {
                    match g % 4 {
                        0 => true,
                        1 => (i / 8) % 3 == g % 3,
                        2 => a8_mix(seed) % 5 == 0,
                        _ => g % 8 == 3 && i == rows / 2,
                    }
                };
                if !on {
                    row.push(Fp2::ZERO);
                    continue;
                }
                let r = a8_mix(seed);
                let v = match r % 6 {
                    0 => Fp2::new(Fp(p - 1), Fp(p - 2)),
                    1 => Fp2::new(Fp(1), Fp(0)),
                    2 => Fp2::new(Fp(0), Fp(p - 1)),
                    _ => Fp2::new(Fp(a8_mix(seed) % p), Fp(a8_mix(seed) % p)),
                };
                row.push(v);
            }
            rhos.push(row);
        }
        (src, pads, rhos)
    };

    // All 9 A8 shapes + explicit multi-block, k = 1/2/10/37/64, non-multiple-of-32 shapes,
    // AND all 7 installed W16R2 Shieldstral classifier commitment shapes (M5).
    let shapes: [(usize, usize, usize, usize, usize, Option<usize>, bool, &str); 22] = [
        (1, 1, 1, 1, 1, None, false, "a8-0"),
        (37, 300, 300, 1, 3, Some(7), false, "a8-1"),
        (64, 513, 2052, 4, 2, None, false, "a8-2 (strided ir=4)"),
        (9, 256, 512, 2, 5, Some(280), false, "a8-3 (strided ir=2 + pads)"),
        (300, 1024, 1024, 1, 37, Some(280), false, "a8-4 (k=37 multi-block)"),
        (70, 100, 100, 1, 0, None, false, "a8-5 (k=0)"),
        (40, 64, 64, 1, 10, Some(1), false, "a8-6 (k=10, q=1)"),
        (5, 33, 33, 1, 17, Some(280), false, "a8-7 (n=33 + q=280)"),
        (128, 96, 96, 1, 1, None, false, "a8-8 (k=1)"),
        (37, 100, 100, 1, 2, Some(7), false, "blocks==1 (k=2)"),
        (512, 512, 512, 1, 10, Some(280), true, "blocks>1 skewed NNZ (k=10)"),
        (300, 33, 33, 1, 37, Some(280), true, "blocks>1 n=33 + q=280 (k=37)"),
        (160, 65, 65, 1, 64, Some(7), false, "k=64 exact 32KiB TG cap"),
        (16, 64, 64, 1, 0, Some(7), false, "k=0 with pads"),
        (18, 97, 97, 1, 4, Some(0), false, "explicit q=0"),
        // Installed W16R2 Shieldstral classifier shapes (M5)
        (2504, 16384, 16384, 1, 37, Some(280), true, "installed-A (2504 x 2^14, q=280, k=37)"),
        (2606, 16384, 16384, 1, 11, Some(280), true, "installed-H (2606 x 2^14, q=280, k=11)"),
        (38, 16384, 16384, 1, 3, Some(280), false, "installed-B (38 x 2^14, q=280, k=3)"),
        (76, 4096, 4096, 1, 16, Some(256), true, "installed-log12-76 (76 x 2^12, q=256, k=16)"),
        (41, 4096, 4096, 1, 9, Some(256), false, "installed-log12-41 (41 x 2^12, q=256, k=9)"),
        (38, 4096, 4096, 1, 8, Some(256), false, "installed-log12-38 (38 x 2^12, q=256, k=8)"),
        (6, 256, 256, 1, 3, Some(256), false, "installed-log8-6 (6 x 2^8, q=256, k=3)"),
    ];

    let mut checked = 0usize;
    for &(rows, n, nn, ir, k, q, skewed, label) in &shapes {
        let (src, pads, rhos) = make_case(rows, n, nn, ir, k, q, skewed, &mut seed);
        let pads_arg = pads.as_ref().map(|v| (v.as_slice(), q.unwrap()));
        let pads_ref = pads_arg.filter(|&(_, qv)| qv > 0);
        let want = a8_reference(&src, rows, n, nn, ir, &rhos, pads_ref);
        let calls_before = crate::gpu::metal_sparse_fold_calls_for_test();
        let fb_before = crate::gpu::metal_sparse_fold_fallbacks_for_test();
        let got = crate::gpu::metal_fold_rows_sparse_for_test(&src, rows, n, nn, ir, &rhos, pads_arg)
            .unwrap_or_else(|e| panic!("{label}: sparse fold errored: {e}"))
            .unwrap_or_else(|| panic!("{label}: sparse fold unexpectedly fell back to None"));
        assert_eq!(got, want, "{label}: sparse GPU fold differs from per-term host fold");
        let expected_calls = if k > 0 && rows > 0 && rhos.iter().any(|r| r.iter().any(|v| !v.is_zero())) { 1 } else { 0 };
        assert_eq!(crate::gpu::metal_sparse_fold_calls_for_test() - calls_before, expected_calls, "{label}: SPARSE_FOLD_CALLS delta");
        assert_eq!(crate::gpu::metal_sparse_fold_fallbacks_for_test() - fb_before, 0, "{label}: unexpected sparse fold fallback");
        checked += 1;
    }

    // Edge case: rows == 0 (with and without pads)
    for (q_opt, label) in [(None, "rows=0 no pads"), (Some(280usize), "rows=0 with q=280")] {
        let rhos = vec![Vec::<Fp2>::new(); 3];
        let pads_arg = q_opt.map(|qv| (&[][..], qv));
        let want = a8_reference(&[], 0, 33, 33, 1, &rhos, pads_arg);
        let got = crate::gpu::metal_fold_rows_sparse_for_test(&[], 0, 33, 33, 1, &rhos, pads_arg)
            .unwrap_or_else(|e| panic!("{label}: errored: {e}"))
            .unwrap_or_else(|| panic!("{label}: unexpectedly fell back"));
        assert_eq!(got, want, "{label}: output differs");
        checked += 1;
    }

    // Edge case: all-zero rhos (active_rows == 0 early exit)
    {
        let (rows, n, k, q) = (128, 96, 10, 7);
        let (src, pads, _) = make_case(rows, n, n, 1, 0, Some(q), false, &mut seed);
        let rhos = vec![vec![Fp2::ZERO; rows]; k];
        let pads_arg = pads.as_ref().map(|v| (v.as_slice(), q));
        let want = a8_reference(&src, rows, n, n, 1, &rhos, pads_arg);
        let got = crate::gpu::metal_fold_rows_sparse_for_test(&src, rows, n, n, 1, &rhos, pads_arg)
            .expect("all-zero rhos errored")
            .expect("all-zero rhos fell back");
        assert_eq!(got, want, "all-zero rhos differs");
        checked += 1;
    }

    // Edge case: k == 65 MUST cleanly fall back (`Ok(None)`) and bump SPARSE_FOLD_FALLBACKS by 1
    {
        let (rows, n, k, q) = (32, 64, 65, 7);
        let (src, pads, rhos) = make_case(rows, n, n, 1, k, Some(q), false, &mut seed);
        let pads_arg = pads.as_ref().map(|v| (v.as_slice(), q));
        let calls_before = crate::gpu::metal_sparse_fold_calls_for_test();
        let fb_before = crate::gpu::metal_sparse_fold_fallbacks_for_test();
        let res = crate::gpu::metal_fold_rows_sparse_for_test(&src, rows, n, n, 1, &rhos, pads_arg)
            .expect("k=65 fallback errored");
        assert!(res.is_none(), "k=65 must fall back cleanly with Ok(None)");
        assert_eq!(crate::gpu::metal_sparse_fold_calls_for_test() - calls_before, 0, "k=65 must not bump SPARSE_FOLD_CALLS");
        assert_eq!(crate::gpu::metal_sparse_fold_fallbacks_for_test() - fb_before, 1, "k=65 must bump SPARSE_FOLD_FALLBACKS by 1");
        checked += 1;
    }

    assert_eq!(
        crate::gpu::metal_sparse_fold_reg8_calls_for_test() - reg8_before,
        0,
        "old sparse-fold parity test must keep reg8 disabled"
    );
    eprintln!("OPT1-SPARSE-FOLD-EQUAL: {checked} shapes/edge cases verified word-for-word against per-term fold (incl. all 7 installed shapes, k=64 cap & k=65 fallback)");
}

/// **[Opt 1 + OPT-NEXT-1] W16R2 rung golden digest under `HL_METAL_SPARSE_FOLD=1`**
/// (both `frs0+sf1` and composed `frs1+sf1`) in both `shared` and `thread` Metal
/// queue modes, verifying bit-for-bit equality to CPU and `W16R2_RUNG_GOLDEN`
/// (`96e4f0b6`), exact `SPARSE_FOLD_CALLS`, `SPARSE_FOLD_FALLBACKS`, and
/// `FUSED_RS_CALLS` anti-vacuity deltas, with a drop guard so panics never poison hooks.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "Opt 1: toggles HL_GPU, Metal queues, sparse-fold, and fused-rs in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn sparse_fold_w16r2_rung_golden() {
    struct Reset {
        prev_sf: Option<bool>,
        prev_reg8: Option<bool>,
        prev_frs: Option<bool>,
        prev_of: Option<bool>,
        prev_q: bool,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::gpu::metal_set_sparse_fold_for_test(self.prev_sf);
            crate::gpu::metal_set_sparse_fold_reg8_for_test(self.prev_reg8);
            crate::gpu::set_fused_rs_for_test(self.prev_frs);
            crate::gpu::set_open_fast_for_test(self.prev_of);
            crate::gpu::metal_set_queues_for_test(self.prev_q);
            crate::gpu::metal_fold_capture_for_test(false);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_sf: crate::gpu::metal_set_sparse_fold_for_test(None),
        prev_reg8: crate::gpu::metal_set_sparse_fold_reg8_for_test(Some(false)),
        prev_frs: crate::gpu::set_fused_rs_for_test(None),
        prev_of: crate::gpu::set_open_fast_for_test(Some(false)),
        prev_q: crate::gpu::metal_set_queues_for_test(false),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu = seeded_digest(&sh, &blk, copy(&w));
    assert!(cpu.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's CPU digest moved: {cpu}");

    std::env::set_var("HL_GPU", "1");
    crate::gpu::metal_set_sparse_fold_for_test(Some(true));
    for (frs_on, reg8_on, of_on, arm) in [
        (false, false, false, "frs0+sf1+r80"),
        (true, false, false, "frs1+sf1+r80"),
        (false, true, false, "frs0+sf1+r81"),
        (true, true, true, "frs1+sf1+r81+of1"),
    ] {
        crate::gpu::set_fused_rs_for_test(Some(frs_on));
        crate::gpu::metal_set_sparse_fold_reg8_for_test(Some(reg8_on));
        crate::gpu::set_open_fast_for_test(Some(of_on));
        for (per_thread, qname) in [(false, "shared"), (true, "thread")] {
            crate::gpu::metal_set_queues_for_test(per_thread);
            let before = crate::gpu::metal_sumcheck_stats().1;
            let sf_before = crate::gpu::metal_sparse_fold_calls_for_test();
            let r8_before = crate::gpu::metal_sparse_fold_reg8_calls_for_test();
            let fb_before = crate::gpu::metal_sparse_fold_fallbacks_for_test();
            let frs_before = crate::gpu::fused_rs_calls_for_test();
            let of_before = crate::gpu::open_fast_calls_for_test();
            crate::gpu::metal_fold_capture_for_test(true);
            let d = seeded_digest(&sh, &blk, copy(&w));
            let caps = crate::gpu::metal_fold_capture_for_test(false);
            let ran = crate::gpu::metal_sumcheck_stats().1 - before;
            let sf_delta = crate::gpu::metal_sparse_fold_calls_for_test() - sf_before;
            let r8_delta = crate::gpu::metal_sparse_fold_reg8_calls_for_test() - r8_before;
            let fb_delta = crate::gpu::metal_sparse_fold_fallbacks_for_test() - fb_before;
            let frs_delta = crate::gpu::fused_rs_calls_for_test() - frs_before;
            let of_delta = crate::gpu::open_fast_calls_for_test() - of_before;
            assert_eq!(d, cpu, "Metal W16R2 rung digest under {arm} ({qname}) differs from CPU");
            assert!(d.starts_with(W16R2_RUNG_GOLDEN), "Metal W16R2 rung digest {arm} ({qname}) != golden: {d}");
            assert!(ran > 0.0, "no sumcheck round ran on Metal {arm} ({qname})");
            assert!(!caps.is_empty(), "no store fold was captured {arm} ({qname})");
            assert_eq!(sf_delta, caps.len() as u64, "{arm} ({qname}): expected every captured fold to execute sparse GPU kernel");
            if reg8_on {
                assert_eq!(r8_delta, caps.len() as u64, "{arm} ({qname}): expected every captured fold to execute reg8 kernel");
            } else {
                assert_eq!(r8_delta, 0, "{arm} ({qname}): r80 must not dispatch reg8 kernel");
            }
            assert_eq!(fb_delta, 0, "{arm} ({qname}): unexpected sparse fold fallback inside rung proof");
            if frs_on {
                assert!(frs_delta > 0, "{arm} ({qname}): expected fused RS dispatches inside rung proof");
            } else {
                assert_eq!(frs_delta, 0, "{arm} ({qname}): frs0 must not dispatch fused RS");
            }
            if of_on {
                assert_eq!(of_delta, caps.len() as u64, "{arm} ({qname}): expected open_fast on every opening");
            } else {
                assert_eq!(of_delta, 0, "{arm} ({qname}): of0 must not dispatch open_fast");
            }
            for (ci, c) in caps.iter().enumerate() {
                let pads = c.pads.as_ref().map(|(p, q)| (p.as_slice(), *q));
                let want = a8_reference(&c.src, c.rows, c.n, c.nn, c.ir, &c.rhos, pads);
                let got = crate::gpu::metal_fold_rows_sparse_for_test(&c.src, c.rows, c.n, c.nn, c.ir, &c.rhos, pads)
                    .unwrap_or_else(|e| panic!("rung fold {ci} {arm} ({qname}) errored: {e}"))
                    .unwrap_or_else(|| panic!("rung fold {ci} {arm} ({qname}) fell back unexpectedly"));
                assert_eq!(got, want, "rung fold {ci} {arm} ({qname}) sparse GPU != per-term reference");
            }
            eprintln!("OPT1-RUNG {} arm={arm} queues={qname}: digest {} (golden); {sf_delta} sparse folds ({r8_delta} reg8, 0 fallbacks), {frs_delta} fused RS, {of_delta} open_fast", sh.name, &d[..8]);
        }
    }
}

/// **[K9] Fast sumcheck dependent chain (`HL_METAL_SC_CHAIN_FAST=1`) W16R2 rung golden parity:**
/// exercises `sc0`, `sc1`, and `frs1+sf1+sc1` in both `shared` and `thread` queue modes,
/// verifying bit-for-bit equality to CPU and `W16R2_RUNG_GOLDEN` (`96e4f0b6`), exact
/// `SC_CHAIN_FAST_BATCHES` anti-vacuity deltas (`== 0` on `sc0`, `> 0` on `sc1`),
/// with a drop guard so panics never poison global hooks.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "K9: toggles HL_GPU, Metal queues, sc-chain-fast, sparse-fold, and fused-rs in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn sc_chain_fast_w16r2_rung_golden() {
    struct Reset {
        prev_sc: Option<bool>,
        prev_sf: Option<bool>,
        prev_frs: Option<bool>,
        prev_q: bool,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::gpu::metal_set_sc_chain_fast_for_test(self.prev_sc);
            crate::gpu::metal_set_sparse_fold_for_test(self.prev_sf);
            crate::gpu::set_fused_rs_for_test(self.prev_frs);
            crate::gpu::metal_set_queues_for_test(self.prev_q);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_sc: crate::gpu::metal_set_sc_chain_fast_for_test(None),
        prev_sf: crate::gpu::metal_set_sparse_fold_for_test(None),
        prev_frs: crate::gpu::set_fused_rs_for_test(None),
        prev_q: crate::gpu::metal_set_queues_for_test(false),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu = seeded_digest(&sh, &blk, copy(&w));
    assert!(cpu.starts_with(W16R2_RUNG_GOLDEN), "the W16R2 rung's CPU digest moved: {cpu}");

    std::env::set_var("HL_GPU", "1");
    for (sc_on, frs_on, sf_on, arm) in [
        (false, false, false, "sc0"),
        (true, false, false, "sc1"),
        (true, true, true, "frs1+sf1+sc1"),
    ] {
        crate::gpu::metal_set_sc_chain_fast_for_test(Some(sc_on));
        crate::gpu::set_fused_rs_for_test(Some(frs_on));
        crate::gpu::metal_set_sparse_fold_for_test(Some(sf_on));
        for (per_thread, qname) in [(false, "shared"), (true, "thread")] {
            crate::gpu::metal_set_queues_for_test(per_thread);
            let sc_before = crate::gpu::metal_sc_chain_fast_batches_for_test();
            let fb_before = crate::gpu::metal_sc_chain_fast_fallbacks_for_test();
            let d = seeded_digest(&sh, &blk, copy(&w));
            let sc_delta = crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_before;
            let fb_delta = crate::gpu::metal_sc_chain_fast_fallbacks_for_test() - fb_before;
            assert_eq!(d, cpu, "Metal W16R2 rung digest under {arm} ({qname}) differs from CPU");
            assert!(d.starts_with(W16R2_RUNG_GOLDEN), "Metal W16R2 rung digest {arm} ({qname}) != golden: {d}");
            assert_eq!(fb_delta, 0, "{arm} ({qname}): unexpected fast sumcheck chain fallbacks ({fb_delta})");
            if sc_on {
                assert!(sc_delta > 0, "{arm} ({qname}): expected fast sumcheck chain batches > 0");
            } else {
                assert_eq!(sc_delta, 0, "{arm} ({qname}): sc0 must not dispatch fast sumcheck chain");
            }
            eprintln!("K9-RUNG {} arm={arm} queues={qname}: digest {} (golden); fast_sc_batches={sc_delta} fallbacks={fb_delta}", sh.name, &d[..8]);
        }
    }
}

/// **[K9 M1] Non-multiple-of-32 `HL_METAL_SC_TG=48` with `HL_METAL_SC_CHAIN_FAST=1`**
/// falls back cleanly (counted and logged once) to the standard chain and still matches
/// CPU and `W16R2_RUNG_GOLDEN` (`96e4f0b6`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "K9 M1: toggles HL_GPU, HL_METAL_SC_TG=48, and sc-chain-fast in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn sc_chain_fast_m1_non_multiple_of_32_tg_falls_back_to_golden() {
    struct Reset {
        prev_sc: Option<bool>,
        prev_tg: Option<String>,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::gpu::metal_set_sc_chain_fast_for_test(self.prev_sc);
            match &self.prev_tg {
                Some(v) => std::env::set_var("HL_METAL_SC_TG", v),
                None => std::env::remove_var("HL_METAL_SC_TG"),
            }
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_sc: crate::gpu::metal_set_sc_chain_fast_for_test(None),
        prev_tg: std::env::var("HL_METAL_SC_TG").ok(),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::set_var("HL_GPU", "1");
    std::env::set_var("HL_METAL_SC_TG", "48");
    crate::gpu::metal_set_sc_chain_fast_for_test(Some(true));
    let sc_before = crate::gpu::metal_sc_chain_fast_batches_for_test();
    let fb_before = crate::gpu::metal_sc_chain_fast_fallbacks_for_test();
    let d = seeded_digest(&sh, &blk, copy(&w));
    let sc_delta = crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_before;
    let fb_delta = crate::gpu::metal_sc_chain_fast_fallbacks_for_test() - fb_before;
    assert!(d.starts_with(W16R2_RUNG_GOLDEN), "M1 HL_METAL_SC_TG=48 digest != golden: {d}");
    assert_eq!(sc_delta, 0, "M1 HL_METAL_SC_TG=48 must fall back to standard chain, got {sc_delta} fast batches");
    assert!(fb_delta > 0, "M1 HL_METAL_SC_TG=48 must count fallbacks, got 0");
    eprintln!("K9-M1 HL_METAL_SC_TG=48: digest {} (golden); fast_sc_batches={sc_delta} fallbacks={fb_delta}", &d[..8]);
}

/// **[K9 M2] Reversed tail budgets (`HL_METAL_TAIL_BUDGET_US=0`, `HL_METAL_BATCH_TAIL_US=1000`)**
/// with `HL_METAL_SC_CHAIN_FAST=1`: round `nd` runs on the device against materialized `xtabs`
/// folded at `j == nd` by `k_fold_tables_dev3_xy`, matching `W16R2_RUNG_GOLDEN` (`96e4f0b6`).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "K9 M2: run in a fresh process with HL_GPU=1 HL_GPU_REQUIRED=1 HL_METAL_TAIL_BUDGET_US=0 HL_METAL_BATCH_TAIL_US=1000 HL_METAL_SC_CHAIN_FAST=1"]
fn sc_chain_fast_m2_reversed_tail_budgets_matches_golden() {
    assert_eq!(
        std::env::var("HL_METAL_TAIL_BUDGET_US").as_deref(),
        Ok("0"),
        "run this test with HL_METAL_TAIL_BUDGET_US=0"
    );
    assert_eq!(
        std::env::var("HL_METAL_BATCH_TAIL_US").as_deref(),
        Ok("1000"),
        "run this test with HL_METAL_BATCH_TAIL_US=1000"
    );
    assert!(crate::gpu::metal_sc_chain_fast_for_test(), "run this test with HL_METAL_SC_CHAIN_FAST=1");
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    let sc_before = crate::gpu::metal_sc_chain_fast_batches_for_test();
    let fb_before = crate::gpu::metal_sc_chain_fast_fallbacks_for_test();
    let d = seeded_digest(&sh, &blk, copy(&w));
    let sc_delta = crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_before;
    let fb_delta = crate::gpu::metal_sc_chain_fast_fallbacks_for_test() - fb_before;
    assert!(d.starts_with(W16R2_RUNG_GOLDEN), "M2 reversed tail budgets digest != golden: {d}");
    assert!(sc_delta > 0, "M2 expected fast_sc_batches > 0");
    assert_eq!(fb_delta, 0, "M2 unexpected fallbacks: {fb_delta}");
    eprintln!("K9-M2 reversed budgets (tail=0, batch=1000): digest {} (golden); fast_sc_batches={sc_delta} fallbacks={fb_delta}", &d[..8]);
}

/// **[K9 M3] Full proof-byte identity (`sc0` vs `sc1`) across all prover call paths:**
/// (1) single-block `prove_inner_at` (`Shape::rung_g`),
/// (2) multi-block `prove_run_with_forks` + fork `prove_core` (`W16R2_RUNG_H24`, `L = 2`),
/// (3) classifier `stage_in_c` + interior blocks + `stage_out_c` (`Shape::rung_tc`, `L = 2`),
/// verifying full wire bytes + transcript state/counter match bit-for-bit, verifier acceptance,
/// and `SC_CHAIN_FAST_BATCHES > 0` with `0` fallbacks.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "K9 M3: toggles HL_GPU and sc-chain-fast in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn sc_chain_fast_all_call_sites_byte_identical() {
    use super::boundary;
    use super::token_io::{self as tio, classify, classify_run, classify_tied, run::VerifierPolicy, stage_in_c, stage_out_c};

    struct Reset {
        prev_sc: Option<bool>,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::gpu::metal_set_sc_chain_fast_for_test(self.prev_sc);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_sc: crate::gpu::metal_set_sc_chain_fast_for_test(Some(false)),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    std::env::set_var("HL_GPU", "1");

    let pos_tag = |tr: &Transcript| -> [u8; 32] {
        let mut c = Transcript::clone_state(tr);
        let v = c.challenge_fp2_vec(2);
        let mut out = [0u8; 32];
        out[..16].copy_from_slice(&v[0].to_bytes());
        out[16..].copy_from_slice(&v[1].to_bytes());
        out
    };

    // ---- 1. Single-block prove_core / full wire Receipt (Shape::rung_g) ----
    {
        let sh = Shape::rung_g();
        let (public, ff, input) = super::grow_tests::tame_case(&sh);
        let wit = super::witness::build_shaped(&sh, &public, &ff, &input).expect("rung_g witness");
        let ids = Ids::new(&sh).expect("rung_g ids");
        let plane = |p: usize| -> Vec<i16> {
            wit.planes[p].iter().map(|v| i16::try_from(*v).expect("endpoint word")).collect()
        };
        let (pin, pout) = (plane(ids.at(A_X)), plane(ids.at(A_X2)));
        let blk = BlockPublic::new(public, ff);
        let lay = Layout::for_shape(&sh).expect("rung_g layout");
        let ntt = NttTables::new(protocol::ntt_log_at(&sh));
        let (exp_eq, owners_eq) = prepare_endpoints(
            IoSpec::new_shaped(&sh, [0x61; 32], 0, 0).expect("rung_g IoSpec"),
            &pin,
            &pout,
        )
        .expect("rung_g prepare_endpoints");
        let [ein, eout] = protocol::check_endpoints(&sh, &exp_eq, owners_eq).expect("check_endpoints");

        let run_single = |sc_on: bool| -> (Vec<u8>, [u8; 32], u64, u64, u64) {
            crate::gpu::metal_set_sc_chain_fast_for_test(Some(sc_on));
            let sc_b = crate::gpu::metal_sc_chain_fast_batches_for_test();
            let fb_b = crate::gpu::metal_sc_chain_fast_fallbacks_for_test();
            let mut rng = ZkRng::new(0x5C01, b"k9-m3-single");
            let mut tr = protocol::transcript(&blk, &exp_eq, &lay);
            let binding = tr.state();
            let mut ph = super::timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let core = protocol::prove_core(
                &sh,
                &lay,
                &blk,
                copy(&wit),
                [ein.data.as_slice(), eout.data.as_slice()],
                &ntt,
                &mut rng,
                &mut tr,
                &mut ph,
                &mut phases,
                &mut tick,
            )
            .expect("rung_g prove_core");
            let [ic, oc] = core.io_claims;
            protocol::check_endpoint_opening(&ic, &sh, &tr).expect("check IN");
            let in_open = crate::pcs::open_zk(&ein, &ic, &mut tr);
            protocol::check_endpoint_opening(&oc, &sh, &tr).expect("check OUT");
            let out_open = crate::pcs::open_zk(&eout, &oc, &mut tr);
            let receipt = Receipt {
                a_root: core.a_root,
                h_root: core.h_root,
                mask_root: core.mask_root,
                slots: core.slots,
                mask_open: core.mask_open,
                a_open: core.a_open,
                h_open: core.h_open,
                io_open: [in_open, out_open],
            };
            let bytes = wire::encode(&receipt, &binding, &lay).expect("wire::encode rung_g");
            protocol::verify_inner_at(&sh, &blk, &exp_eq, &receipt).expect("verify_inner_at rung_g");
            (
                bytes,
                tr.state(),
                tr.counter(),
                crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_b,
                crate::gpu::metal_sc_chain_fast_fallbacks_for_test() - fb_b,
            )
        };
        let (b0, s0, c0, sc0, fb0) = run_single(false);
        let (b1, s1, c1, sc1, fb1) = run_single(true);
        assert_eq!((sc0, fb0), (0, 0), "single sc0 must not use fast chain");
        assert!(sc1 > 0 && fb1 == 0, "single sc1 expected fast batches > 0 and 0 fallbacks, got ({sc1}, {fb1})");
        assert_eq!(b1, b0, "single-block full wire Receipt bytes differ (sc1 vs sc0)");
        assert_eq!((s1, c1), (s0, c0), "single-block transcript state/counter differ (sc1 vs sc0)");
        drop((ein, eout));
        eprintln!("K9-M3 [single rung_g]: sc0 == sc1 ({} B, fast_sc_batches={sc1}, fallbacks=0)", b1.len());
    }

    // ---- 2. Multi-block run_fork (L = 2, W16R2_RUNG_H24) live prove+verify + seeded fork bytes ----
    {
        let rr2 = RungRun::new(shape::W16R2_RUNG_H24, 2);
        let (st_live, owners_live) = rr2.statement(0x62);
        let mut src_live = rr2.chain();
        let blocks_live = rr2.blocks();
        let fr_live = ForkRun::new(&st_live, D55OptIn::unreviewed_prototype()).expect("ForkRun");
        crate::gpu::metal_set_sc_chain_fast_for_test(Some(true));
        let sc_f = crate::gpu::metal_sc_chain_fast_batches_for_test();
        let fb_f = crate::gpu::metal_sc_chain_fast_fallbacks_for_test();
        let (rc_live, _) = super::run::fork::prove_run_with_forks(&fr_live, &blocks_live, &mut src_live, owners_live, 2)
            .expect("prove_run_with_forks sc1");
        let sc_fd = crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_f;
        let fb_fd = crate::gpu::metal_sc_chain_fast_fallbacks_for_test() - fb_f;
        assert!(sc_fd > 0 && fb_fd == 0, "run_fork L=2 sc1 expected fast batches > 0 and 0 fallbacks, got ({sc_fd}, {fb_fd})");
        super::run::fork::verify_run_with_forks(&fr_live, &blocks_live, &rc_live, 2).expect("verify_run_with_forks sc1");
        eprintln!("K9-M3 [run_fork W16R2 L=2]: live verified (fast_sc_batches={sc_fd}, fallbacks=0)");
    }

    // ---- 3. Full classifier run: stage_in_c + interior blocks + stage_out_c (Shape::rung_tc, L = 2) ----
    {
        let sh_c = Shape::rung_tc(&super::trained_calib_tests::rung_tc_calibration()).expect("rung_tc");
        let l_c = 2usize;
        let (w0_c, _) = super::trained_calib_tests::trained_dense_words(&sh_c, super::trained_calib_tests::TRAINED_BANDS);
        let c_blocks: Vec<BlockPublic> = (0..l_c)
            .map(|k| {
                let mut w = w0_c.clone();
                for (i, m) in w.iter_mut().enumerate() {
                    let len = m.len();
                    m.rotate_left((k * (7 + i)) % len);
                }
                let (p, f) = super::dense_tests::statement_of_words(&sh_c, &w);
                BlockPublic::new(p, f)
            })
            .collect();
        let c_recs: Vec<LayerRecord> = c_blocks.iter().enumerate().map(|(k, b)| LayerRecord::of_block(k as u32, b, vec![])).collect();
        let c_src = ModelSource {
            kind: SourceKind::PublicSyntheticRecipe,
            repo: "hashline/token-io-r1/synthetic".into(),
            revision: "token-io-r1".into(),
            weights_sha256: [0; 32],
            config_sha256: [0; 32],
            checkpoint_parameters: 0,
            checkpoint_layers: l_c as u32,
        };
        let mut c_prov = Provenance::recipe("token-io-r1/synthetic", 1.0 / 512.0, [5; 32], [6; 32]);
        c_prov.rope_theta = shape::trained_rope_theta(sh_c.profile).expect("trained_rope_theta");
        let c_cal = IntegerCalibration::as_the_code_proves(&sh_c, &c_prov);
        let c_model = TrainedModelStatement::new(&sh_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC, c_src.clone(), c_cal.clone(), c_recs.clone())
            .or_else(|_| TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(&sh_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC, c_src, c_cal, c_recs))
            .expect("classifier model statement");
        let lcg = |s: &mut u64| -> u64 {
            *s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            *s >> 33
        };
        let (v_c, d_c) = (300usize, sh_c.width);
        let mut s_emb = 0x636c_6173u64;
        let emb_c: Vec<i16> = (0..v_c * d_c).map(|_| (lcg(&mut s_emb) % 12_001) as i16 - 6_000).collect();
        let mut s_w = 0x6d61_7267u64;
        let w_c: Vec<i16> = (0..d_c)
            .map(|_| (lcg(&mut s_w) % 65_535) as i16 - 32_767)
            .map(|x| if x == i16::MIN { x + 1 } else { x })
            .collect();
        let c_tables = classify::ClassifierTables::new(v_c, d_c, emb_c, w_c).expect("ClassifierTables");
        let c_norm = tio::FinalNorm { g0: 127, cn: 2048, tn: 11, ceps: 33_554_467 };
        let c_policy = classify::policy_rung_dev();
        let c_bound = classify_tied::BoundClassifierTables::synthetic_for_relation_tests(
            c_tables.clone(),
            1,
            c_norm,
            &sh_c,
            super::run::RUN_PROFILE_CLASSIFY_RUNG_TC,
            &c_model,
            &c_policy,
        )
        .expect("BoundClassifierTables");
        let n_content = sh_c.tokens - c_policy.prefix.len() - c_policy.suffix.len();
        let mut s_tok = 0x1000u64;
        let content_ids: Vec<u64> = (0..n_content)
            .map(|_| c_policy.num_special + lcg(&mut s_tok) % (c_policy.v as u64 - c_policy.num_special))
            .collect();
        let cp = classify::ClassifierProfile::new(&sh_c, &c_tables, 1, c_norm, &c_policy, n_content, tio::Tier::R1_MVP).expect("ClassifierProfile");
        let full_tokens = classify::item_tokens(&c_policy, &content_ids);
        let honest_c = classify_run::honest_classify(&vec![sh_c.clone(); l_c], &cp, &c_tables, &c_blocks, &full_tokens).expect("honest_classify");
        let c_ctx = *blake3::hash(b"k9 m3: classifier run context").as_bytes();
        let ep_spec = classify::input_endpoint_spec(&sh_c, c_ctx, &cp).expect("input_endpoint_spec");
        let c_tag = sh_c.hash_tag();
        let c_ntt_ep = NttTables::new(ep_spec.enc_log());
        let make_ep = || -> crate::pcs::CommittedZk {
            let mut rng = ZkRng::new(0xE1C1, b"k9-m3-ep");
            let params = ep_spec.params();
            let n = params.cols();
            let first_mask = ep_spec.data_rows();
            let mut data = vec![Fp::ZERO; ep_spec.commitment_rows() * n];
            data[..honest_c.in_plane.len()].copy_from_slice(&honest_c.in_plane);
            for x in &mut data[first_mask * n..] {
                *x = rng.fp();
            }
            let mut cm = crate::pcs::commit_zk_owned_tagged(&params, data, &c_ntt_ep, &ZkOpts::standard(&params), &mut rng, &c_tag);
            cm.mask_rows = vec![first_mask, first_mask + 1];
            cm.prox_mask_row = Some(first_mask + 2);
            cm
        };
        let ep_root = make_ep().commitment().root;
        let c_st = classify::ClassifyRunStatement::new(
            RunShape::new(sh_c.clone(), l_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC).expect("RunShape"),
            c_ctx,
            c_blocks.iter().map(|b| b.digest()).collect(),
            &c_model,
            &c_bound,
            &c_policy,
            n_content,
            tio::Tier::R1_MVP,
            ep_root,
            honest_c.out_values.verdict,
        )
        .expect("ClassifyRunStatement");
        let c_ntt = NttTables::new(c_st.ntt_log());

        let run_classify = |sc_on: bool| -> (Vec<Vec<u8>>, [u8; 32], u64, [u64; 4], u64) {
            crate::gpu::metal_set_sc_chain_fast_for_test(Some(sc_on));
            let mut rng = ZkRng::new(0xC1A6, b"k9-m3-classify");
            let mut tr = c_st.transcript().expect("classify transcript");
            let binding = tr.state();
            let mut segs = Vec::with_capacity(l_c + 2);
            let mut sc_counts = [0u64; 4];
            let fb_b = crate::gpu::metal_sc_chain_fast_fallbacks_for_test();

            let start = pos_tag(&tr);
            let in_lay = stage_in_c::layout(&sh_c, &cp);
            let b0 = c_st.boundary_spec(0).expect("b0");
            let sc_b = crate::gpu::metal_sc_chain_fast_batches_for_test();
            let inp = stage_in_c::prove(
                &in_lay,
                &cp,
                &c_tables,
                honest_c.stage_in.clone(),
                &b0,
                &honest_c.b_in,
                make_ep(),
                &c_ntt,
                &mut rng,
                &mut tr,
                &c_tag,
            )
            .expect("stage_in_c::prove");
            sc_counts[0] = crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_b;
            let end = pos_tag(&tr);
            segs.push(c_st.in_geom(&in_lay).encode(&inp.seg, &binding, &start, &end).expect("encode IN-C"));
            let mut pending = inp.pending_b;
            let mut prev = (b0, inp.b_owner);

            for k in 0..l_c {
                let mut ph = super::timing::Phases::start();
                let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
                let start = pos_tag(&tr);
                tr.absorb_u64(b"pb-run-stage", (k + 1) as u64);
                tr.absorb(b"pb-run-block", &c_st.block_digests[k]);
                let spec = c_st.boundary_spec(k + 1).expect("bspec");
                let words: Vec<Fp> = honest_c.planes[k].iter().map(|x| Fp::from_i64(i64::from(*x))).collect();
                let cur = boundary::prepare(&spec, &words, &c_ntt, &mut rng, &c_tag).expect("boundary::prepare");
                protocol::absorb_root(&mut tr, b"B", &cur.root(), spec.commitment_rows(), spec.log_n());
                let lay = c_st.block_layout(k).expect("block_layout");
                let ssh = c_st.stage_shape(k).expect("stage_shape");
                let wit = copy(honest_c.witnesses[k].as_ref().expect("block witness"));
                let sc_b = crate::gpu::metal_sc_chain_fast_batches_for_test();
                let core = protocol::prove_core(
                    &ssh,
                    &lay,
                    &c_blocks[k],
                    wit,
                    [prev.1.data(), cur.data()],
                    &c_ntt,
                    &mut rng,
                    &mut tr,
                    &mut ph,
                    &mut phases,
                    &mut tick,
                )
                .expect("classify block prove_core");
                let [ic, oc] = core.io_claims;
                let mut claims = std::mem::take(&mut pending);
                claims.extend(ic);
                let (pspec, powner) = prev;
                let in_open = powner.into_opening(&pspec, &claims, &mut tr).expect("classify boundary into_opening");
                sc_counts[k + 1] = crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_b;
                pending = oc;
                let end = pos_tag(&tr);
                let seg = wire::Segment { b6b_open: None,
                    b_root: Some(cur.root()),
                    a_root: core.a_root,
                    h_root: core.h_root,
                    mask_root: core.mask_root,
                    slots: core.slots,
                    mask_open: core.mask_open,
                    a_open: core.a_open,
                    h_open: core.h_open,
                    in_open,
                    out_open: None,
                };
                segs.push(
                    wire::encode_segment(&seg, &lay, c_st.block_geom(k).expect("block_geom"), &binding, &start, &end)
                        .expect("encode block segment"),
                );
                prev = (spec, cur);
            }

            let start = pos_tag(&tr);
            let out_lay = stage_out_c::layout(&sh_c, &cp);
            let (bspec, bowner) = prev;
            let sc_b = crate::gpu::metal_sc_chain_fast_batches_for_test();
            let outp = stage_out_c::prove(
                &out_lay,
                &cp,
                &c_tables,
                honest_c.stage_out.clone(),
                c_st.verdict(),
                &bspec,
                bowner,
                pending,
                (l_c + 1) as u64,
                &c_ntt,
                &mut rng,
                &mut tr,
                &c_tag,
            )
            .expect("stage_out_c::prove");
            sc_counts[3] = crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_b;
            let end = pos_tag(&tr);
            segs.push(
                c_st.out_geom(&out_lay)
                    .expect("out_geom")
                    .encode(&outp.seg, &binding, &start, &end)
                    .expect("encode OUT-C"),
            );
            (segs, tr.state(), tr.counter(), sc_counts, crate::gpu::metal_sc_chain_fast_fallbacks_for_test() - fb_b)
        };

        let (cs0, cst0, ccnt0, csc0, cfb0) = run_classify(false);
        let (cs1, cst1, ccnt1, csc1, cfb1) = run_classify(true);
        assert_eq!(csc0, [0, 0, 0, 0], "classifier sc0 unexpectedly ran fast sumcheck chain");
        assert_eq!((cfb0, cfb1), (0, 0), "classifier unexpected fallbacks");
        assert!(csc1.iter().sum::<u64>() > 0 && csc1[1] > 0 && csc1[2] > 0, "classifier sc1 expected fast batches > 0, got {csc1:?}");
        assert_eq!(cs1, cs0, "classifier full wire segments differ (sc1 vs sc0)");
        assert_eq!((cst1, ccnt1), (cst0, ccnt0), "classifier final transcript state/counter differ (sc1 vs sc0)");
        classify_run::verify_classify_run(&c_st, &c_blocks, &c_bound, &cs1, VerifierPolicy { min_whole_run_bits: 93 })
            .expect("verify_classify_run sc1");
        eprintln!(
            "K9-M3 [stage_in_c + blocks + stage_out_c]: sc0 == sc1 ({:?} B, fast_sc_batches={csc1:?}, fallbacks=0) + verified",
            cs1.iter().map(|s| s.len()).collect::<Vec<_>>()
        );
    }
}

/// **[HOST-FAST] Opt-in same-words host-gap path (`HL_HOST_FAST=1`) W16R2 rung golden parity:**
/// exercises `hf0`, `hf1`, `frs1+sf1+hf1`, and full-stack `frs1+sf1+sc1+hf1` in both `shared` and
/// `thread` queue modes (plus CPU `hf1`), verifying bit-for-bit equality to CPU `hf0` and
/// `W16R2_RUNG_GOLDEN` (`96e4f0b6`), asserting per-component anti-vacuity hit counters
/// (`H1..H6`: all `== 0` on `hf0`, `H1..H6_gpu + H6_cpu > 0` on GPU `hf1`) and zero fallbacks.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "HOST-FAST: toggles HL_GPU, Metal queues, host-fast, sparse-fold, sc-chain-fast, and fused-rs in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn host_fast_w16r2_rung_golden() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    struct Reset {
        prev_hf: Option<bool>,
        prev_w2: Option<bool>,
        prev_sf: Option<bool>,
        prev_frs: Option<bool>,
        prev_sc: Option<bool>,
        prev_q: bool,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            crate::zk::set_host_fast_w2_for_test(self.prev_w2);
            crate::gpu::metal_set_sparse_fold_for_test(self.prev_sf);
            crate::gpu::set_fused_rs_for_test(self.prev_frs);
            crate::gpu::metal_set_sc_chain_fast_for_test(self.prev_sc);
            crate::gpu::metal_set_queues_for_test(self.prev_q);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(false)),
        prev_w2: crate::zk::set_host_fast_w2_for_test(Some(false)),
        prev_sf: crate::gpu::metal_set_sparse_fold_for_test(None),
        prev_frs: crate::gpu::set_fused_rs_for_test(None),
        prev_sc: crate::gpu::metal_set_sc_chain_fast_for_test(None),
        prev_q: crate::gpu::metal_set_queues_for_test(false),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu0 = seeded_digest(&sh, &blk, copy(&w));
    assert!(cpu0.starts_with(W16R2_RUNG_GOLDEN), "W16R2 rung CPU hf0 digest moved: {cpu0}");

    // Also verify pure-CPU hf1 path (exercises PubGen::materialize_into + H1..H5 on CPU!)
    crate::zk::set_host_fast_for_test(Some(true));
    let cpu_hb = crate::zk::host_fast_hits_for_test();
    let cpu_fbb = crate::zk::host_fast_fallbacks_for_test();
    let cpu1 = seeded_digest(&sh, &blk, copy(&w));
    let cpu_ha = crate::zk::host_fast_hits_for_test();
    let cpu_fba = crate::zk::host_fast_fallbacks_for_test();
    let cpu_hd: [u64; 8] = std::array::from_fn(|i| cpu_ha[i] - cpu_hb[i]);
    let cpu_fbd: [u64; 5] = std::array::from_fn(|i| cpu_fba[i] - cpu_fbb[i]);
    assert_eq!(cpu1, cpu0, "CPU W16R2 rung digest under hf1 differs from hf0");
    assert_eq!(cpu_fbd, [0; 5], "CPU W16R2 rung hf1 unexpected fallbacks: {cpu_fbd:?}");
    for i in [
        crate::zk::HF_H1_INV_TBL,
        crate::zk::HF_H2_PAR_MASK,
        crate::zk::HF_H3_PAR_RNG16,
        crate::zk::HF_H4_ACC_FOLD,
        crate::zk::HF_H5_PRIV_FOLD,
        crate::zk::HF_H6_CPU_PUB_GEN,
    ] {
        assert!(cpu_hd[i] > 0, "CPU W16R2 rung hf1 expected hit counter {i} > 0, got {cpu_hd:?}");
    }
    assert_eq!(cpu_hd[crate::zk::HF_H6_GPU_PUB_GEN], 0, "CPU hf1 must not record GPU pub_gen");
    assert_eq!(cpu_hd[crate::zk::HF_H6_DIRECT_TOTAL], 0, "CPU hf1 must not record direct_total");

    std::env::set_var("HL_GPU", "1");
    for (hf_on, frs_on, sf_on, sc_on, arm) in [
        (false, false, false, false, "hf0"),
        (true, false, false, false, "hf1"),
        (true, true, true, false, "frs1+sf1+hf1"),
        (true, true, true, true, "frs1+sf1+sc1+hf1"),
    ] {
        crate::zk::set_host_fast_for_test(Some(hf_on));
        crate::gpu::set_fused_rs_for_test(Some(frs_on));
        crate::gpu::metal_set_sparse_fold_for_test(Some(sf_on));
        crate::gpu::metal_set_sc_chain_fast_for_test(Some(sc_on));
        for (per_thread, qname) in [(false, "shared"), (true, "thread")] {
            crate::gpu::metal_set_queues_for_test(per_thread);
            let before = crate::zk::host_fast_hits_for_test();
            let fb_before = crate::zk::host_fast_fallbacks_for_test();
            let sc_before = crate::gpu::metal_sc_chain_fast_batches_for_test();
            let sc_fb_before = crate::gpu::metal_sc_chain_fast_fallbacks_for_test();
            let d = seeded_digest(&sh, &blk, copy(&w));
            let after = crate::zk::host_fast_hits_for_test();
            let fb_after = crate::zk::host_fast_fallbacks_for_test();
            let sc_delta = crate::gpu::metal_sc_chain_fast_batches_for_test() - sc_before;
            let sc_fb_delta = crate::gpu::metal_sc_chain_fast_fallbacks_for_test() - sc_fb_before;
            let delta: [u64; 8] = std::array::from_fn(|i| after[i] - before[i]);
            let fb_delta: [u64; 5] = std::array::from_fn(|i| fb_after[i] - fb_before[i]);
            assert_eq!(d, cpu0, "Metal W16R2 rung digest under {arm} ({qname}) differs from CPU");
            assert!(d.starts_with(W16R2_RUNG_GOLDEN), "Metal W16R2 rung digest {arm} ({qname}) != golden: {d}");
            assert_eq!(fb_delta, [0; 5], "{arm} ({qname}): unexpected host-fast fallbacks {fb_delta:?}");
            assert_eq!(sc_fb_delta, 0, "{arm} ({qname}): unexpected sc_chain_fast fallbacks {sc_fb_delta}");
            if sc_on {
                assert!(sc_delta > 0, "{arm} ({qname}): expected sc_chain_fast batches > 0");
            } else {
                assert_eq!(sc_delta, 0, "{arm} ({qname}): sc0 must not dispatch sc_chain_fast");
            }
            if hf_on {
                for (i, name) in [
                    "H1_inv_tbl",
                    "H2_par_mask",
                    "H3_par_rng16",
                    "H4_acc_fold",
                    "H5_priv_fold",
                    "H6_gpu_pub_gen",
                    "H6_cpu_pub_gen",
                ]
                .iter()
                .enumerate()
                {
                    assert!(delta[i] > 0, "{arm} ({qname}): expected {name} hits > 0, got {delta:?}");
                }
            } else {
                assert_eq!(delta, [0; 8], "{arm} ({qname}): hf0 must not take any host-fast path, got {delta:?}");
            }
            eprintln!(
                "HOST-FAST-RUNG {} arm={arm} queues={qname}: digest {} (golden); hits={delta:?} fallbacks={fb_delta:?} sc_batches={sc_delta}",
                sh.name,
                &d[..8]
            );
        }
    }
}

/// **[HOST-FAST] Full proof-byte identity (`hf0` vs `hf1`) across all prover call paths:**
/// (1) single-block `prove_core` / full wire `Receipt` (`Shape::rung_g`),
/// (2) multi-block `prove_run_with_forks` (`W16R2_RUNG_H24`, `L = 2`),
/// (3) classifier `stage_in_c` + interior blocks + `stage_out_c` (`Shape::rung_tc`, `L = 2`),
/// verifying full wire bytes + transcript state/counter match bit-for-bit, verifier acceptance,
/// and anti-vacuity counters.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "HOST-FAST: toggles HL_GPU and host-fast in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn host_fast_all_call_sites_byte_identical() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    use super::boundary;
    use super::token_io::{self as tio, classify, classify_run, classify_tied, run::VerifierPolicy, stage_in_c, stage_out_c};

    struct Reset {
        prev_hf: Option<bool>,
        prev_w2: Option<bool>,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            crate::zk::set_host_fast_w2_for_test(self.prev_w2);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(false)),
        prev_w2: crate::zk::set_host_fast_w2_for_test(Some(false)),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    std::env::set_var("HL_GPU", "1");

    let pos_tag = |tr: &Transcript| -> [u8; 32] {
        let mut c = Transcript::clone_state(tr);
        let v = c.challenge_fp2_vec(2);
        let mut out = [0u8; 32];
        out[..16].copy_from_slice(&v[0].to_bytes());
        out[16..].copy_from_slice(&v[1].to_bytes());
        out
    };

    // ---- 1. Single-block prove_core / full wire Receipt (Shape::rung_g) ----
    {
        let sh = Shape::rung_g();
        let (public, ff, input) = super::grow_tests::tame_case(&sh);
        let wit = super::witness::build_shaped(&sh, &public, &ff, &input).expect("rung_g witness");
        let ids = Ids::new(&sh).expect("rung_g ids");
        let plane = |p: usize| -> Vec<i16> {
            wit.planes[p].iter().map(|v| i16::try_from(*v).expect("endpoint word")).collect()
        };
        let (pin, pout) = (plane(ids.at(A_X)), plane(ids.at(A_X2)));
        let blk = BlockPublic::new(public, ff);
        let lay = Layout::for_shape(&sh).expect("rung_g layout");
        let ntt = NttTables::new(protocol::ntt_log_at(&sh));
        let (exp_eq, owners_eq) = prepare_endpoints(
            IoSpec::new_shaped(&sh, [0x71; 32], 0, 0).expect("rung_g IoSpec"),
            &pin,
            &pout,
        )
        .expect("rung_g prepare_endpoints");
        let [ein, eout] = protocol::check_endpoints(&sh, &exp_eq, owners_eq).expect("check_endpoints");

        let run_single = |hf_on: bool| -> (Vec<u8>, [u8; 32], u64, [u64; 8], [u64; 5]) {
            crate::zk::set_host_fast_for_test(Some(hf_on));
            let hb = crate::zk::host_fast_hits_for_test();
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let mut rng = ZkRng::new(0x4F01, b"hf-single");
            let mut tr = protocol::transcript(&blk, &exp_eq, &lay);
            let binding = tr.state();
            let mut ph = super::timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let core = protocol::prove_core(
                &sh,
                &lay,
                &blk,
                copy(&wit),
                [ein.data.as_slice(), eout.data.as_slice()],
                &ntt,
                &mut rng,
                &mut tr,
                &mut ph,
                &mut phases,
                &mut tick,
            )
            .expect("rung_g prove_core");
            let [ic, oc] = core.io_claims;
            protocol::check_endpoint_opening(&ic, &sh, &tr).expect("check IN");
            let in_open = crate::pcs::open_zk(&ein, &ic, &mut tr);
            protocol::check_endpoint_opening(&oc, &sh, &tr).expect("check OUT");
            let out_open = crate::pcs::open_zk(&eout, &oc, &mut tr);
            let receipt = Receipt {
                a_root: core.a_root,
                h_root: core.h_root,
                mask_root: core.mask_root,
                slots: core.slots,
                mask_open: core.mask_open,
                a_open: core.a_open,
                h_open: core.h_open,
                io_open: [in_open, out_open],
            };
            let bytes = wire::encode(&receipt, &binding, &lay).expect("wire::encode rung_g");
            protocol::verify_inner_at(&sh, &blk, &exp_eq, &receipt).expect("verify_inner_at rung_g");
            let ha = crate::zk::host_fast_hits_for_test();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            (
                bytes,
                tr.state(),
                tr.counter(),
                std::array::from_fn(|i| ha[i] - hb[i]),
                std::array::from_fn(|i| fba[i] - fbb[i]),
            )
        };
        let (b0, s0, c0, h0, fb0) = run_single(false);
        let (b1, s1, c1, h1, fb1) = run_single(true);
        assert_eq!(h0, [0; 8], "single hf0 must not hit host-fast");
        assert_eq!(fb0, [0; 5], "single hf0 unexpected fallbacks: {fb0:?}");
        assert_eq!(fb1, [0; 5], "single hf1 unexpected fallbacks: {fb1:?}");
        assert!(h1.iter().sum::<u64>() > 0, "single hf1 expected host-fast hits > 0");
        assert_eq!(b1, b0, "single-block full wire Receipt bytes differ (hf1 vs hf0)");
        assert_eq!((s1, c1), (s0, c0), "single-block transcript state/counter differ (hf1 vs hf0)");
        drop((ein, eout));
        eprintln!("HOST-FAST [single rung_g]: hf0 == hf1 ({} B, hits={h1:?}, fallbacks={fb1:?})", b1.len());
    }

    // ---- 2. Multi-block run_fork (L = 2, W16R2_RUNG_H24) live prove+verify ----
    {
        let rr2 = RungRun::new(shape::W16R2_RUNG_H24, 2);
        let (st_live, owners_live) = rr2.statement(0x72);
        let mut src_live = rr2.chain();
        let blocks_live = rr2.blocks();
        let fr_live = ForkRun::new(&st_live, D55OptIn::unreviewed_prototype()).expect("ForkRun");
        crate::zk::set_host_fast_for_test(Some(true));
        let hb = crate::zk::host_fast_hits_for_test();
        let fbb = crate::zk::host_fast_fallbacks_for_test();
        let (rc_live, _) = super::run::fork::prove_run_with_forks(&fr_live, &blocks_live, &mut src_live, owners_live, 2)
            .expect("prove_run_with_forks hf1");
        let ha = crate::zk::host_fast_hits_for_test();
        let fba = crate::zk::host_fast_fallbacks_for_test();
        let hd: [u64; 8] = std::array::from_fn(|i| ha[i] - hb[i]);
        let fbd: [u64; 5] = std::array::from_fn(|i| fba[i] - fbb[i]);
        assert!(hd[..7].iter().all(|&x| x > 0), "run_fork W16R2 L=2 hf1 expected H1..H6_gpu + H6_cpu > 0, got {hd:?}");
        assert_eq!(fbd, [0; 5], "run_fork W16R2 L=2 hf1 unexpected fallbacks: {fbd:?}");
        super::run::fork::verify_run_with_forks(&fr_live, &blocks_live, &rc_live, 2).expect("verify_run_with_forks hf1");
        eprintln!("HOST-FAST [run_fork W16R2 L=2]: live verified (hits={hd:?}, fallbacks={fbd:?})");
    }

    // ---- 3. Full classifier run: stage_in_c + interior blocks + stage_out_c (Shape::rung_tc, L = 2) ----
    {
        let sh_c = Shape::rung_tc(&super::trained_calib_tests::rung_tc_calibration()).expect("rung_tc");
        let l_c = 2usize;
        let (w0_c, _) = super::trained_calib_tests::trained_dense_words(&sh_c, super::trained_calib_tests::TRAINED_BANDS);
        let c_blocks: Vec<BlockPublic> = (0..l_c)
            .map(|k| {
                let mut w = w0_c.clone();
                for (i, m) in w.iter_mut().enumerate() {
                    let len = m.len();
                    m.rotate_left((k * (7 + i)) % len);
                }
                let (p, f) = super::dense_tests::statement_of_words(&sh_c, &w);
                BlockPublic::new(p, f)
            })
            .collect();
        let c_recs: Vec<LayerRecord> = c_blocks.iter().enumerate().map(|(k, b)| LayerRecord::of_block(k as u32, b, vec![])).collect();
        let c_src = ModelSource {
            kind: SourceKind::PublicSyntheticRecipe,
            repo: "hashline/token-io-r1/synthetic".into(),
            revision: "token-io-r1".into(),
            weights_sha256: [0; 32],
            config_sha256: [0; 32],
            checkpoint_parameters: 0,
            checkpoint_layers: l_c as u32,
        };
        let mut c_prov = Provenance::recipe("token-io-r1/synthetic", 1.0 / 512.0, [5; 32], [6; 32]);
        c_prov.rope_theta = shape::trained_rope_theta(sh_c.profile).expect("trained_rope_theta");
        let c_cal = IntegerCalibration::as_the_code_proves(&sh_c, &c_prov);
        let c_model = TrainedModelStatement::new(&sh_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC, c_src.clone(), c_cal.clone(), c_recs.clone())
            .or_else(|_| TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(&sh_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC, c_src, c_cal, c_recs))
            .expect("classifier model statement");
        let lcg = |s: &mut u64| -> u64 {
            *s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            *s >> 33
        };
        let (v_c, d_c) = (300usize, sh_c.width);
        let mut s_emb = 0x636c_6173u64;
        let emb_c: Vec<i16> = (0..v_c * d_c).map(|_| (lcg(&mut s_emb) % 12_001) as i16 - 6_000).collect();
        let mut s_w = 0x6d61_7267u64;
        let w_c: Vec<i16> = (0..d_c)
            .map(|_| (lcg(&mut s_w) % 65_535) as i16 - 32_767)
            .map(|x| if x == i16::MIN { x + 1 } else { x })
            .collect();
        let c_tables = classify::ClassifierTables::new(v_c, d_c, emb_c, w_c).expect("ClassifierTables");
        let c_norm = tio::FinalNorm { g0: 127, cn: 2048, tn: 11, ceps: 33_554_467 };
        let c_policy = classify::policy_rung_dev();
        let c_bound = classify_tied::BoundClassifierTables::synthetic_for_relation_tests(
            c_tables.clone(),
            1,
            c_norm,
            &sh_c,
            super::run::RUN_PROFILE_CLASSIFY_RUNG_TC,
            &c_model,
            &c_policy,
        )
        .expect("BoundClassifierTables");
        let n_content = sh_c.tokens - c_policy.prefix.len() - c_policy.suffix.len();
        let mut s_tok = 0x1000u64;
        let content_ids: Vec<u64> = (0..n_content)
            .map(|_| c_policy.num_special + lcg(&mut s_tok) % (c_policy.v as u64 - c_policy.num_special))
            .collect();
        let cp = classify::ClassifierProfile::new(&sh_c, &c_tables, 1, c_norm, &c_policy, n_content, tio::Tier::R1_MVP).expect("ClassifierProfile");
        let full_tokens = classify::item_tokens(&c_policy, &content_ids);
        let honest_c = classify_run::honest_classify(&vec![sh_c.clone(); l_c], &cp, &c_tables, &c_blocks, &full_tokens).expect("honest_classify");
        let c_ctx = *blake3::hash(b"host-fast: classifier run context").as_bytes();
        let ep_spec = classify::input_endpoint_spec(&sh_c, c_ctx, &cp).expect("input_endpoint_spec");
        let c_tag = sh_c.hash_tag();
        let c_ntt_ep = NttTables::new(ep_spec.enc_log());
        let make_ep = || -> crate::pcs::CommittedZk {
            let mut rng = ZkRng::new(0xE1C2, b"hf-ep");
            let params = ep_spec.params();
            let n = params.cols();
            let first_mask = ep_spec.data_rows();
            let mut data = vec![Fp::ZERO; ep_spec.commitment_rows() * n];
            data[..honest_c.in_plane.len()].copy_from_slice(&honest_c.in_plane);
            for x in &mut data[first_mask * n..] {
                *x = rng.fp();
            }
            let mut cm = crate::pcs::commit_zk_owned_tagged(&params, data, &c_ntt_ep, &ZkOpts::standard(&params), &mut rng, &c_tag);
            cm.mask_rows = vec![first_mask, first_mask + 1];
            cm.prox_mask_row = Some(first_mask + 2);
            cm
        };
        let ep_root = make_ep().commitment().root;
        let c_st = classify::ClassifyRunStatement::new(
            RunShape::new(sh_c.clone(), l_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC).expect("RunShape"),
            c_ctx,
            c_blocks.iter().map(|b| b.digest()).collect(),
            &c_model,
            &c_bound,
            &c_policy,
            n_content,
            tio::Tier::R1_MVP,
            ep_root,
            honest_c.out_values.verdict,
        )
        .expect("ClassifyRunStatement");
        let c_ntt = NttTables::new(c_st.ntt_log());

        let run_classify = |hf_on: bool| -> (Vec<Vec<u8>>, [u8; 32], u64, [u64; 8], [u64; 5]) {
            crate::zk::set_host_fast_for_test(Some(hf_on));
            let hb = crate::zk::host_fast_hits_for_test();
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let mut rng = ZkRng::new(0xC1A7, b"hf-classify");
            let mut tr = c_st.transcript().expect("classify transcript");
            let binding = tr.state();
            let mut segs = Vec::with_capacity(l_c + 2);

            let start = pos_tag(&tr);
            let in_lay = stage_in_c::layout(&sh_c, &cp);
            let b0 = c_st.boundary_spec(0).expect("b0");
            let inp = stage_in_c::prove(
                &in_lay,
                &cp,
                &c_tables,
                honest_c.stage_in.clone(),
                &b0,
                &honest_c.b_in,
                make_ep(),
                &c_ntt,
                &mut rng,
                &mut tr,
                &c_tag,
            )
            .expect("stage_in_c::prove");
            let end = pos_tag(&tr);
            segs.push(c_st.in_geom(&in_lay).encode(&inp.seg, &binding, &start, &end).expect("encode IN-C"));
            let mut pending = inp.pending_b;
            let mut prev = (b0, inp.b_owner);

            for k in 0..l_c {
                let mut ph = super::timing::Phases::start();
                let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
                let start = pos_tag(&tr);
                tr.absorb_u64(b"pb-run-stage", (k + 1) as u64);
                tr.absorb(b"pb-run-block", &c_st.block_digests[k]);
                let spec = c_st.boundary_spec(k + 1).expect("bspec");
                let words: Vec<Fp> = honest_c.planes[k].iter().map(|x| Fp::from_i64(i64::from(*x))).collect();
                let cur = boundary::prepare(&spec, &words, &c_ntt, &mut rng, &c_tag).expect("boundary::prepare");
                protocol::absorb_root(&mut tr, b"B", &cur.root(), spec.commitment_rows(), spec.log_n());
                let lay = c_st.block_layout(k).expect("block_layout");
                let ssh = c_st.stage_shape(k).expect("stage_shape");
                let wit = copy(honest_c.witnesses[k].as_ref().expect("block witness"));
                let core = protocol::prove_core(
                    &ssh,
                    &lay,
                    &c_blocks[k],
                    wit,
                    [prev.1.data(), cur.data()],
                    &c_ntt,
                    &mut rng,
                    &mut tr,
                    &mut ph,
                    &mut phases,
                    &mut tick,
                )
                .expect("classify block prove_core");
                let [ic, oc] = core.io_claims;
                let mut claims = std::mem::take(&mut pending);
                claims.extend(ic);
                let (pspec, powner) = prev;
                let in_open = powner.into_opening(&pspec, &claims, &mut tr).expect("classify boundary into_opening");
                pending = oc;
                let end = pos_tag(&tr);
                let seg = wire::Segment { b6b_open: None,
                    b_root: Some(cur.root()),
                    a_root: core.a_root,
                    h_root: core.h_root,
                    mask_root: core.mask_root,
                    slots: core.slots,
                    mask_open: core.mask_open,
                    a_open: core.a_open,
                    h_open: core.h_open,
                    in_open,
                    out_open: None,
                };
                segs.push(
                    wire::encode_segment(&seg, &lay, c_st.block_geom(k).expect("block_geom"), &binding, &start, &end)
                        .expect("encode block segment"),
                );
                prev = (spec, cur);
            }

            let start = pos_tag(&tr);
            let out_lay = stage_out_c::layout(&sh_c, &cp);
            let (bspec, bowner) = prev;
            let outp = stage_out_c::prove(
                &out_lay,
                &cp,
                &c_tables,
                honest_c.stage_out.clone(),
                c_st.verdict(),
                &bspec,
                bowner,
                pending,
                (l_c + 1) as u64,
                &c_ntt,
                &mut rng,
                &mut tr,
                &c_tag,
            )
            .expect("stage_out_c::prove");
            let end = pos_tag(&tr);
            segs.push(
                c_st.out_geom(&out_lay)
                    .expect("out_geom")
                    .encode(&outp.seg, &binding, &start, &end)
                    .expect("encode OUT-C"),
            );
            let ha = crate::zk::host_fast_hits_for_test();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            (
                segs,
                tr.state(),
                tr.counter(),
                std::array::from_fn(|i| ha[i] - hb[i]),
                std::array::from_fn(|i| fba[i] - fbb[i]),
            )
        };

        let (cs0, cst0, ccnt0, ch0, cfb0) = run_classify(false);
        let (cs1, cst1, ccnt1, ch1, cfb1) = run_classify(true);
        assert_eq!(ch0, [0; 8], "classifier hf0 unexpectedly hit host-fast");
        assert_eq!(cfb0, [0; 5], "classifier hf0 unexpected fallbacks: {cfb0:?}");
        assert_eq!(cfb1, [0; 5], "classifier hf1 unexpected fallbacks: {cfb1:?}");
        assert!(ch1.iter().sum::<u64>() > 0, "classifier hf1 expected host-fast hits > 0");
        assert_eq!(cs1, cs0, "classifier full wire segments differ (hf1 vs hf0)");
        assert_eq!((cst1, ccnt1), (cst0, ccnt0), "classifier final transcript state/counter differ (hf1 vs hf0)");
        classify_run::verify_classify_run(&c_st, &c_blocks, &c_bound, &cs1, VerifierPolicy { min_whole_run_bits: 93 })
            .expect("verify_classify_run hf1");
        eprintln!(
            "HOST-FAST [stage_in_c + blocks + stage_out_c]: hf0 == hf1 ({:?} B, hits={ch1:?}, fallbacks={cfb1:?}) + verified",
            cs1.iter().map(|s| s.len()).collect::<Vec<_>>()
        );
    }
}

/// **[HOST-FAST M1] Direct GPU differential tests for all 7 `k_tab_pub_gen` kinds,
/// `SC_SS`/`SC_SSM`/`SC_RS` `direct_total`, and `direct = true` `SlotKind::Private`
/// through `MetalRounds` with `defer = true` prelude + `recover_one(Some(unmasked_claim))`.**
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "HOST-FAST: Metal GPU test; run by name on a Mac, HL_GPU_REQUIRED=1"]
fn host_fast_m1_pub_gen_all_7_kinds_and_direct_total_gpu() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    use super::accuracy_groups::Group;
    use super::accuracy_precision::{BaseShifts, Stack};
    use super::accuracy_public::{AccuracyPublic, Geometry, Multipliers};
    use super::accuracy_tables::silu_table;
    use super::argument::{Acc, Ctx, Points, ProverData, PubGen, Side, SlotProof};

    struct Reset {
        prev_hf: Option<bool>,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            super::argument::set_device_tables_for_test(None);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(false)),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    std::env::set_var("HL_GPU", "1");

    // ---- Part 1: All 7 k_tab_pub_gen kinds (defer = false AND defer = true) ----
    // Padded shape with non-trivial row, col, hidden, and GQA head padding:
    // tokens=24 (t_pad=32), width=48 (d_pad=64), hidden=6 (f_pad=8),
    // q_heads=6, kv_heads=2 (h_pad=8, per=4, group=3, padded head slots {3, 7}), head_dim=8.
    let sh_pad = Shape::new("HOST-FAST M1 pad", "host-fast-m1-pad", 24, 48, 6, 6, 8, 2, 8, 8, 9, 13, None, None, None, None)
        .expect("M1 padded shape");
    let m_acc = Multipliers {
        q: vec![1; 48],
        k: vec![1; 16],
        v: vec![1; 16],
        o: vec![1; 48],
        g: vec![1; 6],
        u: vec![1; 6],
        d: vec![1; 48],
    };
    let groups = vec![Group { e_in: -4, e_out: -13 }, Group { e_in: -1, e_out: -11 }];
    let act_tables = groups.iter().map(|g| silu_table(g.e_in, g.e_out, 12).unwrap()).collect();
    let acc_pub = AccuracyPublic::new(
        Stack::LowH24,
        Geometry { width: 48, query_width: 48, kv_width: 16, hidden: 6 },
        BaseShifts { norm_tn: 10, qkv: 8, score: 6, pv: 9, ao: 7, gate: 8, up: 0, product: 14, down: 6 },
        (-3, -11),
        m_acc,
        groups,
        vec![0, 1, 0, 1, 0, 1],
        act_tables,
    )
    .expect("M1 AccuracyPublic");

    let lift_ref = |ind: &[i64], rep: usize| -> Vec<Fp2> {
        (0..ind.len() * rep).map(|x| Fp2::from_i64(ind[x / rep])).collect()
    };
    let check_pub_gen = |label: &str, gen: &PubGen, want_ref: &[Fp2]| {
        let want_cpu = gen.to_vec();
        assert_eq!(want_cpu.as_slice(), want_ref, "M1 PubGen::to_vec {label} != baseline reference");
        for defer in [false, true] {
            let mut mt = crate::gpu::MetalTables::new(1, gen.len()).expect("MetalTables::new");
            // Pre-fill with non-zero garbage to prove k_tab_pub_gen writes every zero & c1 = 0 word
            mt.tables_mut()[0].fill(Fp2::new(Fp::new(0xDEAD_BEEF), Fp::new(0xCAFE_BABE)));
            assert!(super::argument::plan_pub_gen_on(&mut mt, 0, gen), "M1 plan_pub_gen_on failed for {label}");
            let taken = mt.build_planned([&[]; 4], &[true], defer, false, |_| {}).expect("M1 build_planned");
            assert!(taken, "M1 build_planned returned false for {label} defer={defer}");
            assert_eq!(mt.base_checked(), Some(true), "M1 base_checked != Some(true) for {label} defer={defer}");
            if defer {
                assert!(mt.deferred(), "M1 expected deferred pending build for {label}");
                mt.flush().expect("M1 flush deferred pub_gen");
            }
            assert!(!mt.deferred(), "M1 expected no pending build for {label} defer={defer}");
            let got = mt.to_vecs();
            assert_eq!(got.len(), 1);
            assert_eq!(got[0], want_cpu, "M1 GPU {label} defer={defer} != PubGen::to_vec");
            assert_eq!(got[0].as_slice(), want_ref, "M1 GPU {label} defer={defer} != baseline reference");
        }
    };

    let per = sh_pad.slots_per_kv_group();
    let group = sh_pad.q_heads / sh_pad.kv_heads;
    let ind_t = super::pad::indicator_table(&sh_pad, Dom::T);
    let ind_d = super::pad::indicator_table(&sh_pad, Dom::D);
    let ind_q = super::pad::indicator_table(&sh_pad, Dom::Q);
    let ind_ht = super::pad::indicator_table(&sh_pad, Dom::Ht);
    let ind_s = super::pad::indicator_table(&sh_pad, Dom::S);

    // 1. Box (shift = 0 and shift > 0 lifted domain)
    check_pub_gen(
        "Box(shift=0, Dom::D)",
        &PubGen::BoxSupp { len: sh_pad.size(Dom::D), shift: 0, rows_live: sh_pad.tokens, cols_live: sh_pad.width, row_stride: sh_pad.d_pad },
        &lift_ref(&ind_d, 1),
    );
    check_pub_gen(
        "Box(shift=6, Dom::T lifted into Dom::D)",
        &PubGen::BoxSupp { len: sh_pad.size(Dom::D), shift: 6, rows_live: 1, cols_live: sh_pad.tokens, row_stride: sh_pad.size(Dom::T) },
        &lift_ref(&ind_t, sh_pad.size(Dom::D) / sh_pad.size(Dom::T)),
    );
    check_pub_gen(
        "Box(shift=2, Dom::D lifted x4)",
        &PubGen::BoxSupp { len: sh_pad.size(Dom::D) * 4, shift: 2, rows_live: sh_pad.tokens, cols_live: sh_pad.width, row_stride: sh_pad.d_pad },
        &lift_ref(&ind_d, 4),
    );
    // 2. GroupCol
    let group_ids: Vec<u32> = acc_pub.group_ids()[..sh_pad.hidden].iter().map(|&g| g as u32).collect();
    let ref_gc = super::accuracy_act::group_column(&sh_pad, &acc_pub).expect("group_column ref");
    check_pub_gen(
        "GroupCol(Dom::F)",
        &PubGen::GroupCol { len: sh_pad.size(Dom::F), rows_live: sh_pad.tokens, cols_live: sh_pad.hidden, row_stride: sh_pad.f_pad, group_ids },
        &ref_gc,
    );
    // 3. Causal
    let ref_causal = super::argument::causal_mask_at(&sh_pad);
    check_pub_gen(
        "Causal(Dom::S)",
        &PubGen::CausalMask { len: sh_pad.size(Dom::S), t_pad: sh_pad.t_pad },
        &ref_causal,
    );
    // 4. Repeat (including negative values mapped mod P)
    let gamma_i64: Vec<i64> = (0..64i64)
        .map(|i| match i {
            0 => -128,
            1 => -1,
            2 => 0,
            3 => 1,
            4 => 127,
            5 => -32_768,
            6 => 32_767,
            7 => -1_000_000,
            _ => (i * 37 - 1111),
        })
        .collect();
    let gamma_words: Vec<u64> = gamma_i64.iter().map(|&v| Fp::from_i64(v).0).collect();
    let ref_repeat: Vec<Fp2> = (0..2048).map(|x| Fp2::from_i64(gamma_i64[x % gamma_i64.len()])).collect();
    check_pub_gen(
        "Repeat(signed mod P)",
        &PubGen::GammaRepeat { len: 2048, vals: gamma_words },
        &ref_repeat,
    );
    // 5. HeadQ (shift = 0 and shift > 0)
    check_pub_gen(
        "HeadQ(shift=0, Dom::Q)",
        &PubGen::HeadSupp { len: sh_pad.size(Dom::Q), shift: 0, mode: 0, tokens: sh_pad.tokens, h_pad: sh_pad.h_pad, per, group, stride: sh_pad.head_dim },
        &lift_ref(&ind_q, 1),
    );
    check_pub_gen(
        "HeadQ(shift=2, Dom::Q lifted x4)",
        &PubGen::HeadSupp { len: sh_pad.size(Dom::Q) * 4, shift: 2, mode: 0, tokens: sh_pad.tokens, h_pad: sh_pad.h_pad, per, group, stride: sh_pad.head_dim },
        &lift_ref(&ind_q, 4),
    );
    // 6. HeadHt (shift = 0 and shift = 5 lifted into Dom::S)
    check_pub_gen(
        "HeadHt(shift=0, Dom::Ht)",
        &PubGen::HeadSupp { len: sh_pad.size(Dom::Ht), shift: 0, mode: 1, tokens: sh_pad.tokens, h_pad: sh_pad.h_pad, per, group, stride: sh_pad.t_pad },
        &lift_ref(&ind_ht, 1),
    );
    check_pub_gen(
        "HeadHt(shift=5, Dom::Ht lifted into Dom::S)",
        &PubGen::HeadSupp { len: sh_pad.size(Dom::S), shift: 5, mode: 1, tokens: sh_pad.tokens, h_pad: sh_pad.h_pad, per, group, stride: sh_pad.t_pad },
        &lift_ref(&ind_ht, sh_pad.size(Dom::S) / sh_pad.size(Dom::Ht)),
    );
    // 7. HeadS (shift = 0 and shift > 0)
    check_pub_gen(
        "HeadS(shift=0, Dom::S)",
        &PubGen::HeadSupp { len: sh_pad.size(Dom::S), shift: 0, mode: 2, tokens: sh_pad.tokens, h_pad: sh_pad.h_pad, per, group, stride: sh_pad.t_pad },
        &lift_ref(&ind_s, 1),
    );
    check_pub_gen(
        "HeadS(shift=1, Dom::S lifted x2)",
        &PubGen::HeadSupp { len: sh_pad.size(Dom::S) * 2, shift: 1, mode: 2, tokens: sh_pad.tokens, h_pad: sh_pad.h_pad, per, group, stride: sh_pad.t_pad },
        &lift_ref(&ind_s, 2),
    );

    // ---- Part 2: Direct differential test of SC_SS, SC_SSM, SC_RS direct_total ----
    // Both supp.is_some() (sh_pad) and supp.is_none() (Shape::toy()), with arbitrary non-zero
    // garbage injected in padded rows/cols/heads AND upper-triangle j > t.
    let mut prng = 0x2026_1123_4D31_0002u64;
    let mut next_nz_fp = || -> Fp {
        prng ^= prng << 13;
        prng ^= prng >> 7;
        prng ^= prng << 17;
        let w = (prng % (crate::field::P - 1)) + 1;
        Fp(w)
    };
    for (sh, want_supp) in [(&sh_pad, true), (&Shape::toy(), false)] {
        let lay = Layout::for_shape(sh).expect("layout");
        let (public, ff, _) = super::grow_tests::tame_case(sh);
        let a_data: Vec<Fp> = (0..lay.a_rows * lay.n()).map(|_| next_nz_fp()).collect();
        let ctx = Ctx {
            accuracy: None,
            lay: &lay,
            public: &public,
            ff: &ff,
            alpha: Fp2::new(Fp::new(11), Fp::new(13)),
            beta: Fp2::new(Fp::new(17), Fp::new(19)),
            g_u8: Fp2::new(Fp::new(23), Fp::new(29)),
            g_exp: Fp2::new(Fp::new(31), Fp::new(37)),
            g_act: Fp2::new(Fp::new(41), Fp::new(43)),
            g_dd: Fp2::new(Fp::new(47), Fp::new(53)),
        };
        let pd = ProverData { data: [&a_data, &[], &[], &[]], masks: &[] };
        for slot in [SC_SS, SC_SSM, SC_RS] {
            let mut tr_ref = Transcript::new(b"host-fast-m1-direct-total");
            tr_ref.absorb_u64(b"slot", slot as u64);
            let mut tr_fast = Transcript::clone_state(&tr_ref);
            let mut pts_ref = Points::default();
            pts_ref.pub_gen_prove = false;
            let mut pts_fast = Points::default();
            pts_fast.pub_gen_prove = true;

            let mut def_ref = super::argument::define(slot, &ctx, &mut pts_ref, &mut tr_ref).expect("define ref");
            let def_fast = super::argument::define(slot, &ctx, &mut pts_fast, &mut tr_fast).expect("define fast");
            let expected_tabs = match slot {
                SC_SS | SC_SSM => if want_supp { 3 } else { 2 },
                SC_RS => if want_supp { 5 } else { 4 },
                _ => unreachable!(),
            };
            assert_eq!(def_ref.tabs.len(), expected_tabs, "M1 slot {slot} supp tab count mismatch");
            assert!(def_fast.direct_total.is_some(), "M1 slot {slot} missing direct_total");
            let n = sh.slots()[slot].0;
            let tables_ref = super::argument::build_tables_at(&mut def_ref.tabs, n, &pd, super::argument::TABLES_PAR_MIN);
            let want = super::argument::total_at(&tables_ref, &def_ref.poly, super::argument::TOTAL_PAR_MIN);
            let got = (def_fast.direct_total.as_ref().expect("direct_total"))(&pd);
            assert_ne!(want, Fp2::ZERO, "M1 direct_total fixture must be non-vacuous");
            assert_eq!(got, want, "M1 direct_total != total(&tables, &poly) slot={slot} shape={} want_supp={want_supp}", sh.name);
        }
    }

    // ---- Part 3: SlotKind::Private (SC_RS) with direct = true through MetalRounds ----
    // n = 16, 5 tables -> 5 << 16 = 327,680 > 262,144 (METAL_DIRECT_MIN), with 2 PubGen tables
    // (CausalMask + HeadSupp mode 2), defer = true prelude + recover_one(Some(unmasked_claim)).
    let sh_m1 = Shape::new(
        "HOST-FAST M1 direct-private",
        "host-fast-m1-direct-private",
        50, 48, 48, 12, 8, 4, 10, 4, 9, 9, None, None, None, None,
    )
    .expect("M1 direct-private shape");
    let lay_m1 = Layout::for_shape(&sh_m1).expect("M1 layout");
    let (pub_m1, ff_m1, _) = super::grow_tests::tame_case(&sh_m1);
    let a_m1: Vec<Fp> = (0..lay_m1.a_rows * lay_m1.n()).map(|_| next_nz_fp()).collect();
    assert!(
        a_m1.len() <= (1usize << 22),
        "M1 a_data ({}) must fit under TAB_VIEW_MAX_WORDS so A12 builds on GPU",
        a_m1.len()
    );
    let mut mrng = ZkRng::new(0x2026_1123_0001_0003, b"host-fast-m1-masks");
    let masks_m1: Vec<crate::sumcheck::CfsMask> = sh_m1
        .slots()
        .iter()
        .map(|&(main, ext, deg)| crate::sumcheck::CfsMask::random(&mut mrng, main + ext, deg))
        .collect();
    let ctx_m1 = Ctx {
        accuracy: None,
        lay: &lay_m1,
        public: &pub_m1,
        ff: &ff_m1,
        alpha: Fp2::new(Fp::new(11), Fp::new(13)),
        beta: Fp2::new(Fp::new(17), Fp::new(19)),
        g_u8: Fp2::new(Fp::new(23), Fp::new(29)),
        g_exp: Fp2::new(Fp::new(31), Fp::new(37)),
        g_act: Fp2::new(Fp::new(41), Fp::new(43)),
        g_dd: Fp2::new(Fp::new(47), Fp::new(53)),
    };

    let run_sc_rs = |hf_on: bool| -> (SlotProof, [u8; 32], u64, Fp2, [u64; 8], [u64; 5], [u64; 8]) {
        crate::zk::set_host_fast_for_test(Some(hf_on));
        super::argument::set_device_tables_for_test(Some(super::argument::DT_DEVICE));
        let hb = crate::zk::host_fast_hits_for_test();
        let fbb = crate::zk::host_fast_fallbacks_for_test();
        let tbb = crate::gpu::MetalTables::build_stats();

        let mut tr = Transcript::new(b"host-fast-m1-sc-rs-direct");
        let mut twin = Transcript::clone_state(&tr);
        let mut ipts = super::slot_ir::IrPoints::default();
        let ir = super::slot_ir::build_slot_ir(SC_RS, &ctx_m1, &mut ipts, &mut twin).expect("SC_RS slot_ir");
        let mut pts = Points::default();
        pts.pub_gen_prove = hf_on;
        let mut def = super::argument::define(SC_RS, &ctx_m1, &mut pts, &mut tr).expect("define SC_RS");
        let n = sh_m1.slots()[SC_RS].0;
        assert_eq!(n, 16);
        assert_eq!(def.tabs.len(), 5);
        assert!((def.tabs.len() << n) > (1usize << 18), "SC_RS must exceed METAL_DIRECT_MIN");
        assert!(
            ir.tables.len() == def.tabs.len() && super::metal_slot::ir_matches_closure(&ir, &*def.poly, SC_RS),
            "SC_RS IR must match closure"
        );
        let (k0, k1, cf, base) = super::metal_slot::msl_round_kernels(&ir);
        def.metal = Some((format!("{k0}\n{k1}"), cf, base));

        let mut acc = Acc::default();
        acc.cs = vec![Fp2::ONE; SC_RS];
        acc.scalars = vec![Fp2::ZERO; SC_RS];
        let mut side = Side::Prove {
            pd: ProverData { data: [&a_m1, &[], &[], &[]], masks: &masks_m1 },
            out: Vec::new(),
        };
        super::argument::run_slot(&mut side, &mut acc, def, &mut tr).expect("run_slot SC_RS");
        let sp = match side {
            Side::Prove { mut out, .. } => out.pop().expect("SlotProof"),
            Side::Verify { .. } => unreachable!(),
        };
        let ha = crate::zk::host_fast_hits_for_test();
        let fba = crate::zk::host_fast_fallbacks_for_test();
        let tba = crate::gpu::MetalTables::build_stats();
        (
            sp,
            tr.state(),
            tr.counter(),
            acc.fs[0].value,
            std::array::from_fn(|i| ha[i] - hb[i]),
            std::array::from_fn(|i| fba[i] - fbb[i]),
            std::array::from_fn(|i| tba[i] - tbb[i]),
        )
    };

    let (sp0, st0, cnt0, gv0, h0, fb0, _tb0) = run_sc_rs(false);
    let (sp1, st1, cnt1, gv1, h1, fb1, tb1) = run_sc_rs(true);
    assert_eq!(h0, [0; 8], "M1 SC_RS hf0 must not record host-fast hits");
    assert_eq!(fb0, [0; 5], "M1 SC_RS hf0 unexpected fallbacks: {fb0:?}");
    assert_eq!(fb1, [0; 5], "M1 SC_RS hf1 unexpected fallbacks: {fb1:?}");
    assert_eq!(h1[crate::zk::HF_H6_GPU_PUB_GEN], 2, "M1 SC_RS hf1 expected 2 GPU pub_gen tables (Causal + HeadS), got {h1:?}");
    assert_eq!(h1[crate::zk::HF_H6_DIRECT_TOTAL], 1, "M1 SC_RS hf1 expected 1 direct_total hit, got {h1:?}");
    assert!(tb1[6] >= 1, "M1 SC_RS hf1 expected deferred A12 prelude build, got build_stats delta {tb1:?}");
    assert_eq!(sp1.scalar, sp0.scalar, "M1 SC_RS scalar mismatch (direct=true vs false)");
    assert_eq!(sp1.terms, sp0.terms, "M1 SC_RS terms mismatch (direct=true vs false)");
    assert_eq!(sp1.sc.rounds, sp0.sc.rounds, "M1 SC_RS rounds mismatch (direct=true vs false)");
    assert_eq!((st1, cnt1), (st0, cnt0), "M1 SC_RS transcript mismatch (direct=true vs false)");
    assert_eq!(gv1, gv0, "M1 SC_RS mask eval functional mismatch");

    // Verify Side::Verify accepts the direct-path SlotProof identically
    let mut tr_v = Transcript::new(b"host-fast-m1-sc-rs-direct");
    let mut pts_v = Points::default();
    let def_v = super::argument::define(SC_RS, &ctx_m1, &mut pts_v, &mut tr_v).expect("verify define SC_RS");
    let mut slots_v = vec![SlotProof::default(); SC_RS];
    slots_v.push(sp1);
    let mut acc_v = Acc::default();
    acc_v.cs = vec![Fp2::ONE; SC_RS];
    acc_v.scalars = vec![Fp2::ZERO; SC_RS];
    let mut side_v = Side::Verify { slots: &slots_v };
    super::argument::run_slot(&mut side_v, &mut acc_v, def_v, &mut tr_v).expect("Side::Verify SC_RS");
    assert_eq!((tr_v.state(), tr_v.counter()), (st1, cnt1), "M1 SC_RS verifier transcript mismatch");
    assert_eq!(acc_v.fs[0].value, gv1, "M1 SC_RS verifier mask functional mismatch");
    eprintln!(
        "HOST-FAST M1: all 7 PubGen kinds (sync+defer), SC_SS/SSM/RS direct_total (supp+nosupp), and SC_RS direct=true MetalRounds PASS (hits={h1:?}, deferred_builds={})",
        tb1[6]
    );
}

/// **[HOST-FAST M3] Flag-matrix parity on W16R2 rung (`96e4f0b6`):**
/// verifies `hf1` matches `W16R2_RUNG_GOLDEN` with zero fallbacks under
/// `HL_A27_FOLD=0` (with `sc0` and `sc1`), `HL_METAL_BATCH=0` (unbatched),
/// and `HL_METAL_DEVICE_TABLES=host` / `sync`.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "HOST-FAST: toggles Metal env flags; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn host_fast_m3_flag_matrix_golden() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    struct Reset {
        prev_hf: Option<bool>,
        prev_sc: Option<bool>,
        prev_a27: Option<bool>,
        prev_batch: Option<bool>,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            crate::gpu::metal_set_sc_chain_fast_for_test(self.prev_sc);
            crate::gpu::metal_set_a27_fold_for_test(self.prev_a27);
            crate::gpu::metal_set_batch_for_test(self.prev_batch);
            super::argument::set_device_tables_for_test(None);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(false)),
        prev_sc: crate::gpu::metal_set_sc_chain_fast_for_test(None),
        prev_a27: crate::gpu::metal_set_a27_fold_for_test(None),
        prev_batch: crate::gpu::metal_set_batch_for_test(None),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu0 = seeded_digest(&sh, &blk, copy(&w));
    assert!(cpu0.starts_with(W16R2_RUNG_GOLDEN), "W16R2 rung CPU baseline moved: {cpu0}");

    std::env::set_var("HL_GPU", "1");
    crate::zk::set_host_fast_for_test(Some(true));
    let matrix = [
        ("a27_fold=0+sc0", false, true, super::argument::DT_DEVICE, false, true),
        ("a27_fold=0+sc1", false, true, super::argument::DT_DEVICE, true, true),
        ("batch=0+dt_device", true, false, super::argument::DT_DEVICE, false, true),
        ("dt_host", true, true, super::argument::DT_HOST, false, false),
        ("dt_sync", true, true, super::argument::DT_SYNC, false, true),
        ("batch=0+dt_sync", true, false, super::argument::DT_SYNC, false, true),
    ];
    for (label, a27, batch, dt, sc, expect_gpu_pub_gen) in matrix {
        crate::gpu::metal_set_a27_fold_for_test(Some(a27));
        crate::gpu::metal_set_batch_for_test(Some(batch));
        super::argument::set_device_tables_for_test(Some(dt));
        crate::gpu::metal_set_sc_chain_fast_for_test(Some(sc));

        let hb = crate::zk::host_fast_hits_for_test();
        let fbb = crate::zk::host_fast_fallbacks_for_test();
        let d = seeded_digest(&sh, &blk, copy(&w));
        let ha = crate::zk::host_fast_hits_for_test();
        let fba = crate::zk::host_fast_fallbacks_for_test();
        let hd: [u64; 8] = std::array::from_fn(|i| ha[i] - hb[i]);
        let fbd: [u64; 5] = std::array::from_fn(|i| fba[i] - fbb[i]);

        assert_eq!(d, cpu0, "M3 flag matrix [{label}] digest != CPU golden");
        assert!(d.starts_with(W16R2_RUNG_GOLDEN), "M3 flag matrix [{label}] digest != {W16R2_RUNG_GOLDEN}: {d}");
        assert_eq!(fbd, [0; 5], "M3 flag matrix [{label}] unexpected fallbacks: {fbd:?}");
        for i in [
            crate::zk::HF_H1_INV_TBL,
            crate::zk::HF_H2_PAR_MASK,
            crate::zk::HF_H3_PAR_RNG16,
            crate::zk::HF_H4_ACC_FOLD,
            crate::zk::HF_H5_PRIV_FOLD,
            crate::zk::HF_H6_CPU_PUB_GEN,
        ] {
            assert!(hd[i] > 0, "M3 flag matrix [{label}] expected hit counter {i} > 0, got {hd:?}");
        }
        if expect_gpu_pub_gen {
            assert!(hd[crate::zk::HF_H6_GPU_PUB_GEN] > 0, "M3 flag matrix [{label}] expected GPU pub_gen > 0, got {hd:?}");
        } else {
            assert_eq!(hd[crate::zk::HF_H6_GPU_PUB_GEN], 0, "M3 flag matrix [{label}] dt_host must not hit GPU pub_gen");
        }
        eprintln!("HOST-FAST M3 [{label}]: digest {} (golden); hits={hd:?} fallbacks={fbd:?}", &d[..8]);
    }
}

/// **[HOST-FAST M1] Default (non-ignored, non-feature-gated) CPU proof-level parity test:**
/// runs `seeded_digest` on `W16R2_RUNG_H24`, legacy `Shape::toy()`, and `R13_RUNG_H24` with
/// `HL_HOST_FAST` off and on under `host_fast_test_lock()`, asserting bit-for-bit equal digests
/// (matching `W16R2_RUNG_GOLDEN` `96e4f0b6`) and non-zero hit deltas for every component reached
/// on the CPU path (`H1..H5` and CPU `PubGen`; `H3` on W16R2, `H4` on W16R2/R13).
#[test]
fn host_fast_cpu_w16r2_rung_and_toy_parity_default() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    struct Reset(Option<bool>);
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.0);
        }
    }
    let _guard = Reset(crate::zk::set_host_fast_for_test(Some(false)));
    let gpu_on = crate::gpu::enabled();

    // 1. W16R2_RUNG_H24 (hits H1, H2, H3, H4, H5, and H6 CPU PubGen on CPU builds)
    {
        let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
        crate::zk::set_host_fast_for_test(Some(false));
        let d_off = seeded_digest(&sh, &blk, copy(&w));
        assert!(d_off.starts_with(W16R2_RUNG_GOLDEN), "W16R2 rung hf0 digest moved: {d_off}");

        crate::zk::set_host_fast_for_test(Some(true));
        let hb = crate::zk::host_fast_hits_for_test();
        let w2_hb = crate::zk::host_fast_w2_hits_for_test();
        let d_on = seeded_digest(&sh, &blk, copy(&w));
        let ha = crate::zk::host_fast_hits_for_test();
        let w2_ha = crate::zk::host_fast_w2_hits_for_test();
        let hd: [u64; 8] = std::array::from_fn(|i| ha[i].saturating_sub(hb[i]));
        let w2_hd: [u64; 10] = std::array::from_fn(|i| w2_ha[i].saturating_sub(w2_hb[i]));
        assert_eq!(d_on, d_off, "W16R2 rung hf1 digest differs from hf0");
        assert!(d_on.starts_with(W16R2_RUNG_GOLDEN), "W16R2 rung hf1 digest != golden: {d_on}");
        for i in [
            crate::zk::HF_H1_INV_TBL,
            crate::zk::HF_H2_PAR_MASK,
            crate::zk::HF_H4_ACC_FOLD,
            crate::zk::HF_H5_PRIV_FOLD,
        ] {
            assert!(hd[i] > 0, "W16R2 rung default parity expected hit counter {i} > 0, got {hd:?}");
        }
        if crate::zk::host_fast_w2_on() {
            assert!(
                hd[crate::zk::HF_H3_PAR_RNG16] > 0 || w2_hd[crate::zk::HF_W2_FLAT_W16] > 0,
                "W16R2 rung default parity expected H3 or W2-3 flat W16 > 0, got h1={hd:?} w2={w2_hd:?}"
            );
        } else {
            assert!(hd[crate::zk::HF_H3_PAR_RNG16] > 0, "W16R2 rung default parity expected hit counter H3 > 0, got {hd:?}");
        }
        if !gpu_on {
            assert!(hd[crate::zk::HF_H6_CPU_PUB_GEN] > 0, "W16R2 rung CPU parity expected H6 CPU PubGen > 0, got {hd:?}");
        } else {
            assert!(
                hd[crate::zk::HF_H6_CPU_PUB_GEN] + hd[crate::zk::HF_H6_GPU_PUB_GEN] > 0,
                "W16R2 rung parity expected H6 PubGen > 0, got {hd:?}"
            );
        }
    }

    // 2. Legacy Shape::toy() (exercises non-ACT3 legacy H1 exp/act, H2, H5, H6 PubGen)
    {
        let sh = Shape::toy();
        let (public, ff, input) = super::grow_tests::tame_case(&sh);
        let w = super::witness::build_shaped(&sh, &public, &ff, &input).expect("toy witness");
        let blk = BlockPublic::new(public, ff);

        crate::zk::set_host_fast_for_test(Some(false));
        let d_off = seeded_digest(&sh, &blk, copy(&w));

        crate::zk::set_host_fast_for_test(Some(true));
        let hb = crate::zk::host_fast_hits_for_test();
        let d_on = seeded_digest(&sh, &blk, copy(&w));
        let ha = crate::zk::host_fast_hits_for_test();
        let hd: [u64; 8] = std::array::from_fn(|i| ha[i].saturating_sub(hb[i]));
        assert_eq!(d_on, d_off, "Shape::toy() hf1 digest differs from hf0");
        for i in [crate::zk::HF_H1_INV_TBL, crate::zk::HF_H2_PAR_MASK, crate::zk::HF_H5_PRIV_FOLD] {
            assert!(hd[i] > 0, "Shape::toy() parity expected hit counter {i} > 0, got {hd:?}");
        }
        assert!(
            hd[crate::zk::HF_H6_CPU_PUB_GEN] + hd[crate::zk::HF_H6_GPU_PUB_GEN] > 0,
            "Shape::toy() parity expected H6 PubGen > 0, got {hd:?}"
        );
    }

    // 3. R13_RUNG_H24 (exercises R13 argument_accuracy.rs paths on CPU as well)
    {
        let (sh, blk, w) = rung_case(shape::R13_RUNG_H24);
        crate::zk::set_host_fast_for_test(Some(false));
        let d_off = seeded_digest(&sh, &blk, copy(&w));

        crate::zk::set_host_fast_for_test(Some(true));
        let hb = crate::zk::host_fast_hits_for_test();
        let d_on = seeded_digest(&sh, &blk, copy(&w));
        let ha = crate::zk::host_fast_hits_for_test();
        let hd: [u64; 8] = std::array::from_fn(|i| ha[i].saturating_sub(hb[i]));
        assert_eq!(d_on, d_off, "R13_RUNG_H24 hf1 digest differs from hf0");
        for i in [
            crate::zk::HF_H1_INV_TBL,
            crate::zk::HF_H2_PAR_MASK,
            crate::zk::HF_H4_ACC_FOLD,
            crate::zk::HF_H5_PRIV_FOLD,
        ] {
            assert!(hd[i] > 0, "R13_RUNG_H24 parity expected hit counter {i} > 0, got {hd:?}");
        }
        assert!(
            hd[crate::zk::HF_H6_CPU_PUB_GEN] + hd[crate::zk::HF_H6_GPU_PUB_GEN] > 0,
            "R13_RUNG_H24 parity expected H6 PubGen > 0, got {hd:?}"
        );
    }
}

/// **[HOST-FAST M2] Full-size `R13_SHIELD_T128_H24` single-block byte-identity + verifier gate:**
/// proves and verifies a full wire `Receipt` at `R13_SHIELD_T128_H24` on Metal with `hf0` and
/// `hf1`, asserting bit-for-bit identical receipt wire bytes and transcript state/counter,
/// verifier acceptance (`verify_core`), non-zero hits across `H1, H2, H4, H5, H6_GPU, H6_DIRECT_TOTAL`,
/// and zero fallbacks.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "HOST-FAST M2: full R13_SHIELD_T128_H24 block on Metal, toggles HL_GPU and host-fast; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn host_fast_m2_r13_shield_byte_identical() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    struct Reset {
        prev_hf: Option<bool>,
        prev_w2: Option<bool>,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            crate::zk::set_host_fast_w2_for_test(self.prev_w2);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(false)),
        prev_w2: crate::zk::set_host_fast_w2_for_test(Some(false)),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    std::env::set_var("HL_GPU", "1");

    let original = built(shape::R13_SHIELD_T128_H24);
    let (sh, data, public, ff) = super::range16_tests::case(original, 3);
    let mut seed = 0usize;
    let wit = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
        match super::witness::build_accuracy(&sh, &public, &ff, &data, &input) {
            Ok(w) => break w,
            Err(_) if seed < 6 => seed += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let ids = Ids::new(&sh).expect("R13_SHIELD ids");
    let plane = |p: usize| -> Vec<i16> { wit.planes[p].iter().map(|v| i16::try_from(*v).expect("endpoint word")).collect() };
    let (pin, pout) = (plane(ids.at(A_X)), plane(ids.at(A_X2)));
    let blk = BlockPublic::new(public, ff).with_accuracy(data);
    let lay = Layout::for_shape(&sh).expect("R13_SHIELD layout");
    let ntt = NttTables::new(protocol::ntt_log_at(&sh));
    let (exp_eq, owners_eq) = prepare_endpoints(IoSpec::new_shaped(&sh, [0x73; 32], 0, 0).expect("R13_SHIELD IoSpec"), &pin, &pout).expect("R13_SHIELD prepare_endpoints");
    let [ein, eout] = protocol::check_endpoints(&sh, &exp_eq, owners_eq).expect("R13_SHIELD check_endpoints");

    let run_once = |hf_on: bool| -> (Vec<u8>, [u8; 32], u64, [u64; 8], [u64; 5]) {
        crate::zk::set_host_fast_for_test(Some(hf_on));
        let hb = crate::zk::host_fast_hits_for_test();
        let fbb = crate::zk::host_fast_fallbacks_for_test();
        let mut rng = ZkRng::new(0x4F13, b"hf-m2-r13-shield");
        let mut tr = header(&sh, &lay);
        let binding = tr.state();
        let mut ph = super::timing::Phases::start();
        let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
        let core = protocol::prove_core(
            &sh,
            &lay,
            &blk,
            copy(&wit),
            [ein.data.as_slice(), eout.data.as_slice()],
            &ntt,
            &mut rng,
            &mut tr,
            &mut ph,
            &mut phases,
            &mut tick,
        )
        .expect("R13_SHIELD prove_core");
        verify(&sh, &blk, &core).expect("verify_core R13_SHIELD");
        let [ic, oc] = core.io_claims;
        protocol::check_endpoint_opening(&ic, &sh, &tr).expect("check IN");
        let in_open = crate::pcs::open_zk(&ein, &ic, &mut tr);
        protocol::check_endpoint_opening(&oc, &sh, &tr).expect("check OUT");
        let out_open = crate::pcs::open_zk(&eout, &oc, &mut tr);
        let receipt = Receipt {
            a_root: core.a_root,
            h_root: core.h_root,
            mask_root: core.mask_root,
            slots: core.slots,
            mask_open: core.mask_open,
            a_open: core.a_open,
            h_open: core.h_open,
            io_open: [in_open, out_open],
        };
        let bytes = wire::encode(&receipt, &binding, &lay).expect("wire::encode R13_SHIELD");
        let ha = crate::zk::host_fast_hits_for_test();
        let fba = crate::zk::host_fast_fallbacks_for_test();
        (
            bytes,
            tr.state(),
            tr.counter(),
            std::array::from_fn(|i| ha[i] - hb[i]),
            std::array::from_fn(|i| fba[i] - fbb[i]),
        )
    };

    let (b0, s0, c0, h0, fb0) = run_once(false);
    let (b1, s1, c1, h1, fb1) = run_once(true);
    assert_eq!(h0, [0; 8], "R13_SHIELD hf0 must not record host-fast hits, got {h0:?}");
    assert_eq!(fb0, [0; 5], "R13_SHIELD hf0 unexpected fallbacks: {fb0:?}");
    assert_eq!(fb1, [0; 5], "R13_SHIELD hf1 unexpected fallbacks: {fb1:?}");
    for i in [
        crate::zk::HF_H1_INV_TBL,
        crate::zk::HF_H2_PAR_MASK,
        crate::zk::HF_H4_ACC_FOLD,
        crate::zk::HF_H5_PRIV_FOLD,
        crate::zk::HF_H6_GPU_PUB_GEN,
        crate::zk::HF_H6_DIRECT_TOTAL,
    ] {
        assert!(h1[i] > 0, "R13_SHIELD hf1 expected hit counter {i} > 0, got {h1:?}");
    }
    assert_eq!(b1, b0, "R13_SHIELD full wire Receipt bytes differ (hf1 vs hf0)");
    assert_eq!((s1, c1), (s0, c0), "R13_SHIELD transcript state/counter differ (hf1 vs hf0)");
    drop((ein, eout));
    eprintln!("HOST-FAST M2 [R13_SHIELD_T128_H24]: hf0 == hf1 ({} B, hits={h1:?}, fallbacks={fb1:?}) + verified", b1.len());
}

/// **[Quick C3] `w16_histograms_cols` (flat `u32` bins + `for_each_init` pool +
/// direct `LookedCol` iteration) matches `w16_histograms` word-for-word** on a
/// valid W16R2 rung witness, with injected U8 and Range misses (negative values,
/// `2^w`, `i64::MIN`, `i64::MAX`), across all `LookedCol` variants (including
/// wrapping `Term` arithmetic), multi-chunk columns, and empty columns.
#[test]
fn w16_histograms_cols_u32_matches_reference_with_and_without_misses() {
    let (sh, _blk, w) = rung_case(shape::W16R2_RUNG_H24);
    let lay = Layout::for_shape(&sh).unwrap();

    // 1. Valid W16R2 rung witness (0 misses)
    let looked: Vec<(Dom, Vec<Vec<i64>>)> = lay.lookup_doms().iter().map(|d| (*d, protocol::lookup_values(&lay, &w, *d))).collect();
    let built: Vec<(Dom, Vec<Option<Vec<i64>>>)> = lay.lookup_doms().iter().map(|d| (*d, protocol::looked_built(&lay, &w, *d))).collect();
    let views: Vec<(Dom, Vec<protocol::LookedCol<'_>>)> = built.iter().map(|(d, b)| (*d, protocol::looked_cols(&lay, &w, *d, b))).collect();
    let want = protocol::w16_histograms(&lay, &looked);
    let got = protocol::w16_histograms_cols(&lay, &views);
    assert_eq!(got, want, "valid W16R2 rung histograms differ");
    assert_eq!(got.2, 0, "valid W16R2 rung witness must have 0 misses");

    // 2. Witness with injected U8 + Range misses in witness planes
    let mut w_bad = copy(&w);
    let bad_vals = [-1i64, i64::MIN, i64::MAX, U8_LEN as i64, 1i64 << 16, -(1i64 << 20)];
    for (pi, plane) in w_bad.planes.iter_mut().enumerate() {
        if plane.is_empty() {
            continue;
        }
        for (k, &bv) in bad_vals.iter().enumerate() {
            let idx = (pi * 13 + k * 7) % plane.len();
            plane[idx] = bv;
        }
    }
    let looked_bad: Vec<(Dom, Vec<Vec<i64>>)> = lay.lookup_doms().iter().map(|d| (*d, protocol::lookup_values(&lay, &w_bad, *d))).collect();
    let built_bad: Vec<(Dom, Vec<Option<Vec<i64>>>)> = lay.lookup_doms().iter().map(|d| (*d, protocol::looked_built(&lay, &w_bad, *d))).collect();
    let views_bad: Vec<(Dom, Vec<protocol::LookedCol<'_>>)> = built_bad.iter().map(|(d, b)| (*d, protocol::looked_cols(&lay, &w_bad, *d, b))).collect();
    let want_bad = protocol::w16_histograms(&lay, &looked_bad);
    let got_bad = protocol::w16_histograms_cols(&lay, &views_bad);
    assert_eq!(got_bad, want_bad, "mutated W16R2 witness histograms differ");
    assert!(got_bad.2 > 0, "injected misses must be counted");

    // 3. Direct LookedCol variant & miss-semantics test (Words, Term c=1 cst=0, Term c=1 cst!=0,
    //    Term c!=1 with wrapping arithmetic, exact boundaries, multi-chunk > 65536, and empty cols)
    let big_len = (1usize << 16) + 1234;
    let mut big_plane: Vec<i64> = (0..big_len).map(|i| (i % 512) as i64 - 16).collect();
    big_plane[0] = i64::MIN;
    big_plane[1] = i64::MAX;
    big_plane[2] = -1;
    big_plane[3] = 0;
    big_plane[4] = U8_LEN as i64;
    big_plane[5] = (U8_LEN as i64) - 1;
    big_plane[6] = 1i64 << 16;
    big_plane[7] = (1i64 << 16) - 1;
    let empty_plane: Vec<i64> = Vec::new();
    let small_words: Vec<i64> = vec![-5, -1, 0, 1, 255, 256, (1 << 12) - 1, 1 << 12, (1 << 15) - 1, 1 << 15, i64::MIN, i64::MAX];

    let mut syn_views: Vec<(Dom, Vec<protocol::LookedCol<'_>>)> = Vec::new();
    for (di, &dom) in lay.lookup_doms().iter().enumerate() {
        let n_look = lay.lookups(dom).len();
        let cols: Vec<protocol::LookedCol<'_>> = (0..n_look)
            .map(|ci| match (di + ci) % 5 {
                0 => protocol::LookedCol::Words(&small_words),
                1 => protocol::LookedCol::Term { plane: &big_plane, c: 1, cst: 0 },
                2 => protocol::LookedCol::Term { plane: &big_plane, c: 1, cst: 17 },
                3 => protocol::LookedCol::Term { plane: &big_plane, c: -3, cst: 11 },
                _ => protocol::LookedCol::Words(&empty_plane),
            })
            .collect();
        syn_views.push((dom, cols));
    }
    let syn_looked: Vec<(Dom, Vec<Vec<i64>>)> = syn_views.iter().map(|(d, cs)| (*d, cs.iter().map(|c| c.to_vec()).collect())).collect();
    let syn_want = protocol::w16_histograms(&lay, &syn_looked);
    let syn_got = protocol::w16_histograms_cols(&lay, &syn_views);
    assert_eq!(syn_got, syn_want, "synthetic LookedCol variants/misses/multi-chunk/empty cols differ");
    assert!(syn_got.2 > 0, "synthetic stress test must produce misses");

    // 4. Pin U8 miss (bumps bin[0] AND missed) vs Range miss (bumps missed ONLY, never bin[0])
    let widths: Vec<u32> = lay.shape().range_families().iter().map(|f| f.width).collect();
    let mut checked_u8_miss = false;
    let mut checked_rng_miss = false;
    for dom in lay.lookup_doms() {
        let lookups = lay.lookups(dom);
        if let Some(u8_idx) = lookups.iter().position(|l| matches!(l.tag, LkTag::U8)) {
            if !checked_u8_miss {
                let miss_words = [-1i64, U8_LEN as i64, i64::MIN, i64::MAX];
                let cols: Vec<protocol::LookedCol<'_>> = (0..lookups.len())
                    .map(|i| if i == u8_idx { protocol::LookedCol::Words(&miss_words) } else { protocol::LookedCol::Words(&empty_plane) })
                    .collect();
                let (m_u8, m_rng, missed) = protocol::w16_histograms_cols(&lay, &[(dom, cols)]);
                assert_eq!(missed, miss_words.len(), "U8 misses must be counted");
                assert_eq!(m_u8[0], miss_words.len() as u64, "U8 misses must increment bin[0]");
                assert!(m_u8[1..].iter().all(|&x| x == 0), "U8 misses must not touch other bins");
                assert!(m_rng.iter().flatten().all(|&x| x == 0), "U8 misses must not touch range bins");
                checked_u8_miss = true;
            }
        }
        if let Some((rng_idx, w_bits)) = lookups.iter().enumerate().find_map(|(i, l)| match l.tag {
            LkTag::Range(wb) => Some((i, wb)),
            LkTag::U8 => None,
        }) {
            if !checked_rng_miss {
                let lim = 1i64 << w_bits;
                let miss_words = [-1i64, lim, i64::MIN, i64::MAX];
                let cols: Vec<protocol::LookedCol<'_>> = (0..lookups.len())
                    .map(|i| if i == rng_idx { protocol::LookedCol::Words(&miss_words) } else { protocol::LookedCol::Words(&empty_plane) })
                    .collect();
                let (m_u8, m_rng, missed) = protocol::w16_histograms_cols(&lay, &[(dom, cols)]);
                let fam = widths.iter().position(|&wb| wb == w_bits).unwrap();
                assert_eq!(missed, miss_words.len(), "Range misses must be counted");
                assert_eq!(m_rng[fam][0], 0, "Range misses must NOT increment bin[0]");
                assert!(m_rng.iter().flatten().all(|&x| x == 0), "Range misses must not touch any range bin");
                assert!(m_u8.iter().all(|&x| x == 0), "Range misses must not touch U8 bins");
                checked_rng_miss = true;
            }
        }
    }
    assert!(checked_u8_miss && checked_rng_miss, "W16R2 rung must contain both U8 and Range lookups");

    // 5. Completely empty input
    let empty_want = protocol::w16_histograms(&lay, &[]);
    let empty_got = protocol::w16_histograms_cols(&lay, &[]);
    assert_eq!(empty_got, empty_want, "empty looked input differs");
    assert_eq!(empty_got.2, 0);
}

/// **[HOST-FAST-W2 W2-4] Zero-`String` `metal_slot::extract_coefs` matches
/// `msl_round_kernels(&ir).2` word-for-word across all slots of `W16R2_RUNG_H24`,
/// `R13_RUNG_H24`, and `Shape::toy()`, and `slot_topo_key` is deterministic,
/// invariant to non-zero-`c1` challenge changes, and discriminates `pad_on`,
/// `degree`, table base/ext field kind, and `c1.is_zero()`.**
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
fn w2_extract_coefs_matches_msl_round_kernels_and_topo_key_discriminates() {
    use super::argument::Ctx;
    use super::slot_ir::{CoefProv, FieldKind, IrPoints, TableProv};
    use std::collections::HashSet;

    let mut checked_slots = 0usize;
    let mut sample_ir: Option<super::slot_ir::SlotIr> = None;

    let cases: Vec<(Shape, BlockPublic)> = vec![
        {
            let (sh, blk, _) = rung_case(shape::W16R2_RUNG_H24);
            (sh, blk)
        },
        {
            let (sh, blk, _) = rung_case(shape::R13_RUNG_H24);
            (sh, blk)
        },
        {
            let sh = Shape::toy();
            let (public, ff, _) = super::grow_tests::tame_case(&sh);
            (sh, BlockPublic::new(public, ff))
        },
    ];

    for (sh, blk) in &cases {
        let lay = Layout::for_shape(sh).expect("layout");
        let ctx = Ctx {
            accuracy: blk.accuracy(),
            lay: &lay,
            public: blk.attention(),
            ff: blk.feed_forward(),
            alpha: Fp2::new(Fp::new(11), Fp::new(13)),
            beta: Fp2::new(Fp::new(17), Fp::new(19)),
            g_u8: Fp2::new(Fp::new(23), Fp::new(29)),
            g_exp: Fp2::new(Fp::new(31), Fp::new(37)),
            g_act: Fp2::new(Fp::new(41), Fp::new(43)),
            g_dd: Fp2::new(Fp::new(47), Fp::new(53)),
        };
        let mut ipts = IrPoints::default();
        let mut tr = Transcript::new(b"w2-extract-coefs-topo");
        tr.absorb(b"profile", sh.profile.as_bytes());
        let mut keys = HashSet::new();
        for slot in 0..sh.slots().len() {
            let Ok(ir) = super::slot_ir::build_slot_ir(slot, &ctx, &mut ipts, &mut tr) else {
                continue;
            };
            let (_, _, cf_msl, _) = super::metal_slot::msl_round_kernels(&ir);
            let cf_fast = super::metal_slot::extract_coefs(&ir);
            assert_eq!(cf_fast, cf_msl, "{} slot {slot}: extract_coefs != msl_round_kernels.2", sh.name);
            let k1 = super::metal_slot::slot_topo_key(&ir);
            let k2 = super::metal_slot::slot_topo_key(&ir);
            assert_eq!(k1, k2, "{} slot {slot}: slot_topo_key not deterministic", sh.name);
            keys.insert(k1);
            if sh.profile == shape::W16R2_RUNG_H24 && slot == SC_QZC {
                sample_ir = Some(ir);
            }
            checked_slots += 1;
        }
        assert!(keys.len() > 8, "{}: expected distinct topo keys across slots, got {}", sh.name, keys.len());
    }
    assert!(checked_slots >= 50, "expected active slots across 3 shapes checked, got {checked_slots}");

    // Structural discrimination + cross-block challenge invariance on W16R2 SC_QZC
    let ir = sample_ir.expect("W16R2 SC_QZC SlotIr");
    let base_key = super::metal_slot::slot_topo_key(&ir);

    let mut ir_pad = ir.clone();
    ir_pad.pad_on = !ir_pad.pad_on;
    assert_ne!(super::metal_slot::slot_topo_key(&ir_pad), base_key, "slot_topo_key must change when pad_on changes");

    let mut ir_deg = ir.clone();
    ir_deg.degree += 1;
    assert_ne!(super::metal_slot::slot_topo_key(&ir_deg), base_key, "slot_topo_key must change when degree changes");

    let mut ir_tab = ir.clone();
    assert!(!ir_tab.tables.is_empty());
    ir_tab.tables[0].prov = if ir_tab.tables[0].field() == FieldKind::Base {
        TableProv::EqOfChallenges
    } else {
        TableProv::PublicFromShape
    };
    assert_ne!(super::metal_slot::slot_topo_key(&ir_tab), base_key, "slot_topo_key must change when table base/ext kind changes");

    // Challenge c0 change keeping c1.is_zero() unchanged => SAME key (cross-block cache hit);
    // flipping c1.is_zero() => DIFFERENT key (base vs ext MSL codegen!).
    let mut tested_coef = false;
    for ti in 0..ir.terms.len() {
        if !matches!(ir.terms[ti].coef.prov, CoefProv::One | CoefProv::NegOne) {
            let mut ir_same = ir.clone();
            ir_same.terms[ti].coef.value.c0 = ir_same.terms[ti].coef.value.c0.add(Fp::ONE);
            assert_eq!(
                super::metal_slot::slot_topo_key(&ir_same),
                base_key,
                "slot_topo_key must remain equal across challenge value changes with same c1.is_zero()"
            );

            let mut ir_flip = ir.clone();
            ir_flip.terms[ti].coef.value.c1 = if ir_flip.terms[ti].coef.value.c1.is_zero() {
                Fp::ONE
            } else {
                Fp::ZERO
            };
            assert_ne!(
                super::metal_slot::slot_topo_key(&ir_flip),
                base_key,
                "slot_topo_key must change when a coef's c1.is_zero() flips"
            );
            tested_coef = true;
            break;
        }
    }
    assert!(tested_coef, "expected at least one non-unit term coef in W16R2 SC_QZC");
}

/// **[HOST-FAST-W2 W2-4c] Direct GPU differential test for `PubGen::Rope` (`Dom::Q`
/// and `Dom::Kv`, `cos` and `sin`, padded GQA + `W16R2_RUNG_H24`, signed values
/// exercising `gl_neg_sc`) and `PubGen::ConstOne` (`defer = false` and `defer = true`).**
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "HOST-FAST-W2: Metal GPU test; run by name on a Mac, HL_GPU_REQUIRED=1"]
fn host_fast_w2_rope_and_const_pub_gen_gpu() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    use super::argument::PubGen;

    struct Reset {
        prev_hf: Option<bool>,
        prev_w2: Option<bool>,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            crate::zk::set_host_fast_w2_for_test(self.prev_w2);
            super::argument::set_device_tables_for_test(None);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(true)),
        prev_w2: crate::zk::set_host_fast_w2_for_test(Some(true)),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    std::env::set_var("HL_GPU", "1");

    let check_pub_gen = |label: &str, gen: &PubGen, want_ref: &[Fp2]| {
        let want_cpu = gen.to_vec();
        assert_eq!(want_cpu.as_slice(), want_ref, "W2 PubGen::to_vec {label} != reference");
        for defer in [false, true] {
            let mut mt = crate::gpu::MetalTables::new(1, gen.len()).expect("MetalTables::new");
            mt.tables_mut()[0].fill(Fp2::new(Fp::new(0xDEAD_BEEF), Fp::new(0xCAFE_BABE)));
            assert!(super::argument::plan_pub_gen_on(&mut mt, 0, gen), "W2 plan_pub_gen_on failed for {label}");
            let taken = mt.build_planned([&[]; 4], &[true], defer, false, |_| {}).expect("W2 build_planned");
            assert!(taken, "W2 build_planned returned false for {label} defer={defer}");
            assert_eq!(mt.base_checked(), Some(true), "W2 base_checked != Some(true) for {label} defer={defer}");
            if defer {
                assert!(mt.deferred(), "W2 expected deferred pending build for {label}");
                mt.flush().expect("W2 flush deferred pub_gen");
            }
            assert!(!mt.deferred(), "W2 expected no pending build for {label} defer={defer}");
            let got = mt.to_vecs();
            assert_eq!(got.len(), 1);
            assert_eq!(got[0], want_cpu, "W2 GPU {label} defer={defer} != PubGen::to_vec");
            assert_eq!(got[0].as_slice(), want_ref, "W2 GPU {label} defer={defer} != reference");
        }
    };

    // 1. Padded GQA shape (tokens=24 < t_pad=32, q_heads=6 < h_pad=8, kv_heads=2 -> per=4, group=3)
    //    with explicitly signed rope_cos/rope_sin values (0, -1, 1, -128, 127, -32768, 32767)
    let sh_pad = Shape::new("HOST-FAST-W2 rope pad", "host-fast-w2-rope-pad", 24, 48, 6, 6, 8, 2, 8, 8, 9, 13, None, None, None, None)
        .expect("W2 padded GQA shape");
    let (mut pub_pad, _, _) = super::grow_tests::tame_case(&sh_pad);
    let edge_vals = [0i64, -1, 1, -128, 127, -32_768, 32_767, -1_000_000, 1_000_000];
    for (i, v) in pub_pad.rope_cos.iter_mut().enumerate() {
        *v = edge_vals[i % edge_vals.len()];
    }
    for (i, v) in pub_pad.rope_sin.iter_mut().enumerate() {
        *v = edge_vals[(i + 3) % edge_vals.len()];
    }

    // 2. W16R2_RUNG_H24 shape
    let (sh_rung, blk_rung, _) = rung_case(shape::W16R2_RUNG_H24);

    for (tag, sh, public) in [("sh_pad", &sh_pad, &pub_pad), ("W16R2_RUNG_H24", &sh_rung, blk_rung.attention())] {
        let dh = sh.head_dim;
        let half = dh / 2;
        let m = sh.tokens * half;
        let cos_words: Vec<u64> = public.rope_cos[..m].iter().map(|&v| Fp::from_i64(v).0).collect();
        let sin_words: Vec<u64> = public.rope_sin[..m].iter().map(|&v| Fp::from_i64(v).0).collect();
        for (dom, dom_name) in [(Dom::Q, "Dom::Q"), (Dom::Kv, "Dom::Kv")] {
            let (heads, per, group) = if matches!(dom, Dom::Q) {
                (sh.h_pad, sh.slots_per_kv_group(), sh.q_heads / sh.kv_heads)
            } else {
                (sh.kv_heads, 1, 1)
            };
            let (ref_cos, ref_sin) = super::argument::rope_tables_at(sh, public, dom);
            let len = sh.size(dom);
            check_pub_gen(
                &format!("Rope(cos,{tag},{dom_name})"),
                &PubGen::Rope(Box::new(super::argument::RopePubGen { len, is_sin: false, tokens: sh.tokens, heads, head_dim: dh, per, group, vals: cos_words.clone() })),
                &ref_cos,
            );
            check_pub_gen(
                &format!("Rope(sin,{tag},{dom_name})"),
                &PubGen::Rope(Box::new(super::argument::RopePubGen { len, is_sin: true, tokens: sh.tokens, heads, head_dim: dh, per, group, vals: sin_words.clone() })),
                &ref_sin,
            );
        }
    }

    // 3. PubGen::ConstOne (SC_ZS = 16384 + small/medium sizes)
    for len in [16usize, 4096, 16_384] {
        let want = vec![Fp2::ONE; len];
        check_pub_gen(&format!("ConstOne(len={len})"), &PubGen::ConstOne { len }, &want);
    }
    eprintln!("HOST-FAST-W2 PubGen: Rope (sh_pad + W16R2_RUNG_H24, Dom::Q/Kv, cos/sin, sync+defer) and ConstOne PASS");
}

/// **[HOST-FAST-W2] Opt-in Wave 2 host-gap path (`HL_HOST_FAST_W2=1`) W16R2 rung golden parity:**
/// verifies `W16R2_RUNG_GOLDEN` (`96e4f0b6`) across pure-CPU `hf1+hw1`, Metal `hf1+hw0`,
/// `hf1+hw1+ad1`, `frs1+sf1+sc1+hf1+hw1+ad1`, and `frs1+sf1+sc1+hf1+hw1+ad0` in both
/// `shared` and `thread` queue modes (with `HL_METAL_TIMING=1`), plus `prove_core_with`
/// beside `CheckedPublic` + `SealedHistograms` (W2-2 + W2-6b), asserting all 10 Wave 2
/// anti-vacuity hit counters and zero fallbacks.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "HOST-FAST-W2: toggles HL_GPU, HL_METAL_TIMING, Metal queues, host-fast, host-fast-w2, async-drop, sparse-fold, sc-chain-fast, and fused-rs in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn host_fast_w2_rung_golden() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    struct Reset {
        prev_hf: Option<bool>,
        prev_w2: Option<bool>,
        prev_ad: Option<bool>,
        prev_sf: Option<bool>,
        prev_frs: Option<bool>,
        prev_sc: Option<bool>,
        prev_q: bool,
        prev_gpu: Option<String>,
        prev_timing: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            crate::zk::set_host_fast_w2_for_test(self.prev_w2);
            crate::zk::set_host_fast_async_drop_for_test(self.prev_ad);
            crate::gpu::metal_set_sparse_fold_for_test(self.prev_sf);
            crate::gpu::set_fused_rs_for_test(self.prev_frs);
            crate::gpu::metal_set_sc_chain_fast_for_test(self.prev_sc);
            crate::gpu::metal_set_queues_for_test(self.prev_q);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
            match &self.prev_timing {
                Some(v) => std::env::set_var("HL_METAL_TIMING", v),
                None => std::env::remove_var("HL_METAL_TIMING"),
            }
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(false)),
        prev_w2: crate::zk::set_host_fast_w2_for_test(Some(false)),
        prev_ad: crate::zk::set_host_fast_async_drop_for_test(Some(false)),
        prev_sf: crate::gpu::metal_set_sparse_fold_for_test(None),
        prev_frs: crate::gpu::set_fused_rs_for_test(None),
        prev_sc: crate::gpu::metal_set_sc_chain_fast_for_test(None),
        prev_q: crate::gpu::metal_set_queues_for_test(false),
        prev_gpu: std::env::var("HL_GPU").ok(),
        prev_timing: std::env::var("HL_METAL_TIMING").ok(),
    };

    let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
    std::env::remove_var("HL_GPU");
    let cpu0_hb = crate::zk::host_fast_w2_hits_for_test();
    let cpu0_fb = crate::zk::host_fast_w2_fallbacks_for_test();
    let cpu0 = seeded_digest(&sh, &blk, copy(&w));
    let cpu0_ha = crate::zk::host_fast_w2_hits_for_test();
    let cpu0_fa = crate::zk::host_fast_w2_fallbacks_for_test();
    let cpu0_hd: [u64; 10] = std::array::from_fn(|i| cpu0_ha[i] - cpu0_hb[i]);
    let cpu0_fbd: [u64; 5] = std::array::from_fn(|i| cpu0_fa[i] - cpu0_fb[i]);
    assert!(cpu0.starts_with(W16R2_RUNG_GOLDEN), "W16R2 rung CPU baseline moved: {cpu0}");
    assert_eq!(cpu0_hd, [0; 10], "CPU hf0+hw0 must not record W2 hits: {cpu0_hd:?}");
    assert_eq!(cpu0_fbd, [0; 5], "CPU hf0+hw0 unexpected W2 fallbacks: {cpu0_fbd:?}");

    // Pure-CPU hf1+hw1+ad0 parity (exercises W2-2 twoterm/exp, W2-3 flat_w16, W2-6 tiled fold, W2-7 mask_open, W2-8 mask_eval on CPU)
    crate::zk::set_host_fast_for_test(Some(true));
    crate::zk::set_host_fast_w2_for_test(Some(true));
    crate::zk::set_host_fast_async_drop_for_test(Some(false));
    let c1_hb = crate::zk::host_fast_w2_hits_for_test();
    let c1_fb = crate::zk::host_fast_w2_fallbacks_for_test();
    let cpu1 = seeded_digest(&sh, &blk, copy(&w));
    let c1_ha = crate::zk::host_fast_w2_hits_for_test();
    let c1_fa = crate::zk::host_fast_w2_fallbacks_for_test();
    let c1_hd: [u64; 10] = std::array::from_fn(|i| c1_ha[i] - c1_hb[i]);
    let c1_fbd: [u64; 5] = std::array::from_fn(|i| c1_fa[i] - c1_fb[i]);
    assert_eq!(cpu1, cpu0, "CPU W16R2 rung digest under hf1+hw1 differs from baseline");
    assert_eq!(c1_fbd, [0; 5], "CPU W16R2 rung hf1+hw1 unexpected W2 fallbacks: {c1_fbd:?}");
    for i in [
        crate::zk::HF_W2_TWOTERM_EXP,
        crate::zk::HF_W2_FLAT_W16,
        crate::zk::HF_W2_FOLD_TILED,
        crate::zk::HF_W2_PAR_OPEN,
        crate::zk::HF_W2_MASK_EVAL,
    ] {
        assert!(c1_hd[i] > 0, "CPU W16R2 rung hf1+hw1 expected W2 hit counter {i} > 0, got {c1_hd:?}");
    }
    assert_eq!(c1_hd[crate::zk::HF_W2_ASYNC_DROP], 0, "CPU ad0 must not hit HF_W2_ASYNC_DROP");
    assert_eq!(c1_hd[crate::zk::HF_W2_PIPE_CACHE], 0, "CPU must not hit HF_W2_PIPE_CACHE");
    assert_eq!(c1_hd[crate::zk::HF_W2_PUB_GEN_ROPE], 0, "CPU must not hit HF_W2_PUB_GEN_ROPE");
    assert_eq!(c1_hd[crate::zk::HF_W2_PADS_REUSE], 0, "CPU must not hit HF_W2_PADS_REUSE");

    // Metal GPU matrix with HL_METAL_TIMING=1 (exercises metal_diag=true alongside W2-4a/b)
    std::env::set_var("HL_GPU", "1");
    std::env::set_var("HL_METAL_TIMING", "1");
    let mut seen_sc0_warm = false;
    let mut seen_sc1_warm = false;
    for (hw_on, ad_on, frs_on, sf_on, sc_on, arm) in [
        (false, false, false, false, false, "hf1+hw0"),
        (true, true, false, false, false, "hf1+hw1+ad1"),
        (true, true, true, true, true, "frs1+sf1+sc1+hf1+hw1+ad1"),
        (true, false, true, true, true, "frs1+sf1+sc1+hf1+hw1+ad0"),
    ] {
        crate::zk::set_host_fast_for_test(Some(true));
        crate::zk::set_host_fast_w2_for_test(Some(hw_on));
        crate::zk::set_host_fast_async_drop_for_test(Some(ad_on));
        crate::gpu::set_fused_rs_for_test(Some(frs_on));
        crate::gpu::metal_set_sparse_fold_for_test(Some(sf_on));
        crate::gpu::metal_set_sc_chain_fast_for_test(Some(sc_on));
        for (per_thread, qname) in [(false, "shared"), (true, "thread")] {
            crate::gpu::metal_set_queues_for_test(per_thread);
            let w2_b = crate::zk::host_fast_w2_hits_for_test();
            let w2_fbb = crate::zk::host_fast_w2_fallbacks_for_test();
            let w1_fbb = crate::zk::host_fast_fallbacks_for_test();
            let d = seeded_digest(&sh, &blk, copy(&w));
            let w2_a = crate::zk::host_fast_w2_hits_for_test();
            let w2_fba = crate::zk::host_fast_w2_fallbacks_for_test();
            let w1_fba = crate::zk::host_fast_fallbacks_for_test();
            let w2_d: [u64; 10] = std::array::from_fn(|i| w2_a[i] - w2_b[i]);
            let w2_fbd: [u64; 5] = std::array::from_fn(|i| w2_fba[i] - w2_fbb[i]);
            let w1_fbd: [u64; 5] = std::array::from_fn(|i| w1_fba[i] - w1_fbb[i]);

            assert_eq!(d, cpu0, "Metal W16R2 rung digest under {arm} ({qname}) differs from CPU");
            assert!(d.starts_with(W16R2_RUNG_GOLDEN), "Metal W16R2 rung digest {arm} ({qname}) != golden: {d}");
            assert_eq!(w1_fbd, [0; 5], "{arm} ({qname}): unexpected Wave 1 fallbacks {w1_fbd:?}");
            assert_eq!(w2_fbd, [0; 5], "{arm} ({qname}): unexpected Wave 2 fallbacks {w2_fbd:?}");
            if hw_on {
                for i in [
                    crate::zk::HF_W2_TWOTERM_EXP,
                    crate::zk::HF_W2_FLAT_W16,
                    crate::zk::HF_W2_PUB_GEN_ROPE,
                    crate::zk::HF_W2_FOLD_TILED,
                    crate::zk::HF_W2_PAR_OPEN,
                    crate::zk::HF_W2_MASK_EVAL,
                ] {
                    assert!(w2_d[i] > 0, "{arm} ({qname}): expected W2 hit counter {i} > 0, got {w2_d:?}");
                }
                let expect_pipe_hit = if sc_on {
                    let was = seen_sc1_warm;
                    seen_sc1_warm = true;
                    was
                } else {
                    let was = seen_sc0_warm;
                    seen_sc0_warm = true;
                    was
                };
                if expect_pipe_hit {
                    assert!(w2_d[crate::zk::HF_W2_PIPE_CACHE] > 0, "{arm} ({qname}): expected warm HF_W2_PIPE_CACHE > 0, got {w2_d:?}");
                }
                if sf_on {
                    assert!(w2_d[crate::zk::HF_W2_PADS_REUSE] > 0, "{arm} ({qname}): expected sf1 HF_W2_PADS_REUSE > 0, got {w2_d:?}");
                } else {
                    assert_eq!(w2_d[crate::zk::HF_W2_PADS_REUSE], 0, "{arm} ({qname}): sf0 must not hit HF_W2_PADS_REUSE");
                }
                if ad_on {
                    assert!(w2_d[crate::zk::HF_W2_ASYNC_DROP] > 0, "{arm} ({qname}): expected ad1 HF_W2_ASYNC_DROP > 0, got {w2_d:?}");
                } else {
                    assert_eq!(w2_d[crate::zk::HF_W2_ASYNC_DROP], 0, "{arm} ({qname}): ad0 must not hit HF_W2_ASYNC_DROP");
                }
            } else {
                assert_eq!(w2_d, [0; 10], "{arm} ({qname}): hw0 must not record W2 hits, got {w2_d:?}");
            }
            eprintln!(
                "HOST-FAST-W2-RUNG {} arm={arm} queues={qname}: digest {} (golden); w2_hits={w2_d:?} w2_fb={w2_fbd:?}",
                sh.name,
                &d[..8]
            );
        }
    }

    // Full-stack prove_core_sealed beside CheckedPublic + ownership-bound SealedWitness (exercises W2-2 seal_hist + W2-6b weights_checked!)
    crate::zk::set_host_fast_for_test(Some(true));
    crate::zk::set_host_fast_w2_for_test(Some(true));
    crate::zk::set_host_fast_async_drop_for_test(Some(true));
    crate::gpu::set_fused_rs_for_test(Some(true));
    crate::gpu::metal_set_sparse_fold_for_test(Some(true));
    crate::gpu::metal_set_sc_chain_fast_for_test(Some(true));
    crate::gpu::metal_set_queues_for_test(true);
    let lay = Layout::for_shape(&sh).expect("layout");
    let w_run = copy(&w);
    let (ein, eout) = io_planes(&sh, &w_run);
    let ntt = NttTables::new(protocol::ntt_log_at(&sh));
    let mut rng = ZkRng::new(20261031, b"zk60 metal m4 accuracy");
    let mut tr = Transcript::new(b"zk60 metal m4 accuracy");
    tr.absorb(b"profile", sh.profile.as_bytes());
    tr.absorb(b"schedule", &lay.schedule_digest());
    let mut ph = super::timing::Phases::start();
    let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
    let record = protocol::CheckedPublic::check(&blk, &sh).expect("CheckedPublic");
    let sealed = protocol::check_lookup_misses_sealed(&sh, &lay, &blk, w_run, true).expect("check_lookup_misses_sealed");
    let hints = protocol::CoreHints { checked: Some(&record) };
    let w2_b = crate::zk::host_fast_w2_hits_for_test();
    let w2_fbb = crate::zk::host_fast_w2_fallbacks_for_test();
    let core = protocol::prove_core_sealed(&sh, &lay, &blk, sealed, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick, hints)
        .expect("prove_core_sealed CheckedPublic + SealedWitness");
    let w2_a = crate::zk::host_fast_w2_hits_for_test();
    let w2_fba = crate::zk::host_fast_w2_fallbacks_for_test();
    let w2_d: [u64; 10] = std::array::from_fn(|i| w2_a[i] - w2_b[i]);
    let w2_fbd: [u64; 5] = std::array::from_fn(|i| w2_fba[i] - w2_fbb[i]);
    let text = format!(
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        core.a_root, core.h_root, core.mask_root, core.slots, core.mask_open, core.a_open, core.h_open, core.io_claims, core.order, core.lookups, tr.state()
    );
    let d_hints = blake3::hash(text.as_bytes()).to_hex().to_string();
    assert_eq!(d_hints, cpu0, "Metal W16R2 rung digest with CheckedPublic+SealedWitness differs from golden");
    assert_eq!(w2_fbd, [0; 5], "CheckedPublic+SealedWitness unexpected W2 fallbacks: {w2_fbd:?}");
    assert_eq!(w2_d[crate::zk::HF_W2_SEAL_HIST], 1, "expected HF_W2_SEAL_HIST == 1, got {w2_d:?}");
    for i in 0..10 {
        assert!(w2_d[i] > 0, "CheckedPublic+SealedWitness warm full-stack expected ALL 10 W2 counters > 0 (idx {i} was 0): {w2_d:?}");
    }
    eprintln!("HOST-FAST-W2-RUNG {} CheckedPublic+SealedWitness: digest {} (golden); all 10 w2_hits={w2_d:?}", sh.name, &d_hints[..8]);

    // Deterministic cross-block SealedWitness mismatch fallback (Read A M2, L1 content binding) + AD=false zero-hit check:
    // seal against `blk`, prove against `blk_other` whose lookup table differs by 1 element
    // (`feed_forward.act[0]` flipped: distinct `lookup_tables_digest()`, still valid for W16R2_RUNG_H24
    // whose active table is `accuracy` so `CoreProof` stays bit-identical to `cpu0`).
    crate::zk::set_host_fast_async_drop_for_test(Some(false));
    let mut blk_other = blk.clone();
    assert_eq!(blk_other.lookup_tables_digest(), blk.lookup_tables_digest(), "L1: unmodified clone must share lookup_tables_digest");
    blk_other = blk.clone();
    blk_other.feed_forward.act[0] ^= 1;
    assert_ne!(blk_other.lookup_tables_digest(), blk.lookup_tables_digest(), "L1: single-element act mutation must change lookup_tables_digest");
    let record_other = protocol::CheckedPublic::check(&blk_other, &sh).expect("CheckedPublic other");
    let w_cross = copy(&w);
    let (ein2, eout2) = io_planes(&sh, &w_cross);
    let sw_cross = protocol::check_lookup_misses_sealed(&sh, &lay, &blk, w_cross, true).expect("check_lookup_misses_sealed cross");
    let mut rng2 = ZkRng::new(20261031, b"zk60 metal m4 accuracy");
    let mut tr2 = Transcript::new(b"zk60 metal m4 accuracy");
    tr2.absorb(b"profile", sh.profile.as_bytes());
    tr2.absorb(b"schedule", &lay.schedule_digest());
    let mut ph2 = super::timing::Phases::start();
    let (mut phases2, mut tick2) = (Vec::new(), std::time::Instant::now());
    let hints_other = protocol::CoreHints { checked: Some(&record_other) };
    let sb = crate::zk::host_fast_w2_hits_for_test();
    let sfbb = crate::zk::host_fast_w2_fallbacks_for_test();
    let core_cross = protocol::prove_core_sealed(&sh, &lay, &blk_other, sw_cross, [ein2.as_slice(), eout2.as_slice()], &ntt, &mut rng2, &mut tr2, &mut ph2, &mut phases2, &mut tick2, hints_other)
        .expect("prove_core_sealed cross-block fallback");
    let sa = crate::zk::host_fast_w2_hits_for_test();
    let sfba = crate::zk::host_fast_w2_fallbacks_for_test();
    let sd: [u64; 10] = std::array::from_fn(|i| sa[i] - sb[i]);
    let sfd: [u64; 5] = std::array::from_fn(|i| sfba[i] - sfbb[i]);
    let text_cross = format!(
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        core_cross.a_root, core_cross.h_root, core_cross.mask_root, core_cross.slots, core_cross.mask_open, core_cross.a_open, core_cross.h_open, core_cross.io_claims, core_cross.order, core_cross.lookups, tr2.state()
    );
    assert_eq!(blake3::hash(text_cross.as_bytes()).to_hex().to_string(), cpu0, "cross-block SealedWitness fallback digest differs from golden");
    assert_eq!(sd[crate::zk::HF_W2_SEAL_HIST], 0, "cross-block witness must not hit HF_W2_SEAL_HIST: {sd:?}");
    assert_eq!(sd[crate::zk::HF_W2_ASYNC_DROP], 0, "AD=false must not hit HF_W2_ASYNC_DROP: {sd:?}");
    assert_eq!(sfd, [1, 0, 0, 0, 0], "cross-block witness must record exactly 1 HF_W2_FB_SEAL_HIST fallback: {sfd:?}");
    drop(blk_other);

    // Interior-word mutation lookup-miss refusal check on check_lookup_misses_sealed (Read A M2)
    let mut w_interior = copy(&w);
    let ids = lay.ids();
    let pos = 7.min(w_interior.planes[ids.at(A_E)].len().saturating_sub(1));
    w_interior.planes[ids.at(A_E)][pos] = w_interior.planes[ids.at(A_E)][pos].wrapping_add(1);
    let ref_err = protocol::check_lookup_misses(&sh, &lay, &blk, &w_interior).expect_err("baseline must refuse interior exp miss");
    let got_err = protocol::check_lookup_misses_sealed(&sh, &lay, &blk, w_interior, true).err().expect("sealed must refuse interior exp miss");
    assert_eq!(got_err, ref_err, "interior-word lookup-miss refusal mismatch");
}

/// **[HOST-FAST-W2] Full proof-byte identity (`hf1+hw0` vs `hf1+hw1`) across all prover call paths:**
/// (1) single-block `prove_core` / full wire `Receipt` (`Shape::rung_g`),
/// (2) multi-block `run_fork` (`W16R2_RUNG_H24`, `L = 2`) with ownership-bound `SealedWitness` via
///     `prove_run_with_forks_planned` / `planned.prove` + `verify_run_with_forks`,
/// (3) classifier `stage_in_c` + interior blocks (with `CheckedPublic` + `SealedWitness`) +
///     `stage_out_c` (`Shape::rung_tc`, `L = 2`) + `verify_classify_run`.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "HOST-FAST-W2: toggles HL_GPU, host-fast, host-fast-w2, async-drop, and sparse-fold in-process; run alone by name on a Mac, HL_GPU_REQUIRED=1"]
fn host_fast_w2_all_call_sites_byte_identical() {
    let _hf_lock = crate::zk::host_fast_test_lock();
    use super::boundary;
    use super::token_io::{self as tio, classify, classify_run, classify_tied, run::VerifierPolicy, stage_in_c, stage_out_c};

    struct Reset {
        prev_hf: Option<bool>,
        prev_w2: Option<bool>,
        prev_ad: Option<bool>,
        prev_sf: Option<bool>,
        prev_gpu: Option<String>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            crate::zk::set_host_fast_w2_for_test(self.prev_w2);
            crate::zk::set_host_fast_async_drop_for_test(self.prev_ad);
            crate::gpu::metal_set_sparse_fold_for_test(self.prev_sf);
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(true)),
        prev_w2: crate::zk::set_host_fast_w2_for_test(Some(false)),
        prev_ad: crate::zk::set_host_fast_async_drop_for_test(None),
        prev_sf: crate::gpu::metal_set_sparse_fold_for_test(Some(false)),
        prev_gpu: std::env::var("HL_GPU").ok(),
    };
    std::env::set_var("HL_GPU", "1");

    let pos_tag = |tr: &Transcript| -> [u8; 32] {
        let mut c = Transcript::clone_state(tr);
        let v = c.challenge_fp2_vec(2);
        let mut out = [0u8; 32];
        out[..16].copy_from_slice(&v[0].to_bytes());
        out[16..].copy_from_slice(&v[1].to_bytes());
        out
    };

    // ---- 1. Single-block prove_core / full wire Receipt (Shape::rung_g) ----
    {
        crate::gpu::metal_set_sparse_fold_for_test(Some(false));
        let sh = Shape::rung_g();
        let (public, ff, input) = super::grow_tests::tame_case(&sh);
        let wit = super::witness::build_shaped(&sh, &public, &ff, &input).expect("rung_g witness");
        let ids = Ids::new(&sh).expect("rung_g ids");
        let plane = |p: usize| -> Vec<i16> {
            wit.planes[p].iter().map(|v| i16::try_from(*v).expect("endpoint word")).collect()
        };
        let (pin, pout) = (plane(ids.at(A_X)), plane(ids.at(A_X2)));
        let blk = BlockPublic::new(public, ff);
        let lay = Layout::for_shape(&sh).expect("rung_g layout");
        let ntt = NttTables::new(protocol::ntt_log_at(&sh));
        let (exp_eq, owners_eq) = prepare_endpoints(
            IoSpec::new_shaped(&sh, [0x75; 32], 0, 0).expect("rung_g IoSpec"),
            &pin,
            &pout,
        )
        .expect("rung_g prepare_endpoints");
        let [ein, eout] = protocol::check_endpoints(&sh, &exp_eq, owners_eq).expect("check_endpoints");

        let run_single = |hw_on: bool| -> (Vec<u8>, [u8; 32], u64, [u64; 10], [u64; 5]) {
            crate::zk::set_host_fast_w2_for_test(Some(hw_on));
            let hb = crate::zk::host_fast_w2_hits_for_test();
            let fbb = crate::zk::host_fast_w2_fallbacks_for_test();
            let mut rng = ZkRng::new(0x5A01, b"w2-single");
            let mut tr = protocol::transcript(&blk, &exp_eq, &lay);
            let binding = tr.state();
            let mut ph = super::timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let core = protocol::prove_core(
                &sh,
                &lay,
                &blk,
                copy(&wit),
                [ein.data.as_slice(), eout.data.as_slice()],
                &ntt,
                &mut rng,
                &mut tr,
                &mut ph,
                &mut phases,
                &mut tick,
            )
            .expect("rung_g prove_core");
            let [ic, oc] = core.io_claims;
            protocol::check_endpoint_opening(&ic, &sh, &tr).expect("check IN");
            let in_open = crate::pcs::open_zk(&ein, &ic, &mut tr);
            protocol::check_endpoint_opening(&oc, &sh, &tr).expect("check OUT");
            let out_open = crate::pcs::open_zk(&eout, &oc, &mut tr);
            let receipt = Receipt {
                a_root: core.a_root,
                h_root: core.h_root,
                mask_root: core.mask_root,
                slots: core.slots,
                mask_open: core.mask_open,
                a_open: core.a_open,
                h_open: core.h_open,
                io_open: [in_open, out_open],
            };
            let bytes = wire::encode(&receipt, &binding, &lay).expect("wire::encode rung_g");
            protocol::verify_inner_at(&sh, &blk, &exp_eq, &receipt).expect("verify_inner_at rung_g");
            let ha = crate::zk::host_fast_w2_hits_for_test();
            let fba = crate::zk::host_fast_w2_fallbacks_for_test();
            (
                bytes,
                tr.state(),
                tr.counter(),
                std::array::from_fn(|i| ha[i] - hb[i]),
                std::array::from_fn(|i| fba[i] - fbb[i]),
            )
        };
        let (b0, s0, c0, h0, fb0) = run_single(false);
        let (b1, s1, c1, h1, fb1) = run_single(true);
        assert_eq!(h0, [0; 10], "single hw0 must not record W2 hits");
        assert_eq!(fb0, [0; 5], "single hw0 unexpected W2 fallbacks: {fb0:?}");
        assert_eq!(fb1, [0; 5], "single hw1 unexpected W2 fallbacks: {fb1:?}");
        if std::env::var("HL_HOST_FAST_ASYNC_DROP").as_deref() != Ok("1") {
            assert_eq!(h1[crate::zk::HF_W2_ASYNC_DROP], 0, "single rung_g hw1 with default AD must not hit HF_W2_ASYNC_DROP, got {h1:?}");
        }
        for i in [
            crate::zk::HF_W2_TWOTERM_EXP,
            crate::zk::HF_W2_PAR_OPEN,
            crate::zk::HF_W2_MASK_EVAL,
        ] {
            assert!(h1[i] > 0, "single rung_g hw1 expected W2 hit counter {i} > 0, got {h1:?}");
        }
        assert_eq!(b1, b0, "single-block full wire Receipt bytes differ (hw1 vs hw0)");
        assert_eq!((s1, c1), (s0, c0), "single-block transcript state/counter differ (hw1 vs hw0)");
        drop((ein, eout));
        eprintln!("HOST-FAST-W2 [single rung_g]: hw0 == hw1 ({} B, w2_hits={h1:?}, w2_fb={fb1:?})", b1.len());
    }

    // ---- 2. Multi-block run_fork (L = 2, W16R2_RUNG_H24) with ownership-bound SealedWitness + sf1 ----
    {
        crate::zk::set_host_fast_w2_for_test(Some(true));
        crate::gpu::metal_set_sparse_fold_for_test(Some(true));
        let rr2 = RungRun::new(shape::W16R2_RUNG_H24, 2);
        let (st_live, owners_live) = rr2.statement(0x76);
        let mut src_live = rr2.chain();
        let blocks_live = rr2.blocks();
        let fr_live = ForkRun::new(&st_live, D55OptIn::unreviewed_prototype()).expect("ForkRun");
        let sealed_wits: Vec<Option<protocol::SealedWitness>> = (0..2)
            .map(|k| {
                let ssh = st_live.stage_shape(k).expect("stage_shape");
                let lay = Layout::for_shape(&ssh).expect("stage_layout");
                let wit = src_live.witnesses[k].take().expect("kept witness");
                Some(
                    protocol::check_lookup_misses_sealed(&ssh, &lay, &blocks_live[k], wit, false)
                        .expect("check_lookup_misses_sealed"),
                )
            })
            .collect();
        struct SealedSrc {
            planes: Vec<Vec<i16>>,
            sealed: Vec<Option<protocol::SealedWitness>>,
        }
        impl super::run::RunWitnessSource for SealedSrc {
            fn witness(&mut self, k: usize) -> Result<Witness, String> {
                self.sealed[k].take().map(protocol::SealedWitness::into_witness).ok_or_else(|| format!("missing witness {k}"))
            }
            fn witness_sealed(&mut self, k: usize) -> Result<protocol::SealedWitness, String> {
                self.sealed[k].take().ok_or_else(|| format!("missing sealed witness {k}"))
            }
            fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
                Ok(self.planes[k].clone())
            }
        }
        let mut src_sealed = SealedSrc { planes: src_live.planes.clone(), sealed: sealed_wits };
        let hb = crate::zk::host_fast_w2_hits_for_test();
        let fbb = crate::zk::host_fast_w2_fallbacks_for_test();
        let (rc_live, _) = super::run::fork::prove_run_with_forks_planned(
            None,
            &blocks_live,
            |_| Ok(()),
            |(), planned| planned.prove(&fr_live, &blocks_live, &mut src_sealed, owners_live, 2),
        )
        .expect("planned.prove with SealedWitness hw1");
        let ha = crate::zk::host_fast_w2_hits_for_test();
        let fba = crate::zk::host_fast_w2_fallbacks_for_test();
        let hd: [u64; 10] = std::array::from_fn(|i| ha[i] - hb[i]);
        let fbd: [u64; 5] = std::array::from_fn(|i| fba[i] - fbb[i]);
        assert_eq!(fbd, [0; 5], "run_fork W16R2 L=2 hw1 unexpected W2 fallbacks: {fbd:?}");
        assert_eq!(hd[crate::zk::HF_W2_SEAL_HIST], 2, "run_fork W16R2 L=2 hw1 expected HF_W2_SEAL_HIST == 2, got {hd:?}");
        if std::env::var("HL_HOST_FAST_ASYNC_DROP").as_deref() != Ok("1") {
            assert_eq!(hd[crate::zk::HF_W2_ASYNC_DROP], 0, "run_fork W16R2 L=2 hw1 with default AD must not hit HF_W2_ASYNC_DROP, got {hd:?}");
        }
        for i in [
            crate::zk::HF_W2_TWOTERM_EXP,
            crate::zk::HF_W2_FLAT_W16,
            crate::zk::HF_W2_PUB_GEN_ROPE,
            crate::zk::HF_W2_FOLD_TILED,
            crate::zk::HF_W2_PADS_REUSE,
            crate::zk::HF_W2_PAR_OPEN,
            crate::zk::HF_W2_MASK_EVAL,
        ] {
            assert!(hd[i] > 0, "run_fork W16R2 L=2 hw1 expected W2 hit counter {i} > 0, got {hd:?}");
        }
        super::run::fork::verify_run_with_forks(&fr_live, &blocks_live, &rc_live, 2).expect("verify_run_with_forks hw1");
        eprintln!("HOST-FAST-W2 [run_fork W16R2 L=2 + SealedWitness]: live verified (w2_hits={hd:?}, w2_fb={fbd:?})");
    }

    // ---- 3. Full classifier run: stage_in_c + interior blocks (with SealedHistograms) + stage_out_c (Shape::rung_tc, L = 2) ----
    {
        crate::gpu::metal_set_sparse_fold_for_test(Some(false));
        let sh_c = Shape::rung_tc(&super::trained_calib_tests::rung_tc_calibration()).expect("rung_tc");
        assert_eq!(sh_c.dd_cap, 0, "rung_tc expected dd_cap == 0 for SealedHistograms reuse");
        let l_c = 2usize;
        let (w0_c, _) = super::trained_calib_tests::trained_dense_words(&sh_c, super::trained_calib_tests::TRAINED_BANDS);
        let c_blocks: Vec<BlockPublic> = (0..l_c)
            .map(|k| {
                let mut w = w0_c.clone();
                for (i, m) in w.iter_mut().enumerate() {
                    let len = m.len();
                    m.rotate_left((k * (7 + i)) % len);
                }
                let (p, f) = super::dense_tests::statement_of_words(&sh_c, &w);
                BlockPublic::new(p, f)
            })
            .collect();
        let c_recs: Vec<LayerRecord> = c_blocks.iter().enumerate().map(|(k, b)| LayerRecord::of_block(k as u32, b, vec![])).collect();
        let c_src = ModelSource {
            kind: SourceKind::PublicSyntheticRecipe,
            repo: "hashline/token-io-r1/synthetic".into(),
            revision: "token-io-r1".into(),
            weights_sha256: [0; 32],
            config_sha256: [0; 32],
            checkpoint_parameters: 0,
            checkpoint_layers: l_c as u32,
        };
        let mut c_prov = Provenance::recipe("token-io-r1/synthetic", 1.0 / 512.0, [5; 32], [6; 32]);
        c_prov.rope_theta = shape::trained_rope_theta(sh_c.profile).expect("trained_rope_theta");
        let c_cal = IntegerCalibration::as_the_code_proves(&sh_c, &c_prov);
        let c_model = TrainedModelStatement::new(&sh_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC, c_src.clone(), c_cal.clone(), c_recs.clone())
            .or_else(|_| TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(&sh_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC, c_src, c_cal, c_recs))
            .expect("classifier model statement");
        let lcg = |s: &mut u64| -> u64 {
            *s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            *s >> 33
        };
        let (v_c, d_c) = (300usize, sh_c.width);
        let mut s_emb = 0x636c_6173u64;
        let emb_c: Vec<i16> = (0..v_c * d_c).map(|_| (lcg(&mut s_emb) % 12_001) as i16 - 6_000).collect();
        let mut s_w = 0x6d61_7267u64;
        let w_c: Vec<i16> = (0..d_c)
            .map(|_| (lcg(&mut s_w) % 65_535) as i16 - 32_767)
            .map(|x| if x == i16::MIN { x + 1 } else { x })
            .collect();
        let c_tables = classify::ClassifierTables::new(v_c, d_c, emb_c, w_c).expect("ClassifierTables");
        let c_norm = tio::FinalNorm { g0: 127, cn: 2048, tn: 11, ceps: 33_554_467 };
        let c_policy = classify::policy_rung_dev();
        let c_bound = classify_tied::BoundClassifierTables::synthetic_for_relation_tests(
            c_tables.clone(),
            1,
            c_norm,
            &sh_c,
            super::run::RUN_PROFILE_CLASSIFY_RUNG_TC,
            &c_model,
            &c_policy,
        )
        .expect("BoundClassifierTables");
        let n_content = sh_c.tokens - c_policy.prefix.len() - c_policy.suffix.len();
        let mut s_tok = 0x1000u64;
        let content_ids: Vec<u64> = (0..n_content)
            .map(|_| c_policy.num_special + lcg(&mut s_tok) % (c_policy.v as u64 - c_policy.num_special))
            .collect();
        let cp = classify::ClassifierProfile::new(&sh_c, &c_tables, 1, c_norm, &c_policy, n_content, tio::Tier::R1_MVP).expect("ClassifierProfile");
        let full_tokens = classify::item_tokens(&c_policy, &content_ids);
        let honest_c = classify_run::honest_classify(&vec![sh_c.clone(); l_c], &cp, &c_tables, &c_blocks, &full_tokens).expect("honest_classify");
        let c_ctx = *blake3::hash(b"host-fast-w2: classifier run context").as_bytes();
        let ep_spec = classify::input_endpoint_spec(&sh_c, c_ctx, &cp).expect("input_endpoint_spec");
        let c_tag = sh_c.hash_tag();
        let c_ntt_ep = NttTables::new(ep_spec.enc_log());
        let make_ep = || -> crate::pcs::CommittedZk {
            let mut rng = ZkRng::new(0xE1C4, b"w2-ep");
            let params = ep_spec.params();
            let n = params.cols();
            let first_mask = ep_spec.data_rows();
            let mut data = vec![Fp::ZERO; ep_spec.commitment_rows() * n];
            data[..honest_c.in_plane.len()].copy_from_slice(&honest_c.in_plane);
            for x in &mut data[first_mask * n..] {
                *x = rng.fp();
            }
            let mut cm = crate::pcs::commit_zk_owned_tagged(&params, data, &c_ntt_ep, &ZkOpts::standard(&params), &mut rng, &c_tag);
            cm.mask_rows = vec![first_mask, first_mask + 1];
            cm.prox_mask_row = Some(first_mask + 2);
            cm
        };
        let ep_root = make_ep().commitment().root;
        let c_st = classify::ClassifyRunStatement::new(
            RunShape::new(sh_c.clone(), l_c, super::run::RUN_PROFILE_CLASSIFY_RUNG_TC).expect("RunShape"),
            c_ctx,
            c_blocks.iter().map(|b| b.digest()).collect(),
            &c_model,
            &c_bound,
            &c_policy,
            n_content,
            tio::Tier::R1_MVP,
            ep_root,
            honest_c.out_values.verdict,
        )
        .expect("ClassifyRunStatement");
        let c_ntt = NttTables::new(c_st.ntt_log());

        let run_classify = |hw_on: bool| -> (Vec<Vec<u8>>, [u8; 32], u64, [u64; 10], [u64; 5]) {
            crate::zk::set_host_fast_w2_for_test(Some(hw_on));
            let hb = crate::zk::host_fast_w2_hits_for_test();
            let fbb = crate::zk::host_fast_w2_fallbacks_for_test();
            let mut rng = ZkRng::new(0xC1A9, b"w2-classify");
            let mut tr = c_st.transcript().expect("classify transcript");
            let binding = tr.state();
            let mut segs = Vec::with_capacity(l_c + 2);

            let start = pos_tag(&tr);
            let in_lay = stage_in_c::layout(&sh_c, &cp);
            let b0 = c_st.boundary_spec(0).expect("b0");
            let inp = stage_in_c::prove(
                &in_lay,
                &cp,
                &c_tables,
                honest_c.stage_in.clone(),
                &b0,
                &honest_c.b_in,
                make_ep(),
                &c_ntt,
                &mut rng,
                &mut tr,
                &c_tag,
            )
            .expect("stage_in_c::prove");
            let end = pos_tag(&tr);
            segs.push(c_st.in_geom(&in_lay).encode(&inp.seg, &binding, &start, &end).expect("encode IN-C"));
            let mut pending = inp.pending_b;
            let mut prev = (b0, inp.b_owner);

            for k in 0..l_c {
                let mut ph = super::timing::Phases::start();
                let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
                let start = pos_tag(&tr);
                tr.absorb_u64(b"pb-run-stage", (k + 1) as u64);
                tr.absorb(b"pb-run-block", &c_st.block_digests[k]);
                let spec = c_st.boundary_spec(k + 1).expect("bspec");
                let words: Vec<Fp> = honest_c.planes[k].iter().map(|x| Fp::from_i64(i64::from(*x))).collect();
                let cur = boundary::prepare(&spec, &words, &c_ntt, &mut rng, &c_tag).expect("boundary::prepare");
                protocol::absorb_root(&mut tr, b"B", &cur.root(), spec.commitment_rows(), spec.log_n());
                let lay = c_st.block_layout(k).expect("block_layout");
                let ssh = c_st.stage_shape(k).expect("stage_shape");
                let wit = copy(honest_c.witnesses[k].as_ref().expect("block witness"));
                let core = if hw_on {
                    let record = protocol::CheckedPublic::check(&c_blocks[k], &ssh).expect("CheckedPublic");
                    let sealed = protocol::check_lookup_misses_sealed(&ssh, &lay, &c_blocks[k], wit, true)
                        .expect("check_lookup_misses_sealed");
                    let hints = protocol::CoreHints { checked: Some(&record) };
                    protocol::prove_core_sealed(
                        &ssh,
                        &lay,
                        &c_blocks[k],
                        sealed,
                        [prev.1.data(), cur.data()],
                        &c_ntt,
                        &mut rng,
                        &mut tr,
                        &mut ph,
                        &mut phases,
                        &mut tick,
                        hints,
                    )
                    .expect("classify block prove_core_sealed")
                } else {
                    protocol::prove_core(
                        &ssh,
                        &lay,
                        &c_blocks[k],
                        wit,
                        [prev.1.data(), cur.data()],
                        &c_ntt,
                        &mut rng,
                        &mut tr,
                        &mut ph,
                        &mut phases,
                        &mut tick,
                    )
                    .expect("classify block prove_core")
                };
                let [ic, oc] = core.io_claims;
                let mut claims = std::mem::take(&mut pending);
                claims.extend(ic);
                let (pspec, powner) = prev;
                let in_open = powner.into_opening(&pspec, &claims, &mut tr).expect("classify boundary into_opening");
                pending = oc;
                let end = pos_tag(&tr);
                let seg = wire::Segment { b6b_open: None,
                    b_root: Some(cur.root()),
                    a_root: core.a_root,
                    h_root: core.h_root,
                    mask_root: core.mask_root,
                    slots: core.slots,
                    mask_open: core.mask_open,
                    a_open: core.a_open,
                    h_open: core.h_open,
                    in_open,
                    out_open: None,
                };
                segs.push(
                    wire::encode_segment(&seg, &lay, c_st.block_geom(k).expect("block_geom"), &binding, &start, &end)
                        .expect("encode block segment"),
                );
                prev = (spec, cur);
            }

            let start = pos_tag(&tr);
            let out_lay = stage_out_c::layout(&sh_c, &cp);
            let (bspec, bowner) = prev;
            let outp = stage_out_c::prove(
                &out_lay,
                &cp,
                &c_tables,
                honest_c.stage_out.clone(),
                c_st.verdict(),
                &bspec,
                bowner,
                pending,
                (l_c + 1) as u64,
                &c_ntt,
                &mut rng,
                &mut tr,
                &c_tag,
            )
            .expect("stage_out_c::prove");
            let end = pos_tag(&tr);
            segs.push(
                c_st.out_geom(&out_lay)
                    .expect("out_geom")
                    .encode(&outp.seg, &binding, &start, &end)
                    .expect("encode OUT-C"),
            );
            let ha = crate::zk::host_fast_w2_hits_for_test();
            let fba = crate::zk::host_fast_w2_fallbacks_for_test();
            (
                segs,
                tr.state(),
                tr.counter(),
                std::array::from_fn(|i| ha[i] - hb[i]),
                std::array::from_fn(|i| fba[i] - fbb[i]),
            )
        };

        let (cs0, cst0, ccnt0, ch0, cfb0) = run_classify(false);
        let (cs1, cst1, ccnt1, ch1, cfb1) = run_classify(true);
        assert_eq!(ch0, [0; 10], "classifier hw0 unexpectedly recorded W2 hits: {ch0:?}");
        assert_eq!(cfb0, [0; 5], "classifier hw0 unexpected W2 fallbacks: {cfb0:?}");
        assert_eq!(cfb1, [0; 5], "classifier hw1 unexpected W2 fallbacks: {cfb1:?}");
        assert_eq!(ch1[crate::zk::HF_W2_SEAL_HIST], l_c as u64, "classifier hw1 expected HF_W2_SEAL_HIST == {l_c}, got {ch1:?}");
        if std::env::var("HL_HOST_FAST_ASYNC_DROP").as_deref() != Ok("1") {
            assert_eq!(ch1[crate::zk::HF_W2_ASYNC_DROP], 0, "classifier hw1 with default AD must not hit HF_W2_ASYNC_DROP, got {ch1:?}");
        }
        for i in [
            crate::zk::HF_W2_TWOTERM_EXP,
            crate::zk::HF_W2_PAR_OPEN,
            crate::zk::HF_W2_MASK_EVAL,
        ] {
            assert!(ch1[i] > 0, "classifier hw1 expected W2 hit counter {i} > 0, got {ch1:?}");
        }
        assert_eq!(cs1, cs0, "classifier full wire segments differ (hw1 vs hw0)");
        assert_eq!((cst1, ccnt1), (cst0, ccnt0), "classifier final transcript state/counter differ (hw1 vs hw0)");
        classify_run::verify_classify_run(&c_st, &c_blocks, &c_bound, &cs1, VerifierPolicy { min_whole_run_bits: 93 })
            .expect("verify_classify_run hw1");
        eprintln!(
            "HOST-FAST-W2 [stage_in_c + blocks(SealedWitness) + stage_out_c]: hw0 == hw1 ({:?} B, w2_hits={ch1:?}, w2_fb={cfb1:?}) + verified",
            cs1.iter().map(|s| s.len()).collect::<Vec<_>>()
        );
    }
}

/// **[HOST-FAST + CLASSIFY-HOST-FAST + HOST-FAST-W2] Fix 1 (Read A M1 / Read B M1) fresh-process
/// verifier-isolation gate:**
/// Forces ALL THREE host-fast switches ON (`HL_HOST_FAST=1`, `HL_CLASSIFY_HOST_FAST=1`,
/// `HL_HOST_FAST_W2=1`) and verifies BOTH:
/// 1. **W16R2 accuracy stack** (`W16R2_RUNG_H24`): single-block `verify_core` AND 2-block
///    `verify_run_with_forks` (directly exercising `accuracy_fold::fold_checked(..., prove_side=false)`
///    on the verifier);
/// 2. **R13 accuracy / classifier stack** (`R13_RUNG_H24`, 2 layers with distinct gate shifts from
///    `HL_R13_LOADER_FIXTURES/r13-h24-dense`): `verify_classify_run` + `owner_check_input`
///    (exercising `stage_in_c::verify`, interior R13 accuracy-fold `verify_core`,
///    `stage_out_c::verify`, `emb_fold`, `check_tables`), asserting prover hits `HF_H4_ACC_FOLD`,
///    `HF_W2_FOLD_TILED`, and `CHF_C1_DIGESTS`. (On-disk receipt doors `check-serve`, `verify`,
///    and `input-owner` over R13 + W16R2 accuracy stacks are additionally covered in
///    `classify_serve::tests::host_fast_all_three_switches_r13_receipt_door_verifier_isolation_gate`.)
///
/// Asserts **strict zero counter movement** (hits AND fallbacks) across ALL THREE switches during
/// every verification call, while confirming the prover moved counters on all three switches.
#[test]
#[ignore = "HOST-FAST-W2 Fix 1: fresh-process verifier-isolation gate across W16R2 + R13 accuracy stacks; run alone with HL_HOST_FAST=1 HL_CLASSIFY_HOST_FAST=1 HL_HOST_FAST_W2=1 -- --ignored --exact --test-threads=1"]
fn host_fast_all_three_switches_verifier_isolation_gate() {
    use super::token_io::{self as tio, classify, classify_run, classify_tied, run::VerifierPolicy};
    assert!(
        crate::zk::host_fast_on() && classify::classify_host_fast_on() && crate::zk::host_fast_w2_on(),
        "run this fresh-process gate with HL_HOST_FAST=1 HL_CLASSIFY_HOST_FAST=1 HL_HOST_FAST_W2=1 in the environment"
    );

    type AllSnap = ([u64; 8], [u64; 5], [u64; 5], [u64; 5], [u64; 10], [u64; 5]);
    let snap = || -> AllSnap {
        (
            crate::zk::host_fast_hits_for_test(),
            crate::zk::host_fast_fallbacks_for_test(),
            classify::classify_host_fast_hits_snapshot(),
            classify::classify_host_fast_fallbacks_snapshot(),
            crate::zk::host_fast_w2_hits_for_test(),
            crate::zk::host_fast_w2_fallbacks_for_test(),
        )
    };
    let assert_zero_verifier_delta = |label: &str, before: AllSnap, after: AllSnap| {
        assert_eq!(after.0, before.0, "{label}: verifier moved host_fast hits: before={:?} after={:?}", before.0, after.0);
        assert_eq!(after.1, before.1, "{label}: verifier moved host_fast fallbacks: before={:?} after={:?}", before.1, after.1);
        assert_eq!(after.2, before.2, "{label}: verifier moved classify_host_fast hits: before={:?} after={:?}", before.2, after.2);
        assert_eq!(after.3, before.3, "{label}: verifier moved classify_host_fast fallbacks: before={:?} after={:?}", before.3, after.3);
        assert_eq!(after.4, before.4, "{label}: verifier moved host_fast_w2 hits: before={:?} after={:?}", before.4, after.4);
        assert_eq!(after.5, before.5, "{label}: verifier moved host_fast_w2 fallbacks: before={:?} after={:?}", before.5, after.5);
    };

    // ---- 1. W16R2 accuracy stack: single-block verify_core + 2-block verify_run_with_forks ----
    {
        let (sh, blk, w) = rung_case(shape::W16R2_RUNG_H24);
        let lay = Layout::for_shape(&sh).expect("W16R2 layout");
        let (ein, eout) = io_planes(&sh, &w);
        let ntt = NttTables::new(protocol::ntt_log_at(&sh));
        let mut rng = ZkRng::new(0xF101, b"w2-fix1-w16r2-core");
        let mut tr = Transcript::new(b"w2-fix1-w16r2-core");
        tr.absorb(b"profile", sh.profile.as_bytes());
        tr.absorb(b"schedule", &lay.schedule_digest());
        let mut ph = super::timing::Phases::start();
        let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
        let pb = snap();
        let core = protocol::prove_core(&sh, &lay, &blk, copy(&w), [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick)
            .expect("W16R2 prove_core");
        let pa = snap();
        assert!(pa.0[crate::zk::HF_H4_ACC_FOLD] > pb.0[crate::zk::HF_H4_ACC_FOLD], "prover must hit W1 acc fold on W16R2");
        assert!(pa.4[crate::zk::HF_W2_FOLD_TILED] > pb.4[crate::zk::HF_W2_FOLD_TILED], "prover must hit W2 tiled fold on W16R2");
        assert_eq!(pa.1, pb.1, "W16R2 prove_core W1 fallbacks");
        assert_eq!(pa.5, pb.5, "W16R2 prove_core W2 fallbacks");

        let mut vtr = Transcript::new(b"w2-fix1-w16r2-core");
        vtr.absorb(b"profile", sh.profile.as_bytes());
        vtr.absorb(b"schedule", &lay.schedule_digest());
        let mut vph = super::timing::Phases::start();
        let view = protocol::CoreView {
            b6b_open: None, a_root: core.a_root,
            h_root: core.h_root,
            mask_root: core.mask_root,
            slots: &core.slots,
            mask_open: &core.mask_open,
            a_open: &core.a_open,
            h_open: &core.h_open,
        };
        let vb = snap();
        protocol::verify_core(&sh, &lay, &blk, view, &ntt, &mut vtr, &mut vph).expect("W16R2 verify_core");
        let va = snap();
        assert_zero_verifier_delta("W16R2 verify_core", vb, va);

        // Multi-block W16R2 D55 fork run verification
        let rr = RungRun::new(shape::W16R2_RUNG_H24, 2);
        let (st_r, owners_r) = rr.statement(0xF2);
        let mut src_r = rr.chain();
        let blocks_r = rr.blocks();
        let fr = ForkRun::new(&st_r, D55OptIn::unreviewed_prototype()).expect("W16R2 ForkRun");
        let (rc, _) = super::run::fork::prove_run_with_forks(&fr, &blocks_r, &mut src_r, owners_r, 2).expect("W16R2 prove_run_with_forks");
        let vb2 = snap();
        super::run::fork::verify_run_with_forks(&fr, &blocks_r, &rc, 2).expect("W16R2 verify_run_with_forks");
        let va2 = snap();
        assert_zero_verifier_delta("W16R2 verify_run_with_forks", vb2, va2);
    }

    // ---- 2. R13 accuracy / classifier stack (R13_RUNG_H24): prove_classify_run + verify_classify_run + owner_check_input ----
    {
        use super::accuracy_public::AccuracyPublic;
        use super::trained_block::TrainedExport;
        let r13_path = std::env::var_os("HL_R13_LOADER_FIXTURES")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../loader-fixtures"))
            .join("r13-h24-dense");
        assert!(
            r13_path.join("profile.json").exists(),
            "missing R13 loader fixture {}: set HL_R13_LOADER_FIXTURES",
            r13_path.display()
        );
        let mut ex = TrainedExport::load(&r13_path).expect("R13 TrainedExport::load");
        ex.source.checkpoint_layers = 2;
        let c = ex.run_constants(&[0]).expect("run_constants");
        let sh_c = ex.shape_for(&c).expect("shape_for");
        assert_eq!(sh_c.profile, shape::R13_RUNG_H24);
        let first = ex.load_layer(&sh_c, &c, 0, false).expect("load_layer 0");
        let a = first.blk.accuracy().expect("R13 accuracy data");
        let changed = AccuracyPublic::new(
            a.stack(),
            a.geometry(),
            a.base(),
            (-4, -13),
            a.multipliers().clone(),
            a.groups().to_vec(),
            a.group_ids().to_vec(),
            a.raw_tables().to_vec(),
        )
        .expect("AccuracyPublic");
        let second = first.blk.clone().with_accuracy(changed);
        let mut r2 = LayerRecord::of_block(1, &second, vec![]);
        r2.manifest_sha256 = [53; 32];
        let r1 = first.record.clone();
        assert_ne!(r1.accuracy_gate_shift, r2.accuracy_gate_shift);
        let c_blocks = vec![first.blk, second];
        let c_recs = vec![r1, r2];
        let l_c = c_blocks.len();
        let c_prov = Provenance {
            label: format!("export:{}", ex.variant),
            residual_unit: ex.residual_unit,
            quantizer_sha256: ex.tool_sha256,
            calibration_set_sha256: ex.calibration_set_sha256,
            export_profile_sha256: ex.profile_sha256,
            calibration_tool_sha256: ex.tool_sha256,
            rope_theta: c.rope_theta,
            rope_scaling: ex.rope_scaling,
        };
        let c_model = TrainedModelStatement::new_with_tied(
            &sh_c,
            super::run::RUN_PROFILE_CLASSIFY_R13_RUNG_H24_TEST,
            ex.source.clone(),
            IntegerCalibration::as_the_code_proves(&sh_c, &c_prov),
            c_recs,
            None,
        )
        .expect("R13 classifier model statement");
        let lcg = |s: &mut u64| -> u64 {
            *s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            *s >> 33
        };
        let (v_c, d_c) = (300usize, sh_c.width);
        let mut s_emb = 0x7231_3672u64;
        let emb_c: Vec<i16> = (0..v_c * d_c).map(|_| (lcg(&mut s_emb) % 8_001) as i16 - 4_000).collect();
        let mut s_w = 0x6d61_7267_696eu64;
        let w_c: Vec<i16> = (0..d_c)
            .map(|_| (lcg(&mut s_w) % 20_001) as i16 - 10_000)
            .collect();
        let c_tables = classify::ClassifierTables::new(v_c, d_c, emb_c, w_c).expect("ClassifierTables");
        let c_norm = tio::FinalNorm { g0: 127, cn: 2048, tn: 11, ceps: 33_554_467 };
        let c_policy = classify::policy_rung_dev();
        let c_bound = classify_tied::BoundClassifierTables::synthetic_for_relation_tests(
            c_tables.clone(),
            1,
            c_norm,
            &sh_c,
            super::run::RUN_PROFILE_CLASSIFY_R13_RUNG_H24_TEST,
            &c_model,
            &c_policy,
        )
        .expect("BoundClassifierTables");
        let mut s_tok = 0x7231_3663u64;
        let content_ids: Vec<u64> = (0..20)
            .map(|_| c_policy.num_special + lcg(&mut s_tok) % (c_policy.v as u64 - c_policy.num_special))
            .collect();
        let cp = classify::ClassifierProfile::new(&sh_c, &c_tables, 1, c_norm, &c_policy, content_ids.len(), tio::Tier::R1_MVP).expect("ClassifierProfile");
        let full_tokens = cp.tokens_of(&content_ids).expect("tokens_of");
        let stage_shapes: Vec<Shape> = c_model.layers.iter().map(|r| r.shape_at(&sh_c).expect("stage_shape")).collect();
        let mut honest_c = classify_run::honest_classify(&stage_shapes, &cp, &c_tables, &c_blocks, &full_tokens).expect("R13 honest_classify");
        let c_ctx = *blake3::hash(b"w2-fix1: R13 accuracy classifier verifier isolation").as_bytes();
        let ep_spec = classify::input_endpoint_spec(&sh_c, c_ctx, &cp).expect("input_endpoint_spec");
        let (ep_root, owner) = classify::seal_input(&ep_spec, &honest_c.in_plane, &sh_c.hash_tag()).expect("seal_input");
        let c_st = classify::ClassifyRunStatement::new(
            RunShape::new(sh_c.clone(), l_c, super::run::RUN_PROFILE_CLASSIFY_R13_RUNG_H24_TEST).expect("RunShape"),
            c_ctx,
            c_blocks.iter().map(|b| b.digest()).collect(),
            &c_model,
            &c_bound,
            &c_policy,
            content_ids.len(),
            tio::Tier::R1_MVP,
            ep_root,
            honest_c.out_values.verdict,
        )
        .expect("ClassifyRunStatement");

        let mut src = classify_run::ClassifySource(&mut honest_c);
        let mut segs: Vec<Vec<u8>> = Vec::new();
        let pcb = snap();
        let (_, dec) = classify_run::prove_classify_run(&c_st, &c_blocks, &c_bound, &mut src, owner, &mut |idx, bytes| {
            assert_eq!(idx, segs.len());
            segs.push(bytes);
            Ok(())
        })
        .expect("R13 prove_classify_run");
        let pca = snap();
        assert!(pca.0[crate::zk::HF_H4_ACC_FOLD] > pcb.0[crate::zk::HF_H4_ACC_FOLD], "R13 prover must hit HF_H4_ACC_FOLD: before={:?} after={:?}", pcb.0, pca.0);
        assert!(pca.4[crate::zk::HF_W2_FOLD_TILED] > pcb.4[crate::zk::HF_W2_FOLD_TILED], "R13 prover must hit HF_W2_FOLD_TILED: before={:?} after={:?}", pcb.4, pca.4);
        assert!(pca.2[classify::CHF_C1_DIGESTS] > pcb.2[classify::CHF_C1_DIGESTS], "R13 prover must hit classify_host_fast");
        assert_eq!(pca.1, pcb.1, "R13 prove_classify_run W1 fallbacks");
        // In-memory `prove_classify_run` has no `DirSink` (`async_disk = None`), so C2 records
        // exactly 1 fallback while every other `classify_host_fast` fallback stays 0.
        let mut want_chf_fb = pcb.3;
        want_chf_fb[classify::CHF_C2_ASYNC_SINK] += 1;
        assert_eq!(pca.3, want_chf_fb, "R13 prove_classify_run classify_host_fast fallbacks");
        assert_eq!(pca.5, pcb.5, "R13 prove_classify_run W2 fallbacks");

        let vb = snap();
        classify_run::verify_classify_run(&c_st, &c_blocks, &c_bound, &segs, VerifierPolicy { min_whole_run_bits: 95 })
            .expect("R13 verify_classify_run");
        classify_run::owner_check_input(&c_st, &dec, &content_ids).expect("R13 owner_check_input");
        let va = snap();
        assert_zero_verifier_delta("R13 verify_classify_run + owner_check_input", vb, va);
    }

    eprintln!("FIX-1 VERIFIER ISOLATION GATE PASS: HL_HOST_FAST=1 + HL_CLASSIFY_HOST_FAST=1 + HL_HOST_FAST_W2=1 moved 0 hits and 0 fallbacks across W16R2 verify_core, W16R2 verify_run_with_forks, and R13 accuracy verify_classify_run + owner_check_input");
}

/// **[Tick 41 T-occ & per-vector histogram, ignored]** Captures the real A and H
/// opening folds of one synthetic `W16R2_8B_T128_H24` block, prints the full
/// per-vector `nnz` histogram of both A (`k=37`) and H (`k=10`), and runs
/// Claude's falsifiable occupancy test `T-occ` (`research/zkp-efficiency/handoffs/
/// 20261122-claude-tick41-spfold-kernel.md`): median of 20 GPU buffer timings
/// (`gpu_end - gpu_start`, after 3 warmups) on A@18944 B, H@5120 B, and H@18944 B,
/// checking byte-identity against the per-term CPU reference.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "Tick 41 T-occ: captures one 8B block on Metal and times spfold GPU buffers; run alone by name with HL_PB_ORACLE=0"]
fn tick41_spfold_t_occ_and_histogram() {
    use crate::private_block::shape::NormCalibration;
    struct Reset {
        prev_tg: u64,
        prev_gpu: Option<String>,
        prev_sf: Option<bool>,
        prev_reg8: Option<bool>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::gpu::metal_set_sparse_fold_min_tg_for_test(self.prev_tg);
            crate::gpu::metal_set_sparse_fold_for_test(self.prev_sf);
            crate::gpu::metal_set_sparse_fold_reg8_for_test(self.prev_reg8);
            crate::gpu::metal_fold_capture_for_test(false);
            let _ = crate::gpu::gpu_timeline_take();
            match &self.prev_gpu {
                Some(v) => std::env::set_var("HL_GPU", v),
                None => std::env::remove_var("HL_GPU"),
            }
        }
    }
    let _guard = Reset {
        prev_tg: crate::gpu::metal_set_sparse_fold_min_tg_for_test(0),
        prev_gpu: std::env::var("HL_GPU").ok(),
        prev_sf: crate::gpu::metal_set_sparse_fold_for_test(Some(false)),
        prev_reg8: crate::gpu::metal_set_sparse_fold_reg8_for_test(Some(false)),
    };
    let name = std::env::var("HL_T41_PROFILE").unwrap_or_else(|_| "W16R2_8B_T128_H24".to_string());
    let spec = shape::W16_PROFILES.iter().chain(shape::W16R2_PROFILES.iter()).find(|s| s.name == name).unwrap_or_else(|| panic!("{name}: unknown profile"));
    let cal = NormCalibration { tn: if spec.width >= 3072 { 9 } else { 10 }, cn_a: 100, cn_m: 100, ceps: 1, sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
    let original = Shape::accuracy_trained(spec.profile, &cal, if spec.tokens == 32 { 12 } else { 9 }, 20).unwrap();
    let (sh, data, public, ff) = super::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    let mut seed = 0usize;
    let input = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + seed) % (41 + 20 * (seed % 3))) as i16 - 20).collect();
        match super::witness::build_accuracy(&sh, &public, &ff, &data, &input) {
            Ok(_) => break input,
            Err(_) if seed < 6 => seed += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let lay = Layout::for_shape(&sh).unwrap();
    std::env::set_var("HL_GPU", "1");
    let w = super::witness::build_accuracy(&sh, &public, &ff, &data, &input).unwrap();
    let (ein, eout) = io_planes(&sh, &w);
    let ntt = NttTables::new(protocol::ntt_log_at(&sh));
    let mut rng = ZkRng::new(20261101, b"zk60 W16R2 core");
    let mut tr = header(&sh, &lay);
    let own_a8 = crate::gpu::metal_set_a8_fold_for_test(Some(crate::gpu::MetalA8Form::Sparse));
    crate::gpu::metal_fold_capture_for_test(true);
    let mut ph = super::timing::Phases::start();
    let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
    let _core = protocol::prove_core(&sh, &lay, &blk, w, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick).expect("T41 capture prove_core");
    let caps = crate::gpu::metal_fold_capture_for_test(false);
    crate::gpu::metal_set_a8_fold_for_test(own_a8);
    assert!(caps.len() >= 2, "expected A and H captures, got {}", caps.len());

    // Per-vector nnz histogram for each captured fold
    for (ci, c) in caps.iter().enumerate() {
        let k = c.rhos.len();
        let rows = c.rows;
        let q = c.pads.as_ref().map(|(_, q)| *q).unwrap_or(0);
        let mut nnz_vec: Vec<usize> = c.rhos.iter().map(|r| r[..rows].iter().filter(|x| !x.is_zero()).count()).collect();
        let total_nnz: usize = nnz_vec.iter().sum();
        let active_rows = (0..rows).filter(|&i| c.rhos.iter().any(|r| !r[i].is_zero())).count();
        let zero_words = c.src.iter().filter(|&&v| v == 0).count();
        let zero_pct = 100.0 * (zero_words as f64) / (c.src.len().max(1) as f64);
        let mean = (total_nnz as f64) / (k.max(1) as f64);
        let mut sorted = nnz_vec.clone();
        sorted.sort_unstable();
        let min_v = sorted[0];
        let med_v = sorted[sorted.len() / 2];
        let max_v = sorted[sorted.len() - 1];
        let ratio = (max_v as f64) / mean.max(1e-9);
        nnz_vec.sort_unstable_by(|a, b| b.cmp(a));
        eprintln!(
            "T41-HIST cap[{ci}] rows={rows} active={active_rows} n={} nn={} ir={} q={q} k={k} total_nnz={total_nnz} zero_words={zero_pct:.2}% | per-vec min={min_v} med={med_v} mean={mean:.1} max={max_v} max/mean={ratio:.2}x | desc={:?}",
            c.n, c.nn, c.ir, nnz_vec
        );
    }

    // Time helper: 3 warmups + 20 timed dispatches; returns (gpu_ms sorted, host_ms median, last output)
    let time_spfold = |label: &str, c: &crate::gpu::MetalFoldCapture, min_tg: u64| -> (f64, Vec<Vec<Fp2>>) {
        let pads = c.pads.as_ref().map(|(p, q)| (p.as_slice(), *q));
        crate::gpu::metal_set_sparse_fold_min_tg_for_test(min_tg);
        let mut last = Vec::new();
        for _ in 0..3 {
            last = crate::gpu::metal_fold_rows_sparse_for_test(&c.src, c.rows, c.n, c.nn, c.ir, &c.rhos, pads)
                .unwrap_or_else(|e| panic!("{label} warmup error: {e}"))
                .unwrap_or_else(|| panic!("{label} warmup fell back"));
        }
        let mut gpu_ms = Vec::with_capacity(20);
        for _ in 0..20 {
            crate::gpu::gpu_timeline_start();
            last = crate::gpu::metal_fold_rows_sparse_for_test(&c.src, c.rows, c.n, c.nn, c.ir, &c.rhos, pads)
                .unwrap_or_else(|e| panic!("{label} timed error: {e}"))
                .unwrap_or_else(|| panic!("{label} timed fell back"));
            let spans = crate::gpu::gpu_timeline_take();
            let sp = spans.iter().find(|s| s.tag == "spfold").unwrap_or_else(|| panic!("{label}: missing spfold span"));
            gpu_ms.push((sp.gpu_end - sp.gpu_start) * 1e3);
        }
        let mut sorted = gpu_ms.clone();
        sorted.sort_by(|a, b| a.total_cmp(b));
        let med = 0.5 * (sorted[9] + sorted[10]);
        let p10 = sorted[2];
        let p90 = sorted[17];
        eprintln!(
            "T41-TIME [{label}] k={} min_tg={min_tg} | median={med:.3} ms (p10={p10:.3}, p90={p90:.3}) | all20={}",
            c.rhos.len(),
            gpu_ms.iter().map(|v| format!("{v:.3}")).collect::<Vec<_>>().join(",")
        );
        (med, last)
    };

    // Identify A (largest k, ~37) and H (smaller k, ~10)
    let (idx_a, _) = caps.iter().enumerate().max_by_key(|(_, c)| c.rhos.len()).unwrap();
    let (idx_h, _) = caps.iter().enumerate().min_by_key(|(_, c)| c.rhos.len()).unwrap();
    let cap_a = &caps[idx_a];
    let cap_h = &caps[idx_h];
    let tg_a = (cap_a.rhos.len() * 32 * 16) as u64;

    let (med_a, out_a) = time_spfold("A_default", cap_a, 0);
    let (med_h_def, out_h_def) = time_spfold("H_default", cap_h, 0);
    let (med_h_tocc, out_h_tocc) = time_spfold("H_Tocc_tgA", cap_h, tg_a);

    // Byte-identity checks
    assert_eq!(out_h_tocc, out_h_def, "H_Tocc_tgA output != H_default output");
    let ref_a = a8_reference(&cap_a.src, cap_a.rows, cap_a.n, cap_a.nn, cap_a.ir, &cap_a.rhos, cap_a.pads.as_ref().map(|(p, q)| (p.as_slice(), *q)));
    assert_eq!(out_a, ref_a, "A_default sparse GPU != CPU reference");
    let ref_h = a8_reference(&cap_h.src, cap_h.rows, cap_h.n, cap_h.nn, cap_h.ir, &cap_h.rhos, cap_h.pads.as_ref().map(|(p, q)| (p.as_slice(), *q)));
    assert_eq!(out_h_def, ref_h, "H_default sparse GPU != CPU reference");

    let verdict = if med_h_tocc >= 3.0 {
        "CONFIRMED (>= 3.0 ms: TG memory occupancy limits A)"
    } else if med_h_tocc <= 2.2 {
        "REFUTED (<= 2.2 ms: TG memory is NOT the primary bottleneck)"
    } else {
        "INCONCLUSIVE (between 2.2 and 3.0 ms)"
    };
    eprintln!(
        "T41-VERDICT A_default={med_a:.3} ms (tg={tg_a} B) | H_default={med_h_def:.3} ms (tg={} B) | H_Tocc={med_h_tocc:.3} ms (tg={tg_a} B, ratio={:.2}x) => {verdict}",
        cap_h.rhos.len() * 32 * 16,
        med_h_tocc / med_h_def.max(1e-9)
    );

    // Sorted G_CHUNK = 8 register-only sparse fold (0 B TG memory): 3 warmups + 20 timed calls
    let time_spfold_reg8 = |label: &str, c: &crate::gpu::MetalFoldCapture| -> (f64, f64, f64, Vec<Vec<Fp2>>) {
        let pads = c.pads.as_ref().map(|(p, q)| (p.as_slice(), *q));
        let mut last = Vec::new();
        for _ in 0..3 {
            last = crate::gpu::metal_fold_rows_sparse_reg8_for_test(&c.src, c.rows, c.n, c.nn, c.ir, &c.rhos, pads)
                .unwrap_or_else(|e| panic!("{label} warmup error: {e}"))
                .unwrap_or_else(|| panic!("{label} warmup fell back"));
        }
        let (hits_before, misses_before) = crate::gpu::metal_pool_stats();
        let mut gpu_ms = Vec::with_capacity(20);
        let mut prep_ms = Vec::with_capacity(20);
        let mut cb_ms = Vec::with_capacity(20);
        let mut read_ms = Vec::with_capacity(20);
        let mut total_ms = Vec::with_capacity(20);
        for _ in 0..20 {
            crate::gpu::gpu_timeline_start();
            last = crate::gpu::metal_fold_rows_sparse_reg8_for_test(&c.src, c.rows, c.n, c.nn, c.ir, &c.rhos, pads)
                .unwrap_or_else(|e| panic!("{label} timed error: {e}"))
                .unwrap_or_else(|| panic!("{label} timed fell back"));
            let spans = crate::gpu::gpu_timeline_take();
            let sp = spans.iter().find(|s| s.tag == "spfold").unwrap_or_else(|| panic!("{label}: missing spfold span"));
            gpu_ms.push((sp.gpu_end - sp.gpu_start) * 1e3);
            let (p_ms, c_ms, r_ms, tot_ms) = crate::gpu::metal_last_sparse_fold_reg8_timings_for_test();
            prep_ms.push(p_ms);
            cb_ms.push(c_ms);
            read_ms.push(r_ms);
            total_ms.push(tot_ms);
        }
        let (hits_after, misses_after) = crate::gpu::metal_pool_stats();
        let stats = |v: &[f64]| -> (f64, f64, f64) {
            let mut s = v.to_vec();
            s.sort_by(|a, b| a.total_cmp(b));
            (0.5 * (s[9] + s[10]), s[2], s[17])
        };
        let (med_gpu, p10_gpu, p90_gpu) = stats(&gpu_ms);
        let (med_prep, _, _) = stats(&prep_ms);
        let (med_cb, _, _) = stats(&cb_ms);
        let (med_read, _, _) = stats(&read_ms);
        let (med_tot, _, _) = stats(&total_ms);
        eprintln!(
            "T41-REG8-TIME [{label}] k={} tg=0 B | gpu_med={med_gpu:.3} ms (p10={p10_gpu:.3}, p90={p90_gpu:.3}) | prep_med={med_prep:.3} ms | cb_med={med_cb:.3} ms | read_med={med_read:.3} ms | total_med={med_tot:.3} ms | pool hits={} misses={} | all20={}",
            c.rhos.len(),
            hits_after - hits_before,
            misses_after - misses_before,
            gpu_ms.iter().map(|v| format!("{v:.3}")).collect::<Vec<_>>().join(",")
        );
        (med_gpu, med_prep, med_tot, last)
    };

    let (med_a_reg8, prep_a_reg8, tot_a_reg8, out_a_reg8) = time_spfold_reg8("A_reg8", cap_a);
    let (med_h_reg8, prep_h_reg8, tot_h_reg8, out_h_reg8) = time_spfold_reg8("H_reg8", cap_h);
    assert_eq!(out_a_reg8, ref_a, "A_reg8 sparse GPU != CPU reference");
    assert_eq!(out_h_reg8, ref_h, "H_reg8 sparse GPU != CPU reference");

    let reg8_verdict = if med_a_reg8 >= 3.5 {
        "KILL (A >= 3.5 ms)"
    } else if med_a_reg8 <= 2.1 && med_h_reg8 <= 1.4 {
        "PASS (A <= 2.1 ms AND H <= 1.4 ms)"
    } else {
        "PARTIAL (below 3.5 ms kill bar, above pass bar)"
    };
    eprintln!(
        "T41-REG8-VERDICT A_reg8={med_a_reg8:.3} ms (prep={prep_a_reg8:.3}, total={tot_a_reg8:.3}, vs A_default={med_a:.3} ms, {:.2}x) | H_reg8={med_h_reg8:.3} ms (prep={prep_h_reg8:.3}, total={tot_h_reg8:.3}, vs H_default={med_h_def:.3} ms, {:.2}x) => {reg8_verdict}",
        med_a / med_a_reg8.max(1e-9),
        med_h_def / med_h_reg8.max(1e-9),
    );
}

/// **[Opt 1, reg8] Sorted `G_CHUNK = 8` register-only sparse fold matches the
/// per-term host fold word-for-word** across all boundary vector counts
/// (`k = 0, 1, 7, 8, 9, 16, 37, 70`), `q = 0` and `q > 0`, `ir = 1` and `ir = 3`,
/// non-power-of-two `n`, `rows = 0`, `active_rows = 0`, mixed all-zero vectors,
/// single-row chunks alongside multi-block chunks (`blocks == 1` vs `blocks > 1`
/// at `active_rows = 127 / 128`), and `HL_METAL_SPARSE_FOLD_REG8=1` delegation.
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "Opt 1 reg8: runs Metal reg8 sparse-fold kernels directly; run alone by name on a Mac with HL_GPU=1 HL_GPU_REQUIRED=1"]
fn sparse_fold_reg8_matches_reference_all_shapes() {
    let p = crate::field::P;
    let h = 1u64 << 15;
    let edges = [0u64, 1, h - 1, h, p - h, p - h - 1, 1 << 16, (1 << 16) - 1, p - 1, p - 2];
    let mut seed = 0x0808_2026_1123u64;

    let make_src_pads = |rows: usize, nn: usize, q: Option<usize>, seed: &mut u64| -> (Vec<u64>, Option<Vec<u64>>) {
        let word = |s: &mut u64| -> u64 {
            let r = a8_mix(s);
            match r % 5 {
                0 => 0,
                1 => edges[(r >> 4) as usize % edges.len()],
                2 => r % h,
                3 => p - 1 - (r >> 8) % h,
                _ => r % p,
            }
        };
        let src: Vec<u64> = (0..rows * nn).map(|_| word(seed)).collect();
        let pads = q.map(|qv| (0..rows * qv).map(|_| word(seed)).collect());
        (src, pads)
    };

    let rand_fp2 = |seed: &mut u64| -> Fp2 {
        let r = a8_mix(seed);
        match r % 6 {
            0 => Fp2::new(Fp(p - 1), Fp(p - 2)),
            1 => Fp2::new(Fp(1), Fp(0)),
            2 => Fp2::new(Fp(0), Fp(p - 1)),
            _ => Fp2::new(Fp(a8_mix(seed) % p), Fp(a8_mix(seed) % p)),
        }
    };

    let make_rhos = |rows: usize, k: usize, skewed: bool, seed: &mut u64| -> Vec<Vec<Fp2>> {
        (0..k)
            .map(|g| {
                (0..rows)
                    .map(|i| {
                        let on = if skewed {
                            if g < 8 {
                                i < rows / 2 || (i + g) % 5 == 0
                            } else if g < 16 {
                                i % 7 == g % 7
                            } else {
                                i == (g * 13) % rows.max(1)
                            }
                        } else {
                            match g % 4 {
                                0 => true,
                                1 => (i + g) % 3 == 0,
                                2 => a8_mix(seed) % 5 == 0,
                                _ => i == (g * 7) % rows.max(1),
                            }
                        };
                        if on { rand_fp2(seed) } else { Fp2::ZERO }
                    })
                    .collect()
            })
            .collect()
    };

    let check_case = |label: &str, src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>], pads: Option<(&[u64], usize)>| {
        let pads_ref = pads.filter(|&(_, qv)| qv > 0);
        let want = a8_reference(src, rows, n, nn, ir, rhos, pads_ref);
        let calls_before = crate::gpu::metal_sparse_fold_calls_for_test();
        let fb_before = crate::gpu::metal_sparse_fold_fallbacks_for_test();
        let got = crate::gpu::metal_fold_rows_sparse_reg8_for_test(src, rows, n, nn, ir, rhos, pads)
            .unwrap_or_else(|e| panic!("{label}: reg8 errored: {e}"))
            .unwrap_or_else(|| panic!("{label}: reg8 unexpectedly fell back"));
        assert_eq!(got, want, "{label}: reg8 output differs from per-term host reference");
        let total_cols = n + pads.map(|(_, qv)| qv).unwrap_or(0);
        let expected_calls = if !rhos.is_empty() && rows > 0 && total_cols > 0 && rhos.iter().any(|r| r[..rows].iter().any(|v| !v.is_zero())) {
            1
        } else {
            0
        };
        assert_eq!(crate::gpu::metal_sparse_fold_calls_for_test() - calls_before, expected_calls, "{label}: SPARSE_FOLD_CALLS delta");
        assert_eq!(crate::gpu::metal_sparse_fold_fallbacks_for_test() - fb_before, 0, "{label}: unexpected SPARSE_FOLD_FALLBACKS");
    };

    let mut checked = 0usize;

    // 1. Core shape matrix covering k = 0, 1, 7, 8, 9, 16, 37, 70; q = 0 and q > 0; ir = 1 and ir = 3; non-pow2 n
    let shapes: [(usize, usize, usize, usize, usize, Option<usize>, bool, &str); 16] = [
        (32, 64, 64, 1, 0, None, false, "k=0 q=None"),
        (32, 33, 33, 1, 0, Some(7), false, "k=0 q=7"),
        (1, 1, 1, 1, 1, None, false, "k=1 rows=1 n=1 q=None"),
        (180, 97, 97, 1, 1, Some(0), false, "k=1 explicit q=0 non-pow2 n=97"),
        (200, 65, 65, 1, 7, Some(1), false, "k=7 q=1 non-pow2 n=65"),
        (220, 33, 33, 1, 8, Some(280), true, "k=8 exact 1 chunk n=33+q=280"),
        (240, 129, 129, 1, 9, Some(7), true, "k=9 (8+1 chunks) non-pow2 n=129"),
        (300, 100, 300, 3, 9, None, true, "k=9 strided ir=3 q=None"),
        (260, 111, 333, 3, 16, Some(29), true, "k=16 strided ir=3 q=29"),
        (320, 300, 300, 1, 37, Some(280), true, "k=37 A-like 5 chunks n=300+q=280"),
        (200, 73, 219, 3, 37, None, false, "k=37 strided ir=3 q=None"),
        (280, 65, 65, 1, 70, Some(19), true, "k=70 (>64 cap) 9 chunks skewed"),
        (150, 45, 135, 3, 70, Some(11), false, "k=70 strided ir=3 q=11"),
        (40, 513, 1539, 3, 16, None, false, "blocks==1 strided ir=3 n=513"),
        (127, 64, 64, 1, 8, Some(7), false, "active_rows=127 threshold (blocks==1)"),
        (128, 64, 64, 1, 8, Some(7), false, "active_rows=128 threshold (blocks>1)"),
    ];
    for &(rows, n, nn, ir, k, q, skewed, label) in &shapes {
        let (src, pads) = make_src_pads(rows, nn, q, &mut seed);
        let rhos = make_rhos(rows, k, skewed, &mut seed);
        let pads_arg = pads.as_ref().map(|v| (v.as_slice(), q.unwrap()));
        check_case(label, &src, rows, n, nn, ir, &rhos, pads_arg);
        checked += 1;
    }

    // 2. rows == 0 (with q = 0 and q = 280)
    for (q_opt, label) in [(None, "rows=0 no pads"), (Some(280usize), "rows=0 with q=280")] {
        let rhos = vec![Vec::<Fp2>::new(); 9];
        let pads_arg = q_opt.map(|qv| (&[][..], qv));
        check_case(label, &[], 0, 33, 33, 1, &rhos, pads_arg);
        checked += 1;
    }

    // 3. active_rows == 0 (all-zero rhos across multiple chunks)
    {
        let (rows, n, k, q) = (180, 97, 16, 13);
        let (src, pads) = make_src_pads(rows, n, Some(q), &mut seed);
        let rhos = vec![vec![Fp2::ZERO; rows]; k];
        let pads_arg = pads.as_ref().map(|v| (v.as_slice(), q));
        check_case("active_rows=0 (all-zero rhos)", &src, rows, n, n, 1, &rhos, pads_arg);
        checked += 1;
    }

    // 4. Mixed all-zero vectors + active vectors (verifies pooled out_buf never leaks into zero vectors)
    {
        let (rows, n, k, q) = (200, 77, 16, 23);
        let (src, pads) = make_src_pads(rows, n, Some(q), &mut seed);
        let mut rhos = make_rhos(rows, k, false, &mut seed);
        for &z in &[0usize, 3, 7, 8, 12, 15] {
            rhos[z].fill(Fp2::ZERO);
        }
        let pads_arg = pads.as_ref().map(|v| (v.as_slice(), q));
        check_case("mixed all-zero and active vectors (k=16)", &src, rows, n, n, 1, &rhos, pads_arg);
        checked += 1;
    }

    // 5. Multi-chunk composition: 2 multi-block chunks (blocks > 1 sharing disjoint part_buf slices)
    //    + 1 single-row chunk (active_rows == 1, blocks == 1 writing directly to out_buf)
    {
        let (rows, n, k, q) = (320, 65, 18, 17);
        let (src, pads) = make_src_pads(rows, n, Some(q), &mut seed);
        let mut rhos = vec![vec![Fp2::ZERO; rows]; k];
        // Place chunks in scrambled original g indices so sorting & g_map permutation are exercised.
        let perm: [usize; 18] = [17, 2, 14, 5, 11, 0, 8, 15, 3, 16, 6, 12, 1, 9, 13, 4, 7, 10];
        for (rank, &g) in perm.iter().enumerate() {
            if rank < 8 {
                for i in 0..250 {
                    rhos[g][i] = rand_fp2(&mut seed);
                }
            } else if rank < 16 {
                for i in 120..260 {
                    rhos[g][i] = rand_fp2(&mut seed);
                }
            } else {
                // Single-row chunk: both vectors share ONLY row 319 -> active_rows == 1!
                rhos[g][319] = rand_fp2(&mut seed);
            }
        }
        let pads_arg = pads.as_ref().map(|v| (v.as_slice(), q));
        check_case("2 multi-block chunks + 1 single-row chunk (scrambled g_map)", &src, rows, n, n, 1, &rhos, pads_arg);
        checked += 1;
    }

    // 6. Delegation check: HL_METAL_SPARSE_FOLD_REG8=1 via metal_fold_rows_sparse_for_test handles k=70 with 0 fallbacks
    {
        struct Reg8Guard(Option<bool>);
        impl Drop for Reg8Guard {
            fn drop(&mut self) {
                crate::gpu::metal_set_sparse_fold_reg8_for_test(self.0);
            }
        }
        let _rg = Reg8Guard(crate::gpu::metal_set_sparse_fold_reg8_for_test(Some(true)));
        assert!(crate::gpu::metal_sparse_fold_reg8_for_test(), "reg8 test override must be active");
        let (rows, n, k, q) = (180, 65, 70, 11);
        let (src, pads) = make_src_pads(rows, n, Some(q), &mut seed);
        let rhos = make_rhos(rows, k, true, &mut seed);
        let pads_arg = pads.as_ref().map(|v| (v.as_slice(), q));
        let want = a8_reference(&src, rows, n, n, 1, &rhos, pads_arg);
        let calls_before = crate::gpu::metal_sparse_fold_calls_for_test();
        let reg8_before = crate::gpu::metal_sparse_fold_reg8_calls_for_test();
        let fb_before = crate::gpu::metal_sparse_fold_fallbacks_for_test();
        let got = crate::gpu::metal_fold_rows_sparse_for_test(&src, rows, n, n, 1, &rhos, pads_arg)
            .expect("reg8 delegation errored")
            .expect("reg8 delegation unexpectedly fell back for k=70");
        assert_eq!(got, want, "reg8 delegation k=70 output differs");
        assert_eq!(crate::gpu::metal_sparse_fold_calls_for_test() - calls_before, 1);
        assert_eq!(crate::gpu::metal_sparse_fold_reg8_calls_for_test() - reg8_before, 1);
        assert_eq!(crate::gpu::metal_sparse_fold_fallbacks_for_test() - fb_before, 0);
        checked += 1;
    }

    // 7. Large column count (L4: total_cols >= 262,144 forces target == 1 block).
    {
        let (rows, n, k) = (4, 262_144, 4);
        let (src, _) = make_src_pads(rows, n, None, &mut seed);
        let rhos = make_rhos(rows, k, false, &mut seed);
        check_case("large total_cols=262144 (target=1 block)", &src, rows, n, n, 1, &rhos, None);
        checked += 1;
    }

    eprintln!("OPT1-REG8-SPARSE-FOLD-EQUAL: {checked} shapes/edge cases verified word-for-word against per-term host reference");
}

// D63 lane L10 (2026-11-07): the Lean lane's export of this rung's M / A / H openings (test only; the file is in `src/`)
#[path = "../lean_l10_export_tests.rs"]
mod lean_l10_export_tests;
