//! J5 (D63, profile J): TEST-ONLY agreement-corpus exporter for the Lean executable verifier of the B6b tower's
//! later rungs (`formal/ZK60Formal/B6bTowerExec.lean`, checker `formal/ZK60Formal/J5CorpusCheck.lean`).
//!
//! It is a child of `tower::joint`, registered by one `#[cfg(test)] #[path]` line, so it reads the verifier's own
//! private steps (`JointTower::bind`, `JointTower::replay_first`, `Tower::context`, the `SwitchBatch` fields) and
//! changes none of them. The test is `#[ignore]`: run it with `--ignored`; it writes `$J5_CORPUS_OUT`.
//!
//! For every proof it writes the verifier-owned shapes, the outer transcript, the bind inputs, the bind's clone and
//! child states, the first rung's output (the W2 `SwitchBatch` and the W2 root: the abstract component's value), and
//! a list of CASES: wire bytes, the Rust verdict (`DEC` = the decoder refused, `VER` = `verify_attached` refused,
//! `OK` with the new outer state and counter).
//!
//! The wire bytes are written and read by `put_*` / `Rd` in `j5_wire_copy.rs`, which follow `multiproof/src/wide.rs:24-106` and
//! `multiproof/src/wide/tower.rs`, `tower/joint.rs` line for line (this crate cannot depend on `multiproof`, which
//! depends on it). The block form's first opening is a stand-in (`STANDIN` ‖ W2 root), since `FirstWire`'s compact
//! encoding is the first rung's and lives in `multiproof`; the Lean checker hands those bytes to its abstract first
//! rung, which compares them.

use super::super::super::{
    Code, Coins, CpuWideRowEncoder, Geometry, OpenedColumn, Shape, SourceClaims, SourceSchedule, Tower, TowerProof,
};
use super::super::{BaseColumn, BaseProof, LaterRung};
use super::{JointProof, JointTower};
use crate::field::{Fp, Fp2, P};
use crate::row_fold::{native::Column, FoldProof, PadPolicy};
use crate::{EvalSite, Layout, LogicalPart, RowUnion};
use std::fmt::Write as _;
use zkp_core::hashtag::HashTag;
use zkp_core::ntt::NttTables;
use zkp_core::transcript::Transcript;

#[path = "j5_wire_copy.rs"]
mod wire_copy;
use wire_copy::{decode_joint, decode_tower, encode_joint, encode_tower, put_later, standin};

type R<T> = std::result::Result<T, &'static str>;

fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(2 * b.len());
    for x in b {
        write!(s, "{x:02x}").unwrap();
    }
    if s.is_empty() {
        s.push('-');
    }
    s
}

fn fp2s(v: &[Fp2]) -> String {
    let mut b = Vec::with_capacity(16 * v.len());
    for f in v {
        b.extend_from_slice(&f.to_bytes());
    }
    hex(&b)
}

// ---- the corpus lines ----

fn shape_line(out: &mut String, pid: &str, slot: &str, s: Shape) {
    writeln!(out, "SHP {pid} {slot} {:?} {} {} {} {} {}", s.role, s.rows, s.width, s.pads, s.checks, s.code_log)
        .unwrap();
}

fn tr_fields(t: &Transcript) -> String {
    format!("{} {} {}", hex(&t.state()), t.counter(), t.fs_key().map(|k| hex(&k)).unwrap_or_else(|| "N".into()))
}

fn b2_lines(out: &mut String, pid: &str, b: &super::super::super::SwitchBatch, w2_root: &[u8; 32]) {
    writeln!(
        out,
        "B2 {pid} {} {} {} {} {} {}",
        b.rows,
        b.width,
        fp2s(&[b.target]),
        tr_fields(&b.transcript),
        u8::from(b.allow_zero),
        hex(w2_root)
    )
    .unwrap();
    writeln!(out, "B2W {pid} {}", fp2s(&b.weights)).unwrap();
}

/// A damaged copy of the honest bytes and its name.
struct Damage {
    name: String,
    bytes: Vec<u8>,
}

/// Byte offsets of the later parts inside the payload that starts at `start` (after the magic and, for the block
/// form, the first opening): returns (second, third, base) offsets.
fn later_offsets(start: usize, w2: Shape, w3: Shape) -> (usize, usize, usize) {
    let later = |s: Shape| {
        32 + 16 * (1 + 2 * s.row_variables()) + s.checks * (8 + 8 * s.physical_lanes() + 32 + 32 * s.code_log as usize)
    };
    let second = start;
    let third = second + later(w2);
    (second, third, third + later(w3))
}

fn set_word(b: &mut [u8], at: usize, v: u64) {
    b[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

fn add_one(b: &mut [u8], at: usize) {
    let v = u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
    set_word(b, at, if v + 1 >= P { 0 } else { v + 1 });
}

/// The damages applied to the later part of a payload. `second`, `third`, `base` are the byte offsets of the W2 →
/// W3 rung, the W3 → BASE rung and BASE; `w2`, `w3`, `w4` their shapes.
fn later_damages(honest: &[u8], second: usize, third: usize, base: usize, w2: Shape, w3: Shape, w4: Shape) -> Vec<Damage> {
    let mut v = Vec::new();
    let mut d = |name: &str, f: &dyn Fn(&mut Vec<u8>)| {
        let mut b = honest.to_vec();
        f(&mut b);
        v.push(Damage { name: name.into(), bytes: b });
    };
    let col0 = |rung: usize, s: Shape| rung + 32 + 16 * (1 + 2 * s.row_variables());
    let colw = |s: Shape| 8 + 8 * s.physical_lanes() + 32 + 32 * s.code_log as usize;
    let bcol0 = |s: Shape| base + 32 + 16 + 16 * (s.width + s.pads);
    let body = |s: Shape| 8 * s.physical_lanes() + 32 + 32 * s.code_log as usize;
    // decoder refusals
    d("w2_word_noncanonical", &|b| set_word(b, col0(second, w2) + 8, P));
    d("w2_maskSum_noncanonical", &|b| set_word(b, second + 32, P + 5));
    d("w3_round_noncanonical", &|b| set_word(b, third + 32 + 16 + 8, u64::MAX));
    d("w3_index_off_domain", &|b| set_word(b, col0(third, w3), 1u64 << w3.code_log));
    d("base_msg_noncanonical", &|b| set_word(b, base + 48, P));
    d("base_index_off_domain", &|b| set_word(b, bcol0(w4), 1u64 << w4.code_log));
    // verifier refusals
    d("w2_salt_flip", &|b| b[col0(second, w2) + 8 + 8 * w2.physical_lanes()] ^= 1);
    d("w2_word_plus_one", &|b| add_one(b, col0(second, w2) + 8));
    d("w2_path_flip", &|b| b[col0(second, w2) + colw(w2) - 1] ^= 1);
    d("w2_last_col_path_flip", &|b| b[col0(second, w2) + w2.checks * colw(w2) - 1] ^= 1);
    d("w2_index_changed", &|b| {
        let at = col0(second, w2);
        let i = u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
        set_word(b, at, (i + 1) % (1u64 << w2.code_log));
    });
    d("w2_round_plus_one", &|b| add_one(b, second + 32 + 16));
    d("w2_maskSum_plus_one", &|b| add_one(b, second + 32));
    d("w3_root_flip", &|b| b[second + 1] ^= 1);
    d("w3_word_plus_one", &|b| add_one(b, col0(third, w3) + 8 + 8));
    d("w3_salt_flip", &|b| b[col0(third, w3) + 8 + 8 * w3.physical_lanes()] ^= 1);
    d("w3_round_plus_one", &|b| add_one(b, third + 32 + 16 + 16));
    d("base_root_flip", &|b| b[third] ^= 1);
    d("base_maskRoot_flip", &|b| b[base] ^= 1);
    d("base_maskTarget_plus_one", &|b| add_one(b, base + 32));
    d("base_msg_plus_one", &|b| add_one(b, base + 48));
    d("base_pad_plus_one", &|b| add_one(b, base + 48 + 16 * w4.width));
    d("base_data_word_plus_one", &|b| add_one(b, bcol0(w4) + 8));
    d("base_data_path_flip", &|b| b[bcol0(w4) + 8 + body(w4) - 1] ^= 1);
    d("base_mask_path_flip", &|b| b[bcol0(w4) + 8 + 2 * body(w4) - 1] ^= 1);
    d("base_mask_word_plus_one", &|b| add_one(b, bcol0(w4) + 8 + body(w4)));
    d("base_index_changed", &|b| {
        let at = bcol0(w4);
        let i = u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
        set_word(b, at, (i + 1) % (1u64 << w4.code_log));
    });
    v
}

/// D98 milestone 2: damages of J's SOURCE rung (the first rung, a `LaterWire` of the source shape right after the
/// magic), for the Lean executable first rung (`B6bFirstExec.lean`'s `firstJoint`).
fn source_damages(honest: &[u8], src: Shape) -> Vec<Damage> {
    let mut v = Vec::new();
    let mut d = |name: &str, f: &dyn Fn(&mut Vec<u8>)| {
        let mut b = honest.to_vec();
        f(&mut b);
        v.push(Damage { name: name.into(), bytes: b });
    };
    let rung = 8;
    let col0 = rung + 32 + 16 * (1 + 2 * src.row_variables());
    let colw = 8 + 8 * src.physical_lanes() + 32 + 32 * src.code_log as usize;
    d("src_maskSum_plus_one", &|b| add_one(b, rung + 32));
    d("src_round_plus_one", &|b| add_one(b, rung + 32 + 16));
    d("src_round_quadratic_plus_one", &|b| add_one(b, rung + 32 + 16 + 8 + 8));
    d("src_data_word_plus_one", &|b| add_one(b, col0 + 8));
    d("src_u_word_plus_one", &|b| add_one(b, col0 + 8 + 8 * src.rows));
    d("src_salt_flip", &|b| b[col0 + 8 + 8 * src.physical_lanes()] ^= 1);
    d("src_path_flip", &|b| b[col0 + colw - 1] ^= 1);
    d("src_last_col_word_plus_one", &|b| add_one(b, col0 + (src.checks - 1) * colw + 8));
    d("src_index_changed", &|b| {
        let i = u64::from_le_bytes(b[col0..col0 + 8].try_into().unwrap());
        set_word(b, col0, (i + 1) % (1u64 << src.code_log));
    });
    v
}

fn container_damages(honest: &[u8], block: bool) -> Vec<Damage> {
    let mut v = vec![
        Damage { name: "magic".into(), bytes: { let mut b = honest.to_vec(); b[7] ^= 1; b } },
        Damage { name: "truncated".into(), bytes: honest[..honest.len() - 1].to_vec() },
        Damage { name: "trailing".into(), bytes: { let mut b = honest.to_vec(); b.push(0); b } },
        Damage { name: "empty".into(), bytes: Vec::new() },
    ];
    if block {
        v.push(Damage { name: "first_len_plus_one".into(), bytes: { let mut b = honest.to_vec(); b[8] += 1; b } });
        v.push(Damage { name: "first_byte_flip".into(), bytes: { let mut b = honest.to_vec(); b[12] ^= 1; b } });
    } else {
        v.push(Damage { name: "j_first_word_noncanonical".into(), bytes: { let mut b = honest.to_vec(); set_word(&mut b, 8 + 32, P); b } });
        v.push(Damage { name: "j_first_root_flip".into(), bytes: { let mut b = honest.to_vec(); b[8] ^= 1; b } });
    }
    v
}

fn case_line(out: &mut String, pid: &str, name: &str, modifier: &str, outer: &Transcript, verdict: R<Option<Transcript>>, bytes: &[u8]) {
    let v = match verdict {
        Err(_) => "DEC - - -".to_string(),
        Ok(None) => "VER - - -".to_string(),
        Ok(Some(t)) => format!("OK {} {} -", hex(&t.state()), t.counter()),
    };
    writeln!(out, "CASE {pid} {name} {modifier} {} {v} {}", tr_fields(outer), hex(bytes)).unwrap();
}

fn f(a: u64, b: u64) -> Fp2 {
    Fp2::new(Fp::new(a), Fp::new(b))
}

// ---- the block form: the attached fixture of `source/tests.rs:60-155` ----

#[path = "j5_block_fixture.rs"]
mod block_fixture;
use block_fixture::{block, BlockFixture};

fn block_form(out: &mut String, pid: &str) {
    let BlockFixture { tower, proof, claims, balance, a_s, h_s, ac, hc, ntt,
        outer, a_root, h_root } = block();

    // the bind, the child digest, the first rung's output (the abstract component's value)
    let mut trial = Transcript::clone_state(&outer);
    let bound = claims.bind_with_zero_policy(&mut trial, a_root, h_root, true).unwrap();
    let ctx = tower.context(bound.parent);
    let b2 = tower
        .first
        .replay_first(&bound.batch, ctx, a_root, h_root, &proof.first)
        .unwrap()
        .batch_next(&ntt)
        .unwrap();

    writeln!(out, "PROOF {pid} T").unwrap();
    for (slot, s) in [("w2", tower.first.w2), ("w3", tower.second.next), ("w4", tower.third.next)] {
        shape_line(out, pid, slot, s);
    }
    writeln!(out, "CFG {pid} 1 6").unwrap();
    writeln!(out, "ROOTS {pid} {} {}", hex(&a_root), hex(&h_root)).unwrap();
    let va: Vec<Fp2> = ac.iter().map(|c| c.value).collect();
    let vh: Vec<Fp2> = hc.iter().map(|c| c.value).chain([Fp2::ZERO]).collect();
    writeln!(out, "VALS {pid} {} {}", fp2s(&va), fp2s(&vh)).unwrap();
    writeln!(out, "TRIAL {pid} {} {}", hex(&trial.state()), trial.counter()).unwrap();
    writeln!(out, "CTX {pid} {}", hex(&ctx)).unwrap();
    writeln!(out, "FIRST {pid} {}", hex(&standin(&proof.first.w2_root))).unwrap();
    b2_lines(out, pid, &b2, &proof.first.w2_root);
    // D98 milestone 2: the block's first rung for the Lean executable `firstBlockReplay`: A's and H's shapes, the
    // bound batch (its target and its weighted terms, as `from_weighted` built them) and the decoded `Rung`.
    let (fa, fh, _) = tower.first.first_shapes();
    shape_line(out, pid, "a", fa);
    shape_line(out, pid, "h", fh);
    let mut line = format!("BTERMS {pid} {} {}", fp2s(&[bound.batch.targets]), bound.batch.terms_iter().len());
    for t in bound.batch.terms_iter() {
        let point = match t.point {
            None => "N".to_string(),
            Some(p) if p.is_empty() => "E".to_string(),
            Some(p) => fp2s(p),
        };
        write!(line, " {} {} {} {} {}", t.row, t.column, t.len.trailing_zeros(), fp2s(&[t.coefficient]), point).unwrap();
    }
    writeln!(out, "{line}").unwrap();
    let rounds: Vec<Fp2> = proof.first.fold.rounds.iter().flat_map(|r| [r[0], r[1]]).collect();
    writeln!(out, "BFOLD {pid} {} {} {}", hex(&proof.first.w2_root), fp2s(&[proof.first.fold.mask_sum]), fp2s(&rounds))
        .unwrap();
    let words = |c: &Column| {
        let mut b = Vec::with_capacity(8 * c.words.len());
        for w in &c.words {
            b.extend_from_slice(&w.0.to_le_bytes());
        }
        hex(&b)
    };
    let path = |c: &Column| hex(&c.path.concat());
    for oc in &proof.first.old_columns {
        writeln!(out, "BCOL {pid} {} {} {} {} {} {} {}", oc.at, words(&oc.a), hex(&oc.a.salt), path(&oc.a), words(&oc.h),
            hex(&oc.h.salt), path(&oc.h)).unwrap();
    }

    let honest = encode_tower(&proof);
    let run = |bytes: &[u8], claims: &SourceClaims, outer: &Transcript| -> R<Option<Transcript>> {
        let p = decode_tower(&tower, &proof, bytes)?;
        let mut o = Transcript::clone_state(outer);
        Ok(tower.verify_attached(claims, &mut o, a_root, h_root, &p, &ntt).ok().map(|_| o))
    };
    let start = 8 + 4 + standin(&proof.first.w2_root).len();
    let (second, third, base) = later_offsets(start, tower.first.w2, tower.second.next);
    assert_eq!(base, honest.len() - {
        let w4 = tower.third.next;
        32 + 16 + 16 * (w4.width + w4.pads) + w4.checks * (8 + 2 * (8 * w4.physical_lanes() + 32 + 32 * w4.code_log as usize))
    });
    let mut cases = vec![Damage { name: "honest".into(), bytes: honest.clone() }];
    cases.extend(container_damages(&honest, true));
    cases.extend(later_damages(&honest, second, third, base, tower.first.w2, tower.second.next, tower.third.next));
    for c in &cases {
        case_line(out, pid, &c.name, "-", &outer, run(&c.bytes, &claims, &outer), &c.bytes);
    }
    // bind-level cases: an outer transcript without a profile key; a changed A value
    let legacy = Transcript::new(b"untagged legacy");
    case_line(out, pid, "legacy_outer", "-", &legacy, run(&honest, &claims, &legacy), &honest);
    let mut ac2 = ac.clone();
    ac2[0].value = ac2[0].value.add(Fp2::ONE);
    let claims2 = SourceClaims::new(a_s, h_s, &ac2, &hc, &balance).unwrap();
    case_line(out, pid, "a_value_plus_one", "va0+1", &outer, run(&honest, &claims2, &outer), &honest);
    // the outer transcript one draw later
    let mut later = Transcript::clone_state(&outer);
    let _ = later.challenge_fp2();
    case_line(out, pid, "outer_advanced", "-", &later, run(&honest, &claims, &later), &honest);
}

// ---- J's form ----

struct JSpec {
    width_log: u32,
    message_words: usize,
    sites: usize,
    source: PadPolicy,
    source_log: u32,
    w2: Code,
    w3: Code,
    w4: Code,
    ntt_log: u32,
    part_log: u32,
}

fn joint_form(out: &mut String, pid: &str, spec: &JSpec, full_cases: bool) {
    let layout = Layout::new(spec.width_log, spec.message_words, spec.sites).unwrap();
    let jt = JointTower::new(layout, spec.source, spec.source_log, spec.w2, spec.w3, spec.w4).unwrap();
    let ntt = NttTables::new(spec.ntt_log);
    let mut coins = Coins::from_os().unwrap();
    let message: Vec<Fp> = (0..spec.message_words).map(|_| coins.base()).collect();
    let masks: Vec<[Fp; 2]> = (0..spec.sites).map(|_| [coins.base(), coins.base()]).collect();
    let mut fill = Coins::from_os().unwrap();
    let packed = layout.pack_owned(message, &masks, || fill.base()).unwrap();
    let points: Vec<Vec<Fp2>> =
        (0..spec.sites).map(|_| (0..spec.part_log).map(|_| coins.extension()).collect()).collect();
    let width = 1usize << spec.width_log;
    let parts: Vec<[LogicalPart<'_>; 1]> = (0..spec.sites)
        .map(|s| {
            [LogicalPart {
                offset: (s * width / 2 + 3 * s) % (spec.message_words - (1 << spec.part_log)),
                log: spec.part_log,
                coefficient: f(3 + s as u64, 5),
                point: Some(&points[s]),
            }]
        })
        .collect();
    let sites_in: Vec<EvalSite<'_>> = (0..spec.sites)
        .map(|s| EvalSite { ordinal: s, parts: &parts[s], mask_coefficient: f(7 + s as u64, 11) })
        .collect();
    let claims = layout.eval_claims(&sites_in).unwrap();
    let sites: Vec<(crate::Claim, Fp2)> =
        claims.into_iter().map(|c| { let v = c.evaluate(&packed).unwrap(); (c, v) }).collect();
    let source = jt.commit_owned(packed, &ntt, &mut coins, &CpuWideRowEncoder).unwrap();
    let root = source.root();
    let tag = HashTag::for_profile("j5-joint-test-only-outer");
    let mut outer = Transcript::new_tagged(b"j5-joint-fixture", *tag.transcript_key().unwrap());
    outer.absorb(b"J", &root);
    let _ = outer.challenge_fp2();
    let mut pr = Transcript::clone_state(&outer);
    let proof = jt.prove_attached(source, &sites, &mut pr, &ntt, &mut coins).unwrap();

    let mut trial = Transcript::clone_state(&outer);
    let (batch, child) = jt.bind(root, &sites, &mut trial).unwrap();
    let child_copy = Transcript::clone_state(&child);
    let b2 = jt.replay_first(&batch, child, root, &proof.first, &ntt).unwrap();

    let ws = jt.wire_shapes();
    writeln!(out, "PROOF {pid} J").unwrap();
    for (slot, s) in [("src", ws.source), ("w2", ws.w2), ("w3", ws.w3), ("w4", ws.w4)] {
        shape_line(out, pid, slot, s);
    }
    writeln!(out, "CFG {pid} 1 {}", spec.ntt_log).unwrap();
    writeln!(out, "JCFG {pid} {}", spec.sites).unwrap();
    writeln!(out, "ROOT {pid} {}", hex(&root)).unwrap();
    for (o, (c, v)) in sites.iter().enumerate() {
        let kind = match c.kind {
            crate::ClaimKind::Site(i) => i.to_string(),
            _ => "N".into(),
        };
        let mut line = format!("SITE {pid} {o} {kind} {} {} {}", u8::from(c.layout == layout), fp2s(&[*v]), c.terms.len());
        for t in &c.terms {
            let point = match &t.point {
                None => "N".to_string(),
                Some(p) if p.is_empty() => "E".to_string(),
                Some(p) => fp2s(p),
            };
            write!(line, " {} {} {} {} {}", t.row, t.column, t.log, fp2s(&[t.coefficient]), point).unwrap();
        }
        writeln!(out, "{line}").unwrap();
    }
    writeln!(out, "TRIAL {pid} {} {}", hex(&trial.state()), trial.counter()).unwrap();
    writeln!(out, "CHILD {pid} {} {}", hex(&child_copy.state()), child_copy.counter()).unwrap();
    let mut fb = Vec::new();
    put_later(&mut fb, &proof.first);
    writeln!(out, "FIRST {pid} {}", hex(&fb)).unwrap();
    b2_lines(out, pid, &b2, &proof.first.next_root);

    let honest = encode_joint(&proof);
    assert_eq!(honest.len() as u128, jt.ordinary_payload_bytes() + 8);
    let run = |bytes: &[u8], sites: &[(crate::Claim, Fp2)], outer: &Transcript| -> R<Option<Transcript>> {
        let p = decode_joint(&jt, bytes)?;
        let mut o = Transcript::clone_state(outer);
        Ok(jt.verify_attached(root, sites, &mut o, &p, &ntt).ok().map(|_| o))
    };
    let start = 8 + fb.len();
    let (second, third, base) = later_offsets(start, ws.w2, ws.w3);
    let mut cases = vec![Damage { name: "honest".into(), bytes: honest.clone() }];
    let mut more = container_damages(&honest, false);
    more.extend(later_damages(&honest, second, third, base, ws.w2, ws.w3, ws.w4));
    more.extend(source_damages(&honest, ws.source));
    if !full_cases {
        let keep = ["truncated", "w2_word_noncanonical", "w2_salt_flip", "w3_round_plus_one", "base_maskTarget_plus_one",
            "base_mask_path_flip", "base_msg_plus_one", "src_round_plus_one", "src_salt_flip", "src_u_word_plus_one"];
        more.retain(|d| keep.contains(&d.name.as_str()));
    }
    cases.extend(more);
    for c in &cases {
        case_line(out, pid, &c.name, "-", &outer, run(&c.bytes, &sites, &outer), &c.bytes);
    }
    let legacy = Transcript::new(b"untagged legacy");
    case_line(out, pid, "legacy_outer", "-", &legacy, run(&honest, &sites, &legacy), &honest);
    let mut s2: Vec<_> = sites.clone();
    s2[0].1 = s2[0].1.add(Fp2::ONE);
    case_line(out, pid, "site_value_plus_one", "v0+1", &outer, run(&honest, &s2, &outer), &honest);
    if full_cases {
        let mut s3: Vec<_> = sites.clone();
        s3[0].1 = Fp2::new(Fp(P), s3[0].1.c1);
        case_line(out, pid, "site_value_noncanonical", "v0nc", &outer, run(&honest, &s3, &outer), &honest);
        let s4: Vec<_> = sites[..sites.len() - 1].to_vec();
        case_line(out, pid, "site_dropped", "drop", &outer, run(&honest, &s4, &outer), &honest);
        let mut s5: Vec<_> = sites.clone();
        s5.swap(0, 1);
        case_line(out, pid, "sites_swapped", "swap01", &outer, run(&honest, &s5, &outer), &honest);
    }
}

#[test]
#[ignore = "writes the J5 agreement corpus to $J5_CORPUS_OUT; run with --ignored"]
fn j5_tower_corpus_export() {
    let path = std::env::var("J5_CORPUS_OUT").expect("set J5_CORPUS_OUT");
    let mut out = String::from("J5 corpus v1\n");
    let p3 = PadPolicy { words_per_row: 3, sample_count: 3 };
    block_form(&mut out, "T1");
    block_form(&mut out, "T2");
    let small = JSpec {
        width_log: 3,
        message_words: 24,
        sites: 2,
        source: p3,
        source_log: 5,
        w2: Code { width: 8, policy: p3, code_log: 5 },
        w3: Code { width: 8, policy: p3, code_log: 5 },
        w4: Code { width: 32, policy: p3, code_log: 6 },
        ntt_log: 6,
        part_log: 2,
    };
    joint_form(&mut out, "J1", &small, true);
    joint_form(&mut out, "J2", &small, true);
    if std::env::var("J5_INSTALLED").map(|v| v == "1").unwrap_or(false) {
        // J's installed geometry (`joint_boundary.rs`, J1 record rows 24-34): 2^19-wide planes, 27 planes, 54 sites,
        // source policy 275 and code 2^20, W2 (2^14, 120, 2^18), W3 (2^10, 120, 2^14), W4 (2^11, 120, 2^15).
        let p275 = PadPolicy { words_per_row: 275, sample_count: 275 };
        let p120 = PadPolicy { words_per_row: 120, sample_count: 120 };
        let installed = JSpec {
            width_log: 19,
            message_words: 27 << 19,
            sites: 54,
            source: p275,
            source_log: 20,
            w2: Code { width: 1 << 14, policy: p120, code_log: 18 },
            w3: Code { width: 1 << 10, policy: p120, code_log: 14 },
            w4: Code { width: 1 << 11, policy: p120, code_log: 15 },
            ntt_log: 20,
            part_log: 4,
        };
        joint_form(&mut out, "JI", &installed, false);
    }
    std::fs::write(&path, &out).unwrap();
    let cases = out.lines().filter(|l| l.starts_with("CASE ")).count();
    let ok = out.lines().filter(|l| l.starts_with("CASE ") && l.split(' ').nth(7) == Some("OK")).count();
    println!("J5 corpus: {} bytes, {cases} cases ({ok} accepted), written to {path}", out.len());
}
