//! **D55 PROTOTYPE TESTS (2026-11-01).** TEST CODE ONLY.
//!
//! At the cheapest run shape that already has a run test — native R13's h24
//! development rung (`R13_RUNG_H24`, T32, width 384), from Sol's public
//! synthetic loader fixture `r13-h24-wide`, as D12a's
//! `accuracy_two_stage_private_boundary_with_different_gate_shifts_verifies`
//! builds it (`HL_R13_LOADER_FIXTURES`, or the native tree's sibling
//! `loader-fixtures/`) — three stages that alternate layer 0's block and its
//! other-gate twin:
//!
//! * honest fork runs verify at every worker count, with the verifier's forks
//!   on one thread and on three; a changed byte in the head, a fork or the
//!   tail is refused;
//! * D12a's run on the same statement still proves and verifies; the fork
//!   profile is another transcript (binding, parameter line), CS-7 does not
//!   register it, and neither receipt verifies under the other profile;
//! * the four malicious-receipt controls the ruling names (a fork-index swap,
//!   a stale fork state, a boundary root absorbed after a fork, a claim raised
//!   on a fork but not joined) are each REJECTED, first with the cheater's own
//!   position tags and then with forged honest tags (so the rejection comes
//!   from the Fiat-Shamir chain itself); a claim neither joined nor opened is
//!   refused by the prover's own boundary audit.
//! * **D55 review F2**: a fork-index swap of two forks that carry the SAME
//!   block is rejected, and VERIFIES under the mutation that drops the index
//!   from the derivation — so the index, and nothing else, separates them.
//! * **D55 review F1**: FALSE statements through the fork path, at the rung-G
//!   development run (`L = 3`, D12a's own harness): the headline negative
//!   test at the interior boundary `B_1` (both variants) and all twenty-seven
//!   single-block tamper families on the interior fork, each REJECTED by
//!   `verify_run_with_forks` while the (cheating) prover makes the receipt;
//!   and the F5 control that the CS-3 switch really reaches the fork worker.
//! * **F3 / F4 / F5** in every honest proof's stats: `L + 1` generators, the
//!   calling thread's switches in every fork, the joined claim lists at the
//!   census formula's length.
//!
//! The `#[ignore]`d `d55_ab_one_request_serial_against_forks` is the A/B: one
//! request, W16 8B T128 at its true geometry with synthetic (diagonal) public
//! weights, a `HL_D55_L`-block run (default 32), D12a serial against the fork
//! run at `HL_D55_WORKERS` (default 1,2,4,6). Run it guarded, alone, with
//! `HL_GPU=1 HL_PB_ORACLE=0` and never with `HL_METAL_TIMING=1`.

use super::*;
use crate::private_block::accuracy_public::AccuracyPublic;
use crate::private_block::layout::{Ids, A_X};
use crate::private_block::run::{self as run, RunShape, RunStatement, RunWitnessSource};
use crate::private_block::trained_block::TrainedExport;
use crate::private_block::trained_statement::{IntegerCalibration, LayerRecord, ModelSource, Provenance, SourceKind, TrainedModelStatement};
use crate::private_block::witness::{self, Witness};
use crate::private_block::{prepare_endpoints, BlockPublic, Endpoints, IoSpec};
use std::path::PathBuf;
use std::time::Instant;

fn fixtures() -> PathBuf {
    std::env::var_os("HL_R13_LOADER_FIXTURES").map(PathBuf::from).unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../loader-fixtures"))
}

/// the run's private inputs, built before the run (the sealing pass): every
/// witness and every padded boundary plane
struct Chain {
    witnesses: Vec<Option<Witness>>,
    planes: Vec<Vec<i16>>,
    /// D60 (a cheating prover's witness, test only): `(block, plane, word)`
    /// has its low bit flipped when the block's witness is handed out (a
    /// byte limb stays a byte, so every lookup still hits)
    tamper: Option<(usize, usize, usize)>,
}

impl RunWitnessSource for Chain {
    fn witness(&mut self, k: usize) -> Result<Witness, String> {
        let mut w = self.witnesses.get_mut(k).and_then(Option::take).ok_or_else(|| format!("witness {k} was consumed"))?;
        if let Some((blk, plane, at)) = self.tamper {
            if blk == k {
                w.planes[plane][at] ^= 1;
            }
        }
        Ok(w)
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
        self.planes.get(k).cloned().ok_or_else(|| format!("no boundary {k}"))
    }
}

/// **D64 / H124c: the witness ON the clock.** The fork prover's feeder pulls
/// block `k`'s witness just in time (`run_fork.rs`, phase 2). Builder threads
/// (`jit_builder`) fill `built` from the chain's block inputs, at most `ahead`
/// blocks beyond the last one taken, so building overlaps the forks' proving.
/// The sealing pass that fixes the block inputs and boundary planes is timed
/// separately.
struct JitState {
    built: Vec<Option<Result<Witness, String>>>,
    given: Vec<bool>,
    taken: usize,
    stop: bool,
}

struct Jit<'a> {
    state: &'a std::sync::Mutex<JitState>,
    cv: &'a std::sync::Condvar,
    planes: &'a [Vec<i16>],
}

impl RunWitnessSource for Jit<'_> {
    fn witness(&mut self, k: usize) -> Result<Witness, String> {
        let mut g = self.state.lock().map_err(|_| "jit: the state lock is poisoned".to_string())?;
        if k >= g.built.len() || g.given[k] {
            return Err(format!("jit: witness {k} does not exist or was consumed"));
        }
        loop {
            if let Some(r) = g.built[k].take() {
                g.given[k] = true;
                g.taken = g.taken.max(k + 1);
                self.cv.notify_all();
                return r;
            }
            g = self.cv.wait(g).map_err(|_| "jit: the state lock is poisoned".to_string())?;
        }
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
        self.planes.get(k).cloned().ok_or_else(|| format!("no boundary {k}"))
    }
}

/// one builder thread of [`Jit`]: takes the next block, waits until it is
/// within `ahead` of the feeder, builds it, stores it; stops when told or out
/// of blocks. The feeder's block `taken` is never made to wait (`ahead >= 1`).
fn jit_builder(state: &std::sync::Mutex<JitState>, cv: &std::sync::Condvar, next: &std::sync::atomic::AtomicUsize, ahead: usize, build: &(dyn Fn(usize) -> Result<Witness, String> + Sync)) {
    loop {
        let k = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        {
            let Ok(mut g) = state.lock() else { return };
            if k >= g.built.len() {
                return;
            }
            while !g.stop && k >= g.taken + ahead.max(1) {
                let Ok(n) = cv.wait(g) else { return };
                g = n;
            }
            if g.stop {
                return;
            }
        }
        let w = build(k);
        let Ok(mut g) = state.lock() else { return };
        g.built[k] = Some(w);
        cv.notify_all();
    }
}

/// a padded `[t_pad, d_pad]` plane's true `[T, width]` words
fn unpad(sh: &crate::private_block::shape::Shape, plane: &[i16]) -> Vec<i16> {
    (0..sh.tokens).flat_map(|t| (0..sh.width).map(move |i| (t, i))).map(|(t, i)| plane[t * sh.d_pad + i]).collect()
}

struct Rung {
    st: RunStatement,
    blocks: Vec<BlockPublic>,
    src: Chain,
    owners: Option<Endpoints>,
}

/// The PUBLIC side of an `l`-stage run at the R13 h24 rung (what a verifier
/// in a fresh process rebuilds from the fixture alone): stage 0 is the
/// fixture's layer 0, odd stages its other-gate twin (`(-4, -13)`, as the
/// D12a two-stage test), even stages layer 0's block again.
struct RungPublic {
    ex: TrainedExport,
    seed: crate::private_block::shape::Shape,
    shapes: Vec<crate::private_block::shape::Shape>,
    blocks: Vec<BlockPublic>,
    model: TrainedModelStatement,
}

fn rung_public(l: usize) -> RungPublic {
    let path = fixtures().join("r13-h24-wide");
    assert!(path.join("profile.json").exists(), "the R13 loader fixture {} is missing: set HL_R13_LOADER_FIXTURES (results/zk60_1b_native_20261017/r13/loader-fixtures)", path.display());
    let mut ex = TrainedExport::load(&path).unwrap();
    ex.accuracy_dd = false;
    ex.source.checkpoint_layers = l as u32;
    let c = ex.run_constants(&[0]).unwrap();
    let seed = ex.shape_for(&c).unwrap();
    let first = ex.load_layer(&seed, &c, 0, false).unwrap();
    let a = first.blk.accuracy().unwrap();
    let changed = AccuracyPublic::new(a.stack(), a.geometry(), a.base(), (-4, -13), a.multipliers().clone(), a.groups().to_vec(), a.group_ids().to_vec(), a.raw_tables().to_vec()).unwrap();
    let twin = first.blk.clone().with_accuracy(changed);
    let (mut blocks, mut records) = (Vec::with_capacity(l), Vec::with_capacity(l));
    for k in 0..l {
        if k == 0 {
            blocks.push(first.blk.clone());
            records.push(first.record.clone());
            continue;
        }
        let b = if k % 2 == 1 { twin.clone() } else { first.blk.clone() };
        let mut r = LayerRecord::of_block(k as u32, &b, vec![]);
        r.manifest_sha256 = [52 + k as u8; 32];
        records.push(r);
        blocks.push(b);
    }
    let shapes: Vec<_> = records.iter().map(|r| r.shape_at(&seed).unwrap()).collect();
    let model = ex.statement_of_records(&seed, &c, records).unwrap();
    RungPublic { ex, seed, shapes, blocks, model }
}

/// D60: how a rung chain departs from the honest one (the false statements)
#[derive(Clone, Copy, Debug, PartialEq)]
enum Tweak {
    Honest,
    /// `B_k` holds block `k`'s output with word 0 (a true support position)
    /// moved by one, and block `k + 1` is run on what `B_k` holds: only block
    /// `k`'s outgoing equality (fork `k`, slot 22) can object
    MoveBoundary(usize),
    /// `B_k` holds block `k`'s TRUE output, and block `k + 1` is run on it
    /// with word 0 moved by one: block `k + 1`'s incoming equality (fork
    /// `k + 1`, slot 21) objects
    OffInput(usize),
}

/// An `l`-stage run at the R13 h24 rung ([`rung_public`]); the witness chain
/// is built honestly from the fixture's public sequence.
fn rung(l: usize, context: u8) -> Rung {
    rung_with(l, context, Tweak::Honest)
}

fn rung_with(l: usize, context: u8, tweak: Tweak) -> Rung {
    let RungPublic { ex, seed, shapes, blocks, model } = rung_public(l);
    let (mut x, _) = ex.load_seq(&shapes[0], "public", 0).unwrap();
    let ids = Ids::new(&seed).unwrap();
    let (mut witnesses, mut planes, mut input, mut output) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for k in 0..l {
        let w = witness::build_for_block(&shapes[k], &blocks[k], &x).unwrap_or_else(|e| panic!("stage {k} of the R13 rung chain ({tweak:?}) is not admissible: {e}"));
        if k == 0 {
            input = w.planes[ids.at(A_X)].iter().map(|&v| v as i16).collect();
        }
        let mut out = w.output().unwrap();
        if tweak == Tweak::MoveBoundary(k) {
            out[0] += 1;
        }
        x = unpad(&seed, &out);
        if tweak == Tweak::OffInput(k) {
            x[0] += 1;
        }
        if k + 1 < l {
            planes.push(out);
        } else {
            output = out;
        }
        witnesses.push(Some(w));
    }
    let ctx = [context; 32];
    let (expected, owners) = prepare_endpoints(IoSpec::new_shaped(&seed, ctx, 0, 0).unwrap(), &input, &output).unwrap();
    let st = RunStatement::new_bound(RunShape::accuracy(seed, l).unwrap(), ctx, expected, &blocks, &vec![(0, 0); l], &model).unwrap();
    Rung { st, blocks, src: Chain { witnesses, planes, tamper: None }, owners: Some(owners) }
}

fn prove_forks(r: &mut Rung, workers: usize) -> (ForkReceipt, ForkStats) {
    let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    let (rc, stats) = prove_run_with_forks(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), workers).expect("the honest D55 fork run proves");
    honest_stats_hold(&r.st, &stats);
    (rc, stats)
}

/// What every honest proof's stats must say (D55 review F3, F4, F5): `L + 1`
/// generators; every fork's worker held exactly the calling thread's test
/// switches; every joined claim list is the census formula's length.
fn honest_stats_hold(st: &RunStatement, stats: &ForkStats) {
    let l = st.rs().l();
    assert_eq!(stats.generators, l + 1, "an L{l} fork run did not construct exactly L + 1 generators (F4)");
    let here = ForkHooks::capture();
    assert_eq!(stats.fork_hooks.len(), l, "not every fork reported its switches (F5)");
    assert!(stats.fork_hooks.iter().all(|h| *h == here), "a fork worker did not hold the calling thread's switches (F5): {:?} against {here:?}", stats.fork_hooks);
    let want = io_claim_list_len(st.rs().sh());
    assert!(stats.join_claim_bytes.iter().all(|c| *c == [want, want]), "a joined claim list is not the census formula's {want} bytes (F3): {:?}", stats.join_claim_bytes);
}

fn flipped(v: &[u8]) -> Vec<u8> {
    let mut b = v.to_vec();
    let mid = b.len() / 2;
    b[mid] ^= 1;
    b
}

// ------------------------------------------------------------------ honest runs

/// **Honest fork runs verify**, at two and three stages, at every worker
/// count, with the verifier's forks serial and parallel; a changed byte in
/// the head, in a fork frame or in the tail is refused.
#[test]
fn d55_honest_fork_runs_verify_at_every_worker_count() {
    for (l, workers) in [(2usize, 2usize), (3, 1), (3, 2), (3, 3)] {
        let mut r = rung(l, 70 + (10 * l + workers) as u8);
        let (rc, stats) = prove_forks(&mut r, workers);
        let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
        for vw in [1usize, 3] {
            verify_run_with_forks(&fr, &r.blocks, &rc, vw).unwrap_or_else(|e| panic!("L{l} workers {workers}: the honest D55 fork run does not verify (verifier threads {vw}): {e}"));
        }
        assert_eq!(rc.head.len(), super::super::super::wire::fork::head_len(l));
        let mut refusals = Vec::new();
        let bad_head = ForkReceipt { head: flipped(&rc.head), ..rc.clone() };
        let mut bad_fork = rc.clone();
        bad_fork.forks[l - 1] = flipped(&rc.forks[l - 1]);
        let bad_tail = ForkReceipt { tail: flipped(&rc.tail), ..rc.clone() };
        for (what, bad) in [("head", bad_head), ("last fork", bad_fork), ("tail", bad_tail)] {
            let e = verify_run_with_forks(&fr, &r.blocks, &bad, 3).err().unwrap_or_else(|| panic!("L{l}: A CHANGED BYTE IN THE {what} VERIFIED"));
            refusals.push(format!("{what}: {}", e.chars().take(90).collect::<String>()));
        }
        eprintln!(
            "D55 | honest | L{l} workers {workers}: {} B (head {} B, forks {:?} B, tail {} B); preflight {:.2} s, commit {:.2} s, forks {:.2} s (core {:?}), join {:.2} s; verifies with 1 and 3 verifier threads; changed bytes refused ({})",
            rc.bytes(),
            rc.head.len(),
            rc.forks.iter().map(Vec::len).collect::<Vec<_>>(),
            rc.tail.len(),
            stats.preflight_s,
            stats.commit_s,
            stats.forks_s,
            stats.fork_core_s.iter().map(|s| format!("{s:.2}")).collect::<Vec<_>>(),
            stats.join_s,
            refusals.join("; ")
        );
    }
}

// ------------------------------------------------------------------ D12a and the profile boundary

/// **D12a is untouched, and the two profiles do not cross.** The D12a run on
/// the same rung statement proves and verifies as before; the fork profile of
/// that statement has another binding and another parameter line, CS-7
/// refuses its string, and neither receipt verifies under the other profile.
#[test]
fn d55_the_d12a_run_is_unchanged_and_the_two_profiles_do_not_cross() {
    let mut a = rung(3, 81);
    let mut segs: Vec<Vec<u8>> = Vec::new();
    run::prove_run(&a.st, &a.blocks, &mut a.src, a.owners.take().unwrap(), &mut |k, b| {
        assert_eq!(k, segs.len());
        segs.push(b);
        Ok(())
    })
    .expect("the D12a run proves");
    run::verify_run(&a.st, &a.blocks, &segs).expect("the D12a run verifies");
    let fra = ForkRun::new(&a.st, D55OptIn::unreviewed_prototype()).unwrap();
    eprintln!("D55 | census | {}", fra.census().unwrap());
    assert_ne!(fra.binding().unwrap(), a.st.binding().unwrap(), "the fork profile shares D12a's run binding");
    // F3: the fork run's header is D12a's six absorbs under its OWN
    // constructor — rebuilt here from the public words under the D55 profile
    // string it is the binding, and under the base profile string it is not
    // D60: the R13 rung is an eligible base, so its fork run hashes under its
    // REGISTERED D55 profile, the marker and the base
    assert_eq!(fra.profile(), run::RUN_PROFILE_D55_R13_RUNG_H24, "the R13 rung's fork run is not under its registered D55 profile");
    assert_eq!(fra.profile(), fork_profile_for(a.st.rs().profile()));
    assert!(fra.is_registered());
    assert_ne!(fra.profile(), a.st.rs().profile());
    let header_under = |domain: &str| -> Digest {
        let st = &a.st;
        let sh = &st.rs.sh;
        let mut tr = protocol::tagged_transcript(sh, domain.as_bytes());
        let mut shape_bytes = Vec::new();
        for v in [st.rs.l, sh.tokens, sh.width, sh.hidden, sh.q_heads, sh.kv_heads, sh.head_dim] {
            shape_bytes.extend_from_slice(&(v as u64).to_le_bytes());
        }
        tr.absorb(b"run-shape", &shape_bytes);
        tr.absorb(b"expected-IO", &st.expected.to_bytes());
        tr.absorb(b"public-statement", &st.public_statement());
        tr.absorb(b"parameters", fra.parameter_line().unwrap().as_bytes());
        tr.absorb(b"calibration", &st.calibration);
        tr.absorb(b"schedule", &fra.schedule_digest().unwrap());
        tr.state()
    };
    assert_eq!(header_under(fra.profile()), fra.binding().unwrap(), "the fork run's transcript is not constructed under its own D55 profile string (F3)");
    assert_ne!(header_under(a.st.rs().profile()), fra.binding().unwrap(), "the fork run's transcript is constructed under the BASE profile string (F3)");
    let (pl_a, pl_f) = (a.st.parameter_line().unwrap(), fra.parameter_line().unwrap());
    assert!(pl_a.ends_with("/one-run-one-transcript") && pl_f.ends_with("/d55-commit-fork-join-registered-d60"), "{pl_a} / {pl_f}");
    assert_eq!(pl_a.strip_suffix("/one-run-one-transcript"), pl_f.strip_suffix("/d55-commit-fork-join-registered-d60"), "the fork line moved more than its construction clause");
    // the fork string is no run profile CS-7 registers
    let leaked: &'static str = Box::leak(fra.profile().to_string().into_boxed_str());
    let e = RunShape::new(a.st.rs().sh().clone(), 3, leaked).err().expect("THE D55 FORK PROFILE IS A REGISTERED RUN PROFILE");
    assert!(e.contains("CS-7"), "{e}");
    // a fork receipt is not a D12a receipt, and D12a segments are not forks
    let mut b = rung(3, 82);
    let (rc, _) = prove_forks(&mut b, 3);
    let e1 = run::verify_run(&b.st, &b.blocks, &rc.forks).err().expect("D55 FORK FRAMES VERIFIED AS D12a SEGMENTS");
    let frb = ForkRun::new(&b.st, D55OptIn::unreviewed_prototype()).unwrap();
    let e2 = verify_run_with_forks(&frb, &b.blocks, &ForkReceipt { forks: segs.clone(), ..rc.clone() }, 3).err().expect("D12a SEGMENTS VERIFIED AS D55 FORKS");
    verify_run_with_forks(&frb, &b.blocks, &rc, 3).expect("the fork receipt itself verifies");
    eprintln!("D55 | profiles | D12a L3 proves and verifies ({} B); fork binding and line differ; CS-7: {}; fork frames as D12a segments: {e1}; D12a segments as forks: {e2}", segs.iter().map(Vec::len).sum::<usize>(), e.chars().take(80).collect::<String>());
}

// ------------------------------------------------------------------ the four controls

/// a cheating prover's complete receipt, verified by the honest verifier;
/// returns the rejection
fn control(t: ForkTamper, forge: bool, context: u8) -> String {
    let mut r = rung(3, context);
    let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    let (rc, _) = prove_run_with_forks_tampered(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), 3, t, forge).unwrap_or_else(|e| panic!("the cheating prover ({t:?}) did not make a receipt: {e}"));
    let e = verify_run_with_forks(&fr, &r.blocks, &rc, 3).err().unwrap_or_else(|| panic!("THE D55 CONTROL {t:?} (forged tags: {forge}) VERIFIED"));
    eprintln!("D55 CONTROL | {t:?} | forged tags {forge} | REJECTED: {e}");
    e
}

/// the forged-tag variant must be refused by the chain, not by a tag compare
fn not_a_tag_refusal(t: ForkTamper, e: &str) {
    assert!(!e.contains(" tag "), "{t:?} with forged tags was refused only by a position-tag comparison: {e}");
}

/// **Control 1: a fork-index swap.** Blocks 0 and 1 are each proved on the
/// other's fork (index and block digest) and emitted at their own positions.
#[test]
fn d55_control_a_fork_index_swap_is_rejected() {
    let t = ForkTamper::ForkIndexSwap { a: 0, b: 1 };
    let e = control(t, false, 101);
    assert!(e.contains("fork 0") && e.contains("start tag"), "{e}");
    let t = ForkTamper::ForkIndexSwap { a: 1, b: 2 };
    let e = control(t, true, 102);
    assert!(e.contains("fork 1"), "{e}");
    not_a_tag_refusal(t, &e);
}

/// **Control 2: a stale fork state.** The join absorbs fork 1's START state,
/// which binds none of its messages.
#[test]
fn d55_control_a_stale_fork_state_is_rejected() {
    let t = ForkTamper::StaleForkState { block: 1 };
    let e = control(t, false, 103);
    assert!(e.contains("S1 tag"), "{e}");
    let e = control(t, true, 104);
    assert!(e.contains("boundary 0"), "{e}");
    not_a_tag_refusal(t, &e);
}

/// **Control 3: a boundary root absorbed after a fork.** `B_1`'s root is left
/// out of `S0` and absorbed at the join, after every fork's challenges.
#[test]
fn d55_control_a_boundary_root_absorbed_after_a_fork_is_rejected() {
    let t = ForkTamper::RootAfterFork { boundary: 1 };
    let e = control(t, false, 105);
    assert!(e.contains("S0 tag"), "{e}");
    let e = control(t, true, 106);
    assert!(e.contains("fork 0"), "{e}");
    not_a_tag_refusal(t, &e);
}

/// **Control 4: a claim raised on a fork but not joined.** Fork 1's slot-22
/// claims (on `B_1`) are opened but left out of the join; and, as a second
/// case, a cheater that also leaves them out of `B_0`'s opening is refused by
/// its own boundary audit before any receipt exists.
#[test]
fn d55_control_a_claim_raised_on_a_fork_but_not_joined_is_rejected() {
    let t = ForkTamper::ClaimNotJoined { block: 1 };
    let e = control(t, false, 107);
    assert!(e.contains("S1 tag"), "{e}");
    let e = control(t, true, 108);
    assert!(e.contains("boundary 0"), "{e}");
    not_a_tag_refusal(t, &e);
    // neither joined nor opened: the one opening of B_0 is audited for both sites
    let mut r = rung(3, 109);
    let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    let t = ForkTamper::ClaimNotJoinedNorOpened { block: 0 };
    let e = prove_run_with_forks_tampered(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), 3, t, true).err().expect("A BOUNDARY WAS OPENED WITHOUT ONE OF ITS TWO CLAIM SITES");
    assert!(e.contains("boundary 0"), "{e}");
    eprintln!("D55 CONTROL | {t:?} | REFUSED BY THE PROVER'S OWN AUDIT: {e}");
}

/// a receipt's frames swapped in place (a reordering, not a cheating prover)
#[test]
fn d55_swapped_fork_frames_are_rejected() {
    let mut r = rung(3, 110);
    let (mut rc, _) = prove_forks(&mut r, 3);
    rc.forks.swap(0, 1);
    let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    let e = verify_run_with_forks(&fr, &r.blocks, &rc, 3).err().expect("SWAPPED FORK FRAMES VERIFIED");
    assert!(e.contains("fork 0"), "{e}");
    eprintln!("D55 | swapped frames | REJECTED: {e}");
}

/// **Control 1b (D55 review F2): a fork-index swap of two forks that carry
/// the SAME block.** At this rung stages 0 and 2 are both layer 0's block,
/// so the two forks' block digests are equal and the index is the only thing
/// that separates their derivations. With forged tags the swap is REJECTED by
/// the chain. Then the MUTATION the review names — the index dropped from the
/// fork derivation on both sides ([`DropForkIndex`], carried into every
/// worker by the F5 hooks) — makes the very same cheat VERIFY, so this
/// control is the one that shows the index is in the derivation; and under
/// that mutation a swap of two forks with DIFFERENT blocks (1 and 2) is still
/// rejected, by the digest.
#[test]
fn d55_control_a_same_block_fork_swap_is_caught_only_by_the_index() {
    let t = ForkTamper::ForkIndexSwap { a: 0, b: 2 };
    let mut r = rung(3, 111);
    assert_eq!(r.st.block_digests[0], r.st.block_digests[2], "forks 0 and 2 do not carry the same block, so this control would not isolate the index");
    assert_ne!(r.st.block_digests[1], r.st.block_digests[2]);
    let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    let (rc, _) = prove_run_with_forks_tampered(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), 3, t, true).expect("the cheating prover made a receipt");
    let e = verify_run_with_forks(&fr, &r.blocks, &rc, 3).err().unwrap_or_else(|| panic!("THE SAME-BLOCK FORK SWAP {t:?} (forged tags) VERIFIED"));
    assert!(e.contains("fork 0"), "{e}");
    not_a_tag_refusal(t, &e);
    eprintln!("D55 CONTROL | {t:?} (one block at both forks) | forged tags true | REJECTED: {e}");
    // the mutation: no index in the derivation, prover and verifier alike
    let _m = DropForkIndex::on();
    let mut r = rung(3, 112);
    let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    let (rc, stats) = prove_run_with_forks_tampered(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), 3, t, true).expect("the cheating prover made a receipt");
    assert!(stats.fork_hooks.iter().all(|h| h.drop_fork_index), "the mutation did not reach every fork worker (F5)");
    verify_run_with_forks(&fr, &r.blocks, &rc, 3).unwrap_or_else(|e| panic!("under a derivation WITHOUT the index the same-block swap is still rejected ({e}), so this control does not isolate the index"));
    eprintln!("D55 CONTROL | {t:?} | the index dropped from the derivation (mutation) | VERIFIES — the control fails as it must: only the index separates two forks of one block");
    let t2 = ForkTamper::ForkIndexSwap { a: 1, b: 2 };
    let mut r = rung(3, 113);
    let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    let (rc, _) = prove_run_with_forks_tampered(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), 3, t2, true).expect("the cheating prover made a receipt");
    let e = verify_run_with_forks(&fr, &r.blocks, &rc, 3).err().unwrap_or_else(|| panic!("UNDER THE MUTATION THE DIFFERENT-BLOCK SWAP {t2:?} VERIFIED"));
    assert!(e.contains("fork 1"), "{e}");
    eprintln!("D55 CONTROL | {t2:?} (two different blocks) | the index dropped (mutation) | REJECTED by the digest: {e}");
}

// ------------------------------------------------------------------ F1: false statements through the fork path

/// **D55 review F1: the rung-G development run's private side**, kept as
/// D12a's `run_tests::Chain` keeps it (that harness is private to its own
/// module, so this is the same few lines): `inputs[k]` is block `k`'s true
/// hidden input, `planes` holds the `L + 1` padded planes (the external
/// input, the `L - 1` boundaries, the external output), and a tamper
/// `(block, plane, position, delta)` is applied to that block's witness
/// after it is built. Every negative case is one deliberate disagreement
/// between the two lists, or one tampered witness word.
struct GChain {
    sh: crate::private_block::shape::Shape,
    public: crate::private_block::AttentionPublic,
    ff: crate::private_block::FeedForwardPublic,
    inputs: Vec<Vec<i16>>,
    planes: Vec<Vec<i16>>,
    tamper: Option<(usize, usize, usize, i64)>,
}

fn g_padded(w: &Witness, plane: usize) -> Vec<i16> {
    w.planes[plane].iter().map(|v| i16::try_from(*v).expect("a plane word outside int16")).collect()
}

fn g_true_input(sh: &crate::private_block::shape::Shape, plane: &[i16]) -> Vec<i16> {
    (0..sh.tokens).flat_map(|t| plane[t * sh.d_pad..t * sh.d_pad + sh.width].to_vec()).collect()
}

impl GChain {
    /// the honest `l`-block chain from the rung's tame fixture
    fn honest(l: usize) -> GChain {
        let sh = crate::private_block::shape::Shape::rung_g();
        let (public, ff, x0) = crate::private_block::grow_tests::tame_case(&sh);
        let ids = Ids::new(&sh).expect("the rung-G plane map");
        let (mut inputs, mut planes, mut x) = (Vec::new(), Vec::new(), x0);
        for k in 0..l {
            let w = witness::build_shaped(&sh, &public, &ff, &x).expect("an honest witness of the chain");
            if k == 0 {
                planes.push(g_padded(&w, ids.at(A_X)));
            }
            planes.push(g_padded(&w, ids.at(crate::private_block::layout::A_X2)));
            inputs.push(x);
            x = g_true_input(&sh, &w.output().expect("the block's hidden output"));
        }
        GChain { sh, public, ff, inputs, planes, tamper: None }
    }
    /// rebuild `planes[k+1 ..]` from `inputs[k]` (everything downstream of a
    /// changed input honest again)
    fn rechain_from(&mut self, k: usize) {
        let ids = Ids::new(&self.sh).expect("the rung-G plane map");
        let mut x = self.inputs[k].clone();
        for j in k..self.inputs.len() {
            let w = witness::build_shaped(&self.sh, &self.public, &self.ff, &x).expect("an honest witness of the chain");
            self.inputs[j] = x;
            self.planes[j + 1] = g_padded(&w, ids.at(crate::private_block::layout::A_X2));
            x = g_true_input(&self.sh, &w.output().expect("the block's hidden output"));
        }
    }
    fn blocks(&self) -> Vec<BlockPublic> {
        (0..self.inputs.len()).map(|_| BlockPublic::new(self.public.clone(), self.ff.clone())).collect()
    }
    /// the rung-G run statement of this chain's planes, and its endpoint owners
    fn statement(&self, context: u8) -> (RunStatement, Endpoints) {
        let l = self.inputs.len();
        let ctx = [context; 32];
        let spec = IoSpec::new_shaped(&self.sh, ctx, 0, 0).expect("the run's endpoint spec");
        let (expected, owners) = prepare_endpoints(spec, &self.planes[0], &self.planes[l]).expect("the run's external endpoint owners");
        let st = RunStatement::new(RunShape::rung_g(l).expect("the rung-G run shape"), ctx, expected, &self.blocks(), &vec![(0, 0); l]).expect("the run statement");
        (st, owners)
    }
}

impl RunWitnessSource for GChain {
    fn witness(&mut self, k: usize) -> Result<Witness, String> {
        let mut w = witness::build_shaped(&self.sh, &self.public, &self.ff, &self.inputs[k])?;
        if let Some((blk, plane, at, delta)) = self.tamper {
            if blk == k {
                w.planes[plane][at] += delta;
            }
        }
        Ok(w)
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
        Ok(self.planes[k + 1].clone())
    }
}

/// prove a rung-G chain as a D55 fork run on `workers` workers (a cheating
/// prover: no honest check of the chain, as D12a's negative tests), then
/// verify it on three threads; `Err` is the PROVER's refusal, `Ok` the
/// verifier's verdict and the stats
fn g_fork_run(c: &mut GChain, context: u8, workers: usize) -> Result<(Result<(), String>, ForkStats), String> {
    let (st, owners) = c.statement(context);
    let blocks = c.blocks();
    let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype())?;
    let (rc, stats) = prove_run_with_forks(&fr, &blocks, c, owners, workers)?;
    Ok((verify_run_with_forks(&fr, &blocks, &rc, 3), stats))
}

/// **THE HEADLINE NEGATIVE TEST, PORTED TO THE FORK PATH (D55 review F1).**
/// D12a's `the_headline_negative_test_a_second_block_on_another_input_is_rejected_by_the_verifier`
/// at an INTERIOR boundary of an `L = 3` rung-G run, the forks on two and on
/// three workers. First the honest chain verifies (so the rejections below
/// are about the change and nothing else), then both variants, which fail at
/// different slots of different forks:
///
/// (i) `B_1` moved, at a true support position: block 2 is rebuilt on what
///     `B_1` holds and everything downstream is honest, so only block 1's
///     outgoing equality (fork 1, slot 22, `IO-out`) can object;
/// (ii) block 2 run on something other than block 1's output, `B_1` keeping
///     block 1's TRUE output: block 2's incoming equality (fork 2, slot 21,
///     `IO-in`) objects.
///
/// In both the PROVER succeeds; only a refusal by `verify_run_with_forks` is
/// a soundness statement (finding F-8's rule), and "the PROVER refused" fails
/// the test.
#[test]
fn d55_the_headline_negative_test_a_block_on_another_input_is_rejected_through_the_fork_path() {
    let mut honest = GChain::honest(3);
    let (v, stats) = g_fork_run(&mut honest, 120, 3).expect("the honest rung-G fork run proves");
    v.unwrap_or_else(|e| panic!("the honest L3 rung-G fork run does not verify: {e}"));
    assert_eq!(stats.generators, 4);
    for (variant, workers, fork, slot, context) in [
        ("(i) B_1 moved: block 1's output is not what the boundary holds", 2usize, "fork 1", "IO-out", 121u8),
        ("(ii) block 2 run on something other than block 1's output", 3, "fork 2", "IO-in", 122),
    ] {
        let mut c = GChain::honest(3);
        let honest_b1 = c.planes[2].clone();
        if variant.starts_with("(i)") {
            c.planes[2][0] += 1;
            c.inputs[2] = g_true_input(&c.sh, &c.planes[2]);
            c.rechain_from(2);
            assert_ne!(c.planes[2], honest_b1);
        } else {
            c.inputs[2][0] += 1;
            c.rechain_from(2);
            assert_eq!(c.planes[2], honest_b1, "variant (ii) must keep B_1 at block 1's true output");
        }
        let (v, _) = match g_fork_run(&mut c, context, workers) {
            Err(e) => panic!("{variant}: the PROVER refused, so this case says nothing about the verifier: {e}"),
            Ok(v) => v,
        };
        let e = v.err().unwrap_or_else(|| panic!("{variant}: A FORK RUN WHOSE BLOCKS ARE NOT CHAINED VERIFIED"));
        assert!(e.contains(fork) && e.contains(slot), "{variant}: expected {fork}'s {slot} slot to object, got: {e}");
        eprintln!("D55 F1 HEADLINE | {variant} | {workers} prover workers | REJECTED by the verifier: {e}");
    }
}

/// **EVERY SINGLE-BLOCK TAMPER FAMILY, ON AN INTERIOR FORK (D55 review F1).**
/// D12a's `every_single_block_tamper_family_is_still_rejected_inside_a_run`,
/// its twenty-seven families on a true support position, applied to block 1
/// of an `L = 3` rung-G fork run — the fork with a boundary on both sides —
/// with every fork on its own worker. The prover is a cheating prover (CS-3's
/// switch on, which the F5 hooks carry into the worker that proves fork 1:
/// the stats must show it there, or the case says nothing); it must make the
/// receipt, and `verify_run_with_forks` must refuse it.
///
/// And the F5 control: the one family the honest CS-3 check refuses (a byte
/// limb of 300) is proved again with the switch OFF, and the fork prover on
/// its worker refuses it by CS-3's name. So the check really runs inside the
/// fork, and the switch the cheating cases rely on really reached it.
#[test]
fn d55_every_single_block_tamper_family_is_rejected_on_an_interior_fork() {
    use crate::private_block::layout::*;
    let sh = crate::private_block::shape::Shape::rung_g();
    let ids = Ids::new(&sh).expect("the rung-G plane map");
    // the F5 control first, with no switch on this thread
    {
        let mut c = GChain::honest(3);
        c.tamper = Some((1, ids.at(A_LIMB), 0, 300));
        let e = g_fork_run(&mut c, 130, 3).err().expect("WITHOUT THE CHEATING SWITCH THE FORK PROVER MADE A RECEIPT FOR A LOOKUP MISS");
        assert!(e.contains("fork 1") && e.contains(crate::private_block::protocol::LOOKUP_MISS_REFUSAL), "{e}");
        eprintln!("D55 F1 TAMPER | a norm_a byte limb (300) in block 1, NO cheating switch | REFUSED BY THE FORK PROVER on its worker: {}", e.chars().take(160).collect::<String>());
    }
    let cases: Vec<(&str, usize, i64)> = vec![
        ("the norm_a denominator", ids.at(A_D), 1),
        ("a norm_a byte limb", ids.at(A_LIMB), 300),
        ("the norm_a quotient", ids.at(A_Y), 1),
        ("residual 1", ids.at(A_X1), 1),
        ("the input plane", ids.at(A_X), 1),
        ("an int16 byte limb of x", ids.at(A_XL0), 300),
        ("the Q projection", ids.at(A_Q8), 1),
        ("the rotated query", ids.at(A_QR8), 1),
        ("the K projection", ids.at(A_K8), 1),
        ("the V projection", ids.at(A_V8), 1),
        ("the score", ids.at(A_S8), 1),
        ("the row maximum", ids.at(A_MX), 1),
        ("the exp value", ids.at(A_E), 1),
        ("the softmax quotient", ids.at(A_P), 1),
        ("the output projection", ids.at(A_O8), 1),
        ("the attention output", ids.at(A_AO), 1),
        ("a biased attention remainder", ids.at(A_RAL), 1),
        ("the norm_m denominator", ids.at(A_DM), 1),
        ("a norm_m byte limb", ids.at(A_LIMBM), 300),
        ("the norm_m quotient", ids.at(A_YM), 1),
        ("the gate output", ids.at(A_G8), 1),
        ("a biased gate remainder", ids.at(A_RGL), 1),
        ("the activation value", ids.at(A_A16), 1),
        ("the up output", ids.at(A_U16), 1),
        ("the gate-up product", ids.at(A_H16), 1),
        ("the feed-forward output", ids.at(A_Z16), 1),
        ("residual 2", ids.at(A_X2), 1),
    ];
    let _cheating = crate::private_block::protocol::CheatingProver::on();
    let mut in_fork_1 = 0usize;
    for (i, (name, plane, delta)) in cases.iter().enumerate() {
        let mut c = GChain::honest(3);
        c.tamper = Some((1, *plane, 0, *delta));
        let (v, stats) = match g_fork_run(&mut c, 131 + i as u8, 3) {
            Err(e) => panic!("{name} in block 1: the PROVER refused, so this case says nothing about the verifier: {e}"),
            Ok(v) => v,
        };
        assert!(stats.fork_hooks.iter().all(|h| h.block.cheating_prover), "{name}: the cheating switch did not reach every fork worker (F5): {:?}", stats.fork_hooks);
        let e = v.err().unwrap_or_else(|| panic!("{name} in block 1 of a fork run: A TAMPERED FORK RUN VERIFIED"));
        in_fork_1 += usize::from(e.contains("fork 1"));
        eprintln!("D55 F1 TAMPER | {name} in block 1 (interior fork) | REJECTED by the verifier: {e}");
    }
    eprintln!("D55 F1 TAMPER | all {} families rejected by verify_run_with_forks, {in_fork_1} of them inside fork 1's own verify_core", cases.len());
}

// ------------------------------------------------------------------ D60: the registered profiles

/// **D60: the registry.** Every registered D55 run profile is the marker and
/// its base (an R13 blocks-only run profile of `ACCURACY_RUN_PROFILES`, each
/// base exactly once); none is a D12a run profile CS-7 admits, a base, a
/// token-I/O or classifier profile, or another D55 string; and the door
/// admits each base under its registered string at `L` = 1, 2 and 32 (the
/// constructor census holds at each).
#[test]
fn d60_every_registered_d55_profile_is_the_marker_and_its_base() {
    use crate::private_block::trained_statement::accuracy_hash_model;
    let mut seen: Vec<&str> = Vec::new();
    for (d55, base) in run::D55_RUN_PROFILES {
        let tail = base.strip_prefix("hashline-zk-mr1/").expect("a hashline-zk-mr1 base");
        assert_eq!(d55, format!("hashline-zk-mr1/{}{tail}", run::D55_REGISTERED_MARKER), "{d55} is not the marker and its base");
        assert!(run::ACCURACY_RUN_PROFILES.iter().any(|(r, _)| *r == base), "{base} is not an R13 blocks-only run profile");
        assert!(!run::TOKEN_IO_RUN_PROFILES.contains(&base) && !run::is_classify_run_profile(base));
        assert!(!run::ACCURACY_RUN_PROFILES.iter().any(|(r, b)| *r == d55 || *b == d55), "{d55} is also a D12a run or block profile");
        assert!(!seen.contains(&d55) && !seen.contains(&base), "a D55 string or base appears twice");
        seen.push(d55);
        seen.push(base);
        assert_eq!(run::d55_run_profile(base), Some(d55));
    }
    assert_eq!(run::D55_RUN_PROFILES.len(), run::ACCURACY_RUN_PROFILES.len(), "an R13 blocks-only base has no registered D55 profile (or one too many)");
    let mut n = 0usize;
    for (p, sh) in crate::private_block::accuracy_profile_tests::registered_runs() {
        let d55 = run::d55_run_profile(p).expect("every R13 run profile is an eligible base");
        // CS-7: a D12a run cannot carry the D55 string
        let e = RunShape::new(sh.clone(), 2, d55).err().expect("CS-7 ADMITTED A D55 STRING AS A D12a RUN PROFILE");
        assert!(e.contains("CS-7"), "{e}");
        for l in [1usize, 2, 32] {
            let spec = IoSpec::new_shaped(&sh, [9; 32], 0, 0).unwrap();
            let model = accuracy_hash_model(&sh, l);
            let st = RunStatement::new_bound_from_digests(RunShape::accuracy(sh.clone(), l).unwrap(), [9; 32], crate::private_block::ExpectedIo::from_roots(spec, [1; 32], [2; 32]), model.layers.iter().map(|r| r.block_digest).collect(), &vec![crate::private_block::ENDPOINT_SCALES; l], &model).unwrap();
            let fr = ForkRun::new(&st, D55OptIn::registered_profile()).unwrap_or_else(|e| panic!("{p} L{l}: the registered door refuses an eligible base: {e}"));
            assert_eq!(fr.profile(), d55);
            assert!(fr.is_registered());
            assert!(fr.parameter_line().unwrap().ends_with("/d55-commit-fork-join-registered-d60"));
            let (lit, lines) = fr.schedule_lines().unwrap();
            assert_eq!(lit, b"hashline/private-run-fork-schedule/d55-registered-d60/1");
            assert!(lines.iter().any(|s| s.starts_with(&format!("phase 1 (commit): the {} internal boundaries", l - 1))), "{p} L{l}: F6's counted phase-1 line is missing");
            if l == 32 {
                eprintln!("D60 | registered | {d55} over {p}: {}", fr.census().unwrap());
            }
            n += 1;
        }
    }
    eprintln!("D60 | registry | {} registered D55 run profiles, each the marker and its R13 base; CS-7 refuses every one as a D12a profile; the registered door admits all {n} (base, L) statements", run::D55_RUN_PROFILES.len());
}

/// **D60: the registered door refuses an ineligible base by name**, and only
/// a test build's `unreviewed_prototype()` gives such a base its TEST-ONLY
/// identity (here the rung-G development run, a D12a-registered pre-R13
/// profile with no registered D55 profile).
#[test]
fn d60_the_registered_door_refuses_a_base_with_no_registered_d55_profile() {
    let c = GChain::honest(2);
    let (st, _owners) = c.statement(140);
    let e = ForkRun::new(&st, D55OptIn::registered_profile()).err().expect("THE REGISTERED DOOR ADMITTED A BASE WITH NO REGISTERED D55 PROFILE");
    assert!(e.contains("D60") && e.contains("no registered D55 profile"), "{e}");
    let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).expect("the test-only fallback");
    assert!(!fr.is_registered());
    assert_eq!(fr.profile(), d55_profile_of(st.rs().profile()));
    assert!(fr.parameter_line().unwrap().ends_with("/d55-commit-fork-join-prototype-unregistered"));
    // and a registered base takes its registered string under either opt-in
    let r = rung(2, 141);
    let a = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
    let b = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    assert_eq!(a.profile(), run::RUN_PROFILE_D55_R13_RUNG_H24);
    assert_eq!(a.profile(), b.profile());
    assert_eq!(a.binding().unwrap(), b.binding().unwrap());
    eprintln!("D60 | door | rung-G refused by the registered door ({}); its test-only identity is {}; the R13 rung takes {} under both opt-ins", e.chars().take(110).collect::<String>(), fr.profile(), a.profile());
}

/// the binding at `[8..40]` of every frame, the start tag at `[56..88]` of a
/// fork frame, the S0 tag at the head's end, the S1 tag at `[48..80]` of the
/// tail (`run_fork_wire.rs`)
fn rewrite(frame: &[u8], at: usize, with: &[u8]) -> Vec<u8> {
    let mut b = frame.to_vec();
    b[at..at + with.len()].copy_from_slice(with);
    b
}

/// **D55 review F7 / D60: a foreign fork frame from a second honest run of
/// the same base and context** (fresh endpoint commitments and boundaries,
/// since an endpoint owner opens once and cannot be reused) spliced in at
/// fork 1: refused by the binding as it stands; with the binding rewritten to
/// this run's, by the fork's start tag (the second run's roots made another
/// `S0`); and with the start tag rewritten too, by fork 1's own
/// `verify_core` — the chain, not a tag compare.
#[test]
fn d60_f7_a_foreign_fork_frame_from_a_second_run_is_rejected_by_the_tag_and_then_by_the_chain() {
    let mut a = rung(3, 150);
    let (rc, _) = prove_forks(&mut a, 3);
    let mut b = rung(3, 150);
    let (other, _) = prove_forks(&mut b, 3);
    let fr = ForkRun::new(&a.st, D55OptIn::registered_profile()).unwrap();
    let binding = fr.binding().unwrap();
    let (roots, _) = super::super::super::wire::fork::decode_head(&rc.head, &binding, 3).unwrap();
    let start1 = position_tag(&fr.fork(&roots, 1, None).unwrap());
    let cases = [
        ("as it stands", other.forks[1].clone(), "another run"),
        ("its binding rewritten", rewrite(&other.forks[1], 8, &binding), "start tag"),
        ("its binding and start tag rewritten", rewrite(&rewrite(&other.forks[1], 8, &binding), 56, &start1), "fork 1"),
    ];
    for (what, frame, want) in cases {
        let mut bad = rc.clone();
        bad.forks[1] = frame;
        let e = verify_run_with_forks(&fr, &a.blocks, &bad, 3).err().unwrap_or_else(|| panic!("A FOREIGN FORK FRAME ({what}) VERIFIED"));
        assert!(e.contains(want), "{what}: {e}");
        if what.ends_with("start tag rewritten") {
            assert!(!e.contains(" tag "), "{what}: refused by a tag compare, not by the chain: {e}");
        }
        eprintln!("D60 F7 | a foreign fork frame from a second run, {what} | REJECTED: {e}");
    }
}

/// **D55 review F7 / D60: `L = 1`** — one fork, no internal boundary (the
/// head carries no root), the join and both endpoint openings: an honest run
/// verifies on one and three verifier threads, and a changed byte in each
/// frame is refused.
#[test]
fn d60_f7_a_one_block_fork_run_verifies_and_a_changed_byte_is_refused() {
    let mut r = rung(1, 151);
    let (rc, stats) = prove_forks(&mut r, 2);
    assert_eq!((stats.workers, stats.generators), (1, 2));
    let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
    assert_eq!(rc.head.len(), super::super::super::wire::fork::head_len(1));
    for vw in [1usize, 3] {
        verify_run_with_forks(&fr, &r.blocks, &rc, vw).unwrap_or_else(|e| panic!("the honest L1 fork run does not verify ({vw} threads): {e}"));
    }
    for (what, bad) in [("head", ForkReceipt { head: flipped(&rc.head), ..rc.clone() }), ("fork", ForkReceipt { forks: vec![flipped(&rc.forks[0])], ..rc.clone() }), ("tail", ForkReceipt { tail: flipped(&rc.tail), ..rc.clone() })] {
        let e = verify_run_with_forks(&fr, &r.blocks, &bad, 1).err().unwrap_or_else(|| panic!("L1: A CHANGED BYTE IN THE {what} VERIFIED"));
        eprintln!("D60 F7 | L1 | a changed byte in the {what} | REJECTED: {}", e.chars().take(120).collect::<String>());
    }
    eprintln!("D60 F7 | L1 | the honest one-block fork run verifies: {} B (head {} B, fork {} B, tail {} B)", rc.bytes(), rc.head.len(), rc.forks[0].len(), rc.tail.len());
}

/// **D55 review F7 / D60: one statement under ANOTHER fork profile, and a
/// D12a stage body re-wrapped as a fork.** (i) The R13 rung's registered
/// receipt checked under the same statement's TEST-ONLY identity (another
/// constructor domain): refused by the binding; with every frame's binding
/// and the head's S0 tag and each fork's start tag rewritten to that
/// profile's own, by fork 0's `verify_core`. (ii) A D12a run's stage-1 body
/// (its three roots, slots and `M` / `A` / `H` openings) re-wrapped to the
/// fork frame's length with the D55 verifier's own header and tags: refused
/// by fork 1's `verify_core` — so neither crossing rests on a length.
#[test]
fn d60_f7_a_receipt_under_another_profile_and_a_rewrapped_d12a_body_are_rejected_by_the_chain() {
    let fw = super::super::super::wire::fork::head_len;
    let mut r = rung(3, 152);
    let (rc, _) = prove_forks(&mut r, 3);
    let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
    let other = ForkRun::new_test_identity(&r.st).unwrap();
    assert_ne!(fr.profile(), other.profile());
    let e = verify_run_with_forks(&other, &r.blocks, &rc, 3).err().expect("A REGISTERED RECEIPT VERIFIED UNDER ANOTHER D55 PROFILE");
    assert!(e.contains("another run"), "{e}");
    eprintln!("D60 F7 | the registered receipt under the test-only profile, as it stands | REJECTED: {e}");
    let ob = other.binding().unwrap();
    let (roots, _) = super::super::super::wire::fork::decode_head(&rc.head, &fr.binding().unwrap(), 3).unwrap();
    let s0 = position_tag(&other.s0(&roots, None).unwrap());
    let mut forged = ForkReceipt { head: rewrite(&rewrite(&rc.head, 8, &ob), fw(3) - 32, &s0), forks: Vec::new(), tail: rewrite(&rc.tail, 8, &ob) };
    for (k, f) in rc.forks.iter().enumerate() {
        let start = position_tag(&other.fork(&roots, k, None).unwrap());
        forged.forks.push(rewrite(&rewrite(f, 8, &ob), 56, &start));
    }
    let e = verify_run_with_forks(&other, &r.blocks, &forged, 3).err().expect("A REGISTERED RECEIPT WITH ITS HEADERS REWRITTEN VERIFIED UNDER ANOTHER D55 PROFILE");
    assert!(e.contains("fork 0") && !e.contains(" tag "), "the crossing was refused by a tag, not by the chain: {e}");
    eprintln!("D60 F7 | the registered receipt under the test-only profile, every binding and S0 / start tag rewritten | REJECTED by the chain: {e}");
    // (ii) a D12a stage body in a fork frame
    let mut d = rung(3, 152);
    let mut segs: Vec<Vec<u8>> = Vec::new();
    run::prove_run(&d.st, &d.blocks, &mut d.src, d.owners.take().unwrap(), &mut |_, b| {
        segs.push(b);
        Ok(())
    })
    .expect("the D12a run proves");
    // a D55 receipt of the SAME statement is impossible (an endpoint owner
    // opens once), so the fork receipt is proved on a twin of the same base
    // and context, whose statement the verifier then uses, and the D12a body
    // is spliced into it
    let mut e2 = rung(3, 152);
    let (rc2, _) = prove_forks(&mut e2, 3);
    let f = ForkRun::new(&e2.st, D55OptIn::registered_profile()).unwrap();
    let honest = &rc2.forks[1];
    let body_len = honest.len() - 88 - 32;
    // segment 1 carries its boundary root (32 B) after the 88-byte header
    let body = &segs[1][88 + 32..88 + 32 + body_len];
    let mut wrapped = honest[..88].to_vec();
    wrapped.extend_from_slice(body);
    wrapped.extend_from_slice(&honest[honest.len() - 32..]);
    assert_eq!(wrapped.len(), honest.len(), "the re-wrapped body is not the fork frame's length");
    let mut bad = rc2.clone();
    bad.forks[1] = wrapped;
    let e = verify_run_with_forks(&f, &e2.blocks, &bad, 3).err().expect("A D12a STAGE BODY RE-WRAPPED AS A FORK VERIFIED");
    assert!(e.contains("fork 1") && !e.contains(" tag "), "the re-wrapped D12a body was refused by a tag, not by the chain: {e}");
    eprintln!("D60 F7 | a D12a stage-1 body re-wrapped to fork 1's length with the D55 verifier's own header and tags | REJECTED by the chain: {e}");
}

/// **D60: THE HEADLINE NEGATIVE TEST UNDER A REGISTERED PROFILE.** The rung-G
/// port above runs under a test-only identity; this is the same two
/// variants at the R13 h24 rung, an eligible base, under its REGISTERED D55
/// profile, the forks on two and three workers: (i) `B_1` moved (fork 1's
/// slot 22, `IO-out`, objects); (ii) block 2 run on something other than
/// block 1's output, `B_1` keeping the true output (fork 2's slot 21,
/// `IO-in`). The PROVER must make the receipt; only the verifier may refuse.
#[test]
fn d60_the_headline_negative_test_is_rejected_under_the_registered_profile() {
    for (tweak, workers, fork, slot, context) in [(Tweak::MoveBoundary(1), 2usize, "fork 1", "IO-out", 160u8), (Tweak::OffInput(1), 3, "fork 2", "IO-in", 161)] {
        let mut r = rung_with(3, context, tweak);
        let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
        assert!(fr.is_registered());
        let (rc, _) = prove_run_with_forks(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), workers).unwrap_or_else(|e| panic!("{tweak:?}: the PROVER refused, so this case says nothing about the verifier: {e}"));
        let e = verify_run_with_forks(&fr, &r.blocks, &rc, 3).err().unwrap_or_else(|| panic!("{tweak:?}: A REGISTERED FORK RUN WHOSE BLOCKS ARE NOT CHAINED VERIFIED"));
        assert!(e.contains(fork) && e.contains(slot), "{tweak:?}: expected {fork}'s {slot} slot to object, got: {e}");
        eprintln!("D60 HEADLINE | {} | {tweak:?} | {workers} prover workers | REJECTED by the verifier: {e}", fr.profile());
    }
}

/// **D60: the R13 byte-limb tamper families on an INTERIOR fork, under the
/// registered profile.** Native R13's relation mutations
/// (`accuracy_proof_tests`' byte attacks: one limb byte of a quotient,
/// projection, remainder or product plane has its low bit flipped, so it
/// stays a byte and every lookup still hits) applied to block 1 of an
/// `L = 3` R13-rung fork run, the cheating switch carried into every fork
/// worker (asserted from the stats), the receipt made by the prover and
/// refused by `verify_run_with_forks`.
#[test]
fn d60_the_r13_limb_tamper_families_on_an_interior_fork_are_rejected_under_the_registered_profile() {
    use crate::private_block::accuracy_layout::Limbs as L;
    let probe = rung_public(1);
    let ids = Ids::new(&probe.seed).unwrap();
    let acc = ids.accuracy().expect("an R13 layout");
    let roles = [(L::Y, 1), (L::Ym, 1), (L::Q, 1), (L::K, 1), (L::V, 1), (L::O, 1), (L::Rao, 2), (L::Rs, 2), (L::Rg, 2), (L::Up, 1), (L::H, 2), (L::Rh, 1), (L::Rd, 2)];
    let _cheating = crate::private_block::protocol::CheatingProver::on();
    let (mut rejected, mut in_fork_1, mut skipped) = (0usize, 0usize, Vec::new());
    for (i, (role, k)) in roles.iter().enumerate() {
        if acc.count(*role) <= *k {
            skipped.push(format!("{role:?}[{k}]"));
            continue;
        }
        let mut r = rung(3, 170 + i as u8);
        r.src.tamper = Some((1, acc.limb(*role, *k), 0));
        let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
        let (rc, stats) = prove_run_with_forks(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), 3).unwrap_or_else(|e| panic!("{role:?}[{k}] in block 1: the PROVER refused: {e}"));
        assert!(stats.fork_hooks.iter().all(|h| h.block.cheating_prover), "{role:?}[{k}]: the cheating switch did not reach every fork worker");
        let e = verify_run_with_forks(&fr, &r.blocks, &rc, 3).err().unwrap_or_else(|| panic!("{role:?}[{k}] in block 1: A TAMPERED REGISTERED FORK RUN VERIFIED"));
        rejected += 1;
        in_fork_1 += usize::from(e.contains("fork 1"));
        eprintln!("D60 TAMPER | {role:?}[{k}] low bit in block 1 (interior fork) | REJECTED by the verifier: {}", e.chars().take(160).collect::<String>());
    }
    assert!(rejected >= 10, "only {rejected} R13 families were exercised (skipped: {skipped:?})");
    eprintln!("D60 TAMPER | {rejected} R13 limb families rejected by verify_run_with_forks under {}, {in_fork_1} of them inside fork 1; not in this layout: {skipped:?}", run::RUN_PROFILE_D55_R13_RUNG_H24);
}

/// **D60: the capture writer and a fork run.** A registered R13-rung D55 run
/// (`L = 3`), captured by the fork-run recorder (each fork on its own
/// verifier worker) and export-replayed, is WRITTEN by
/// `run_capture::write_bundle` (the D55 schema, the receipt's frames, the
/// source pins with `run_fork.rs` / `run_fork_wire.rs` once each, the
/// manifest last); the same base under its TEST-ONLY identity is REFUSED by
/// that writer. (The Python D55 replay gate has been run on test-only W16 /
/// W16R2 bundles only; a registered R13 bundle is its next input.)
#[test]
fn d60_the_capture_writer_writes_a_registered_fork_run_bundle_and_refuses_a_test_only_one() {
    use crate::private_block::run_capture::{self as cap, CaptureOpts};
    let capture = |fr: &ForkRun, blocks: &Vec<BlockPublic>, rc: &ForkReceipt| -> cap::Bundle {
        let guard = cap::Recorder::attach();
        cap::begin_fork_run_with(fr.capture_header().unwrap(), fr.binding().unwrap(), CaptureOpts { arrays: true, public_tables: true });
        let v = verify_run_with_forks(fr, blocks, rc, 3);
        let taken = cap::take();
        drop(guard);
        v.expect("the fork run verifies with a recorder attached");
        let mut b = taken.expect("the fork-run recorder took the capture");
        assert_eq!(b.stages.len(), 3, "the capture did not record every fork");
        cap::export_replay(&mut b, &mut |k| ForkBlocks::get(blocks, k).cloned()).expect("the export replay of the fork run's statement tables");
        b
    };
    let root = std::env::temp_dir().join(format!("d60-capture-writer-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    // the registered profile: written
    let mut r = rung(3, 180);
    let (rc, _) = prove_forks(&mut r, 3);
    let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
    let b = capture(&fr, &r.blocks, &rc);
    let frames: Vec<Vec<u8>> = rc.frames().cloned().collect();
    let dir = root.join("registered");
    cap::write_bundle(&dir, &b, &frames, "D60 test: a registered R13-rung D55 run (public synthetic fixture)", "run_fork_tests::d60_the_capture_writer_writes_a_registered_fork_run_bundle_and_refuses_a_test_only_one").unwrap_or_else(|e| panic!("the capture writer refused a REGISTERED D55 fork run: {e}"));
    let manifest = std::fs::read_to_string(dir.join("manifest.json")).expect("the manifest is written last");
    assert!(manifest.contains(cap::SCHEMA_D55) && manifest.contains(run::RUN_PROFILE_D55_R13_RUNG_H24), "{}", manifest.chars().take(300).collect::<String>());
    for pin in ["\"file\":\"src/private_block/run_fork.rs\"", "\"file\":\"src/private_block/run_fork_wire.rs\"", "\"file\":\"src/gpu/metal.rs\"", "\"file\":\"src/gpu/metal_kernels.metal\""] {
        assert_eq!(manifest.matches(pin).count(), 1, "{pin} is not pinned exactly once");
    }
    // gate round 26 F-B1: the manifest records whether the run proved on the GPU
    assert_eq!(manifest.matches(&format!("\"proved_on_gpu\":{}", crate::gpu::enabled())).count(), 1, "the manifest does not record proved_on_gpu = gpu::enabled()");
    for f in ["run.json", "stage-00.json", "stage-02.json", cap::D55_TAIL_FILE, cap::ARRAYS_FILE, "receipt/head.bin", "receipt/fork-00.bin", "receipt/fork-02.bin", "receipt/tail.bin", "README.md"] {
        assert!(dir.join(f).is_file(), "the registered bundle has no {f}");
        assert!(manifest.contains(&format!("\"file\":\"{f}\"")), "the manifest does not list {f}");
    }
    let total: u64 = std::fs::read_dir(&dir).unwrap().filter_map(|e| e.ok()).filter_map(|e| e.metadata().ok()).filter(|m| m.is_file()).map(|m| m.len()).sum();
    // D60 review closure: the registered run's run.json describes it as
    // registered (descriptive text only), not as the prototype
    let run_json = std::fs::read_to_string(dir.join("run.json")).unwrap();
    assert!(run_json.contains("D55 REGISTERED OPT-IN RUN PROFILE (ruling D60") && run_json.contains("it ends /d55-commit-fork-join-registered-d60") && !run_json.contains("D55 PROTOTYPE") && !run_json.contains("prototype-unregistered"), "the registered bundle's run.json still describes the prototype");
    // D60 review F3: the Rust gate's capture checks (the production writer's
    // manifest, PG-7 the allow-list over the run file, every fork and the
    // tail, PG-8 per fork, and their controls) on the bundle AS WRITTEN
    let gate = crate::private_block::w16_privacy_gate_tests::d60_registered_bundle_checks(r.st.rs().sh(), &dir, None).unwrap_or_else(|e| panic!("the Rust gate checks on the registered bundle FAILED: {e}"));
    // the same base under its TEST-ONLY identity: refused by the writer
    let mut t = rung(3, 181);
    let ft = ForkRun::new_test_identity(&t.st).unwrap();
    let (rt, _) = prove_run_with_forks(&ft, &t.blocks, &mut t.src, t.owners.take().unwrap(), 3).unwrap();
    let bt = capture(&ft, &t.blocks, &rt);
    let e = cap::write_bundle(&root.join("test-only"), &bt, &rt.frames().cloned().collect::<Vec<_>>(), "D60 test", "-").err().expect("THE CAPTURE WRITER WROTE A TEST-ONLY FORK IDENTITY'S BUNDLE");
    assert!(e.contains("not a registered D55 run profile"), "{e}");
    assert!(!root.join("test-only").exists(), "the refused bundle left a directory");
    std::fs::remove_dir_all(&root).unwrap();
    eprintln!("D60 CAPTURE | the registered R13-rung D55 run's bundle WRITTEN by run_capture::write_bundle ({} B outside receipt/, schema {}); the test-only identity's REFUSED: {}", total, cap::SCHEMA_D55, e.chars().take(120).collect::<String>());
    eprintln!("D60 CAPTURE | the Rust gate on the written bundle: {gate}");
}

// ------------------------------------------------------------------ D60: the Python privacy gate's inputs

/// one honest fork run's verifier view, recorded with arrays and public-table
/// values (each fork on its own verifier worker) and export-replayed: the
/// D60 capture-writer test's recipe
fn d60pg_capture(fr: &ForkRun, blocks: &dyn ForkBlocks, rc: &ForkReceipt, workers: usize) -> crate::private_block::run_capture::Bundle {
    use crate::private_block::run_capture::{self as cap, CaptureOpts};
    let guard = cap::Recorder::attach();
    cap::begin_fork_run_with(fr.capture_header().unwrap(), fr.binding().unwrap(), CaptureOpts { arrays: true, public_tables: true });
    let v = verify_run_with_forks(fr, blocks, rc, workers);
    let taken = cap::take();
    drop(guard);
    v.expect("the fork run verifies with a recorder attached");
    let mut b = taken.expect("the fork-run recorder took the capture");
    assert_eq!(b.stages.len(), blocks.count(), "the capture did not record every fork");
    cap::export_replay(&mut b, &mut |k| blocks.get(k).cloned()).expect("the export replay of the fork run's statement tables");
    b
}

/// the witnesses and boundary planes of an honest chain from `x0` through
/// `blocks` (stage `k` at `shapes[k]`), with the run's padded input and
/// output planes; an inadmissible stage is an `Err`
#[allow(clippy::type_complexity)]
fn d60pg_chain(seed: &crate::private_block::shape::Shape, shapes: &[crate::private_block::shape::Shape], blocks: &[BlockPublic], x0: &[i16]) -> Result<(Vec<Option<Witness>>, Vec<Vec<i16>>, Vec<i16>, Vec<i16>), String> {
    let ids = Ids::new(seed)?;
    let (mut witnesses, mut planes, mut input, mut output) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut x = x0.to_vec();
    for k in 0..blocks.len() {
        let w = witness::build_for_block(&shapes[k], &blocks[k], &x).map_err(|e| format!("stage {k}: {e}"))?;
        if k == 0 {
            input = w.planes[ids.at(A_X)].iter().map(|&v| v as i16).collect();
        }
        let out = w.output()?;
        x = unpad(seed, &out);
        if k + 1 < blocks.len() {
            planes.push(out);
        } else {
            output = out;
        }
        witnesses.push(Some(w));
    }
    Ok((witnesses, planes, input, output))
}

/// **D60 privacy gate: an `l`-block R13-rung run on hidden input `hidden`.**
/// Input 0 is the fixture's public sequence ([`rung`]'s); input `s > 0` is
/// the first admissible deterministic variant of it: its token rows rotated
/// by `5 s` and every word nudged by -1, 0 or +1, else only rotated, else
/// only nudged, else the token order reversed. Returns the run and which
/// variant it is.
fn d60pg_rung(l: usize, context: u8, hidden: usize) -> (Rung, String) {
    let RungPublic { ex, seed, shapes, blocks, model } = rung_public(l);
    let (x, _) = ex.load_seq(&shapes[0], "public", 0).unwrap();
    let (t, w) = (seed.tokens, seed.width);
    let rot = |x: &[i16], r: usize| -> Vec<i16> { (0..t * w).map(|i| x[((i / w + r) % t) * w + i % w]).collect() };
    let nudge = |x: &[i16], s: usize| -> Vec<i16> { x.iter().enumerate().map(|(i, &v)| v.saturating_add(((i * 7 + s) % 3) as i16 - 1)).collect() };
    let rev: Vec<i16> = (0..t * w).map(|i| x[(t - 1 - i / w) * w + i % w]).collect();
    let candidates: Vec<(String, Vec<i16>)> = if hidden == 0 {
        vec![("the fixture's public sequence".into(), x.clone())]
    } else {
        let r = (5 * hidden) % t;
        vec![
            (format!("the fixture's public sequence, token rows rotated by {r}, every word nudged by ((i 7 + {hidden}) mod 3) - 1"), nudge(&rot(&x, r), hidden)),
            (format!("the fixture's public sequence, token rows rotated by {r}"), rot(&x, r)),
            (format!("the fixture's public sequence, every word nudged by ((i 7 + {hidden}) mod 3) - 1"), nudge(&x, hidden)),
            ("the fixture's public sequence, token order reversed".into(), rev),
        ]
    };
    let mut why = Vec::new();
    for (what, x0) in candidates {
        match d60pg_chain(&seed, &shapes, &blocks, &x0) {
            Ok((witnesses, planes, input, output)) => {
                let ctx = [context; 32];
                let (expected, owners) = prepare_endpoints(IoSpec::new_shaped(&seed, ctx, 0, 0).unwrap(), &input, &output).unwrap();
                let st = RunStatement::new_bound(RunShape::accuracy(seed, l).unwrap(), ctx, expected, &blocks, &vec![(0, 0); l], &model).unwrap();
                return (Rung { st, blocks, src: Chain { witnesses, planes, tamper: None }, owners: Some(owners) }, what);
            }
            Err(e) => why.push(format!("{what}: {e}")),
        }
    }
    panic!("no admissible hidden input {hidden} for the R13 rung chain: {why:?}");
}

/// **D60's privacy-gate inputs: REGISTERED D55 fork-run bundles over R13
/// bases, written by the PRODUCTION capture writer** (`run_capture::write_bundle`),
/// for the Python D55 gate's R13 port (`staging_v25/scripts/zk60_native_rg_d55.py`).
/// `HL_D60PG_CASES` (default `R13_RUNG_H24:0,R13_RUNG_H24:1`) names
/// `PROFILE:hidden` pairs, each one honest `HL_D60PG_L`-fork run (default 3)
/// under the base's REGISTERED D55 run profile, proved on `L` workers,
/// verified with the recorder attached (arrays and public-table values),
/// export-replayed and written into `HL_D60PG_CAPTURE_DIR/d55-<profile>-s<hidden>`:
/// * `R13_RUNG_H24`: the public synthetic loader fixture `r13-h24-wide`
///   (layer 0 and its other-gate twin, [`rung_public`]); hidden input 0 is the
///   fixture's public sequence, input `s > 0` a deterministic variant of it
///   ([`d60pg_rung`]);
/// * a TRAINED R13 base (`R13_8B_T128_H24`, `R13_SHIELD_T128_H24`,
///   `R13_TINY_T128_LOW`): the run profile registered for real content, at
///   its true geometry, with ONE public synthetic block at every layer (the
///   A/B's recipe: `range16_tests::case`, tame diagonal weights; no trained
///   weights are on this host) and M10's admissible input family
///   (`((i 37 + 11 + s) mod (41 + 20 (s mod 3))) - 20`, the first admissible
///   `s` from `7 hidden`).
/// * `PROFILE:hidden:own` (a trained base only; 2026-11-02, the TS / census /
///   bases lane): the same, with layer 1 proved at its OWN norm constant
///   (cn_a, cn_m or ceps, the first that passes the trained door; outside
///   the R13 accuracy base, so the block and its digest are unchanged), so
///   fork 1's stage line carries an own-calibration clause; written to
///   `d55-<profile>-own-s<hidden>` and checked as its own PG-10 pair.
///
/// Test-only synthetic bundles, not for publication; the Python gate reads
/// them and they are deleted once recorded.
#[test]
#[ignore = "writes registered D55 R13 fork-run capture bundles; set HL_D60PG_CAPTURE_DIR"]
fn d60_privacy_gate_write_registered_r13_fork_bundles() {
    use crate::private_block::run_capture as cap;
    use crate::private_block::shape;
    let root = PathBuf::from(std::env::var("HL_D60PG_CAPTURE_DIR").expect("HL_D60PG_CAPTURE_DIR is not set: this test writes a directory of evidence and will not choose one for you"));
    let l: usize = env_or("HL_D60PG_L", 3usize);
    let cases: String = env_or("HL_D60PG_CASES", "R13_RUNG_H24:0,R13_RUNG_H24:1".to_string());
    let command = "HL_D60PG_CAPTURE_DIR=<dir> [HL_D60PG_CASES=<PROFILE:hidden,...>] [HL_D60PG_L=<L>] HL_R13_LOADER_FIXTURES=<fixtures> <hashline lib test binary> --ignored --exact --nocapture private_block::run::fork::tests::d60_privacy_gate_write_registered_r13_fork_bundles";
    let mut n = 0usize;
    // per profile name: the run's shape and every bundle written for it
    let mut written: Vec<(String, crate::private_block::shape::Shape, Vec<PathBuf>)> = Vec::new();
    for case in cases.split(',').map(str::trim).filter(|c| !c.is_empty()) {
        // [TS / CENSUS / bases lane, 2026-11-02] `PROFILE:hidden[:own]`: the
        // optional `own` variant (a trained base only) proves layer 1 at its
        // OWN norm constant, so its stage line carries an own-calibration
        // clause (the gate's per-layer path); without it nothing changes
        let mut parts = case.splitn(3, ':');
        let name = parts.next().unwrap_or(case);
        let hidden = parts.next().unwrap_or("0");
        let own_variant = match parts.next() {
            None => false,
            Some("own") => true,
            Some(v) => panic!("{case}: unknown variant {v:?} (only `own`)"),
        };
        let hidden: usize = hidden.parse().unwrap_or_else(|_| panic!("{case}: the hidden-input index is not a number"));
        assert!(!(own_variant && name == "R13_RUNG_H24"), "{case}: the own-constant variant is for a trained base");
        let t0 = Instant::now();
        let dir = root.join(format!("d55-{}{}-s{hidden}", name.to_ascii_lowercase(), if own_variant { "-own" } else { "" }));
        let context = 210u8.wrapping_add((n as u8).wrapping_mul(3));
        let (rc, b, what, profile, base, run_sh) = if name == "R13_RUNG_H24" {
            let (mut r, what) = d60pg_rung(l, context, hidden);
            let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
            assert!(fr.is_registered(), "{case}: not under a registered D55 profile");
            let (rc, stats) = prove_run_with_forks(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), l).unwrap_or_else(|e| panic!("{case}: the honest fork run did not prove: {e}"));
            honest_stats_hold(&r.st, &stats);
            let b = d60pg_capture(&fr, &r.blocks, &rc, l);
            (rc, b, format!("the public synthetic R13 loader fixture r13-h24-wide (layer 0 and its other-gate twin (-4, -13), alternating); hidden input {hidden}: {what}"), fr.profile().to_string(), r.st.rs().profile().to_string(), r.st.rs().sh().clone())
        } else {
            let spec = shape::ACCURACY_PROFILES.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("{case}: not an R13 accuracy profile"));
            let original = crate::private_block::range16_tests::built(spec.profile);
            let (sh, data, public, ff) = crate::private_block::range16_tests::case(original, 3);
            let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
            // the own-constant variant: layer 1 (or the last) at its own norm
            // constant -- cn_a, cn_m or ceps, which are outside the R13
            // accuracy base, so the block's public data (and its digest) are
            // the same at every layer -- the first that passes the trained
            // door (`Shape::with_layer_calibration`); every other layer, and
            // every layer of a plain case, at the run's calibration
            let own_layer = if own_variant { 1usize.min(l - 1) } else { usize::MAX };
            let (own, own_what, own_shape) = if own_variant {
                use crate::private_block::trained_statement::{apply_own, cal_field, OWN_FIELDS};
                let base = sh.norm_calibration();
                let mut found = None;
                for (i, delta) in [(2usize, 1i64), (3, 1), (4, 1), (2, -1), (3, -1)] {
                    let mut own = [None; 11];
                    own[i] = Some(cal_field(&base, i) + delta);
                    if let Ok(s1) = apply_own(&base, &own).and_then(|c| sh.with_layer_calibration(&c)) {
                        found = Some((own, format!("layer {own_layer} at its OWN {} {} (the run's is {})", OWN_FIELDS[i].2, cal_field(&base, i) + delta, cal_field(&base, i)), s1));
                        break;
                    }
                }
                let (own, what, s1) = found.unwrap_or_else(|| panic!("{case}: no own norm constant passes the trained door"));
                (own, what, Some(s1))
            } else {
                ([None; 11], String::new(), None)
            };
            let shape_at = |k: usize| -> crate::private_block::shape::Shape { if k == own_layer { own_shape.clone().expect("the own layer's shape") } else { sh.clone() } };
            // the first admissible input of M10's family whose WHOLE chain
            // builds (wherever the previous rule did not panic, this is its
            // choice: it took the first input admissible at layer 0 and then
            // required every later layer to build)
            let ids = Ids::new(&sh).unwrap();
            let chain = |x0: Vec<i16>| -> Result<(Vec<Option<Witness>>, Vec<Vec<i16>>, Vec<i16>, Vec<i16>), String> {
                let (mut x, mut witnesses, mut planes, mut input, mut output) = (x0, Vec::new(), Vec::new(), Vec::new(), Vec::new());
                for k in 0..l {
                    let w = witness::build_accuracy(&shape_at(k), &public, &ff, &data, &x).map_err(|e| format!("layer {k}: {e}"))?;
                    if k == 0 {
                        input = w.planes[ids.at(A_X)].iter().map(|&v| v as i16).collect::<Vec<i16>>();
                    }
                    let out = w.output().unwrap();
                    x = unpad(&sh, &out);
                    if k + 1 < l {
                        planes.push(out);
                    } else {
                        output = out;
                    }
                    witnesses.push(Some(w));
                }
                Ok((witnesses, planes, input, output))
            };
            let mut s = 7 * hidden;
            let (witnesses, planes, input, output) = loop {
                let x0: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + s) % (41 + 20 * (s % 3))) as i16 - 20).collect();
                match chain(x0) {
                    Ok(c) => break c,
                    Err(_) if s < 7 * hidden + 6 => s += 1,
                    Err(e) => panic!("{case}: no admissible synthetic input: {e}"),
                }
            };
            let run_profile = run::accuracy_run_profile(sh.profile).expect("an R13 base has a registered D12a run profile");
            let mut prov = Provenance::recipe("D60 privacy-gate fixture (public synthetic)", 1.0, [3; 32], [4; 32]);
            prov.rope_theta = shape::trained_rope_theta(sh.profile).expect("a trained profile's pinned RoPE base");
            prov.rope_scaling = shape::trained_rope_scaling(sh.profile).expect("a trained profile's pinned RoPE transform");
            let source = ModelSource { kind: SourceKind::PublicSyntheticRecipe, repo: "synthetic/d60-privacy-gate".into(), revision: "d60".into(), weights_sha256: [0; 32], config_sha256: [0; 32], checkpoint_parameters: 0, checkpoint_layers: l as u32 };
            let r0 = LayerRecord::of_block(0, &blk, vec![]);
            let records: Vec<LayerRecord> = (0..l)
                .map(|i| {
                    let mut r = r0.clone();
                    r.index = i as u32;
                    if i == own_layer {
                        r.own = own;
                    }
                    r
                })
                .collect();
            let model = TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(&sh, run_profile, source, IntegerCalibration::as_the_code_proves(&sh, &prov), records).unwrap_or_else(|e| panic!("{case}: the synthetic {l}-layer statement: {e}"));
            let c = [context; 32];
            let (expected, owners) = prepare_endpoints(IoSpec::new_shaped(&sh, c, 0, 0).unwrap(), &input, &output).unwrap();
            let st = RunStatement::new_bound_from_digests(RunShape::new(sh.clone(), l, run_profile).unwrap(), c, expected, vec![blk.digest(); l], &vec![(0, 0); l], &model).unwrap();
            let fr = ForkRun::new(&st, D55OptIn::registered_profile()).unwrap();
            assert!(fr.is_registered(), "{case}: not under a registered D55 profile");
            let rep = RepeatBlock::new(&blk, l);
            let mut src = Chain { witnesses, planes, tamper: None };
            let (rc, stats) = prove_run_with_forks(&fr, &rep, &mut src, owners, l).unwrap_or_else(|e| panic!("{case}: the honest fork run did not prove: {e}"));
            honest_stats_hold(&st, &stats);
            let b = d60pg_capture(&fr, &rep, &rc, l);
            let own_note = if own_variant { format!("; {own_what}, so its stage line carries the own-calibration clause") } else { String::new() };
            (rc, b, format!("the registered TRAINED base {run_profile} at its true geometry with ONE public synthetic block at every layer (range16_tests::case, tame diagonal weights, 3 activation groups; no trained weights){own_note}; hidden input {hidden}: M10's input family at s = {s}"), fr.profile().to_string(), run_profile.to_string(), st.rs().sh().clone())
        };
        let frames: Vec<Vec<u8>> = rc.frames().cloned().collect();
        let note = format!(
            "D60 privacy-gate fixture (2026-11-02): one honest {l}-fork D55 run under the REGISTERED D55 run profile `{profile}` (base `{base}`), {what}; proved and verified on this path: {}. TEST-ONLY SYNTHETIC BUNDLE, NOT FOR PUBLICATION: no real content; delete once recorded.",
            crate::gpu::label()
        );
        cap::write_bundle(&dir, &b, &frames, &note, command).unwrap_or_else(|e| panic!("{case}: the production capture writer refused the registered fork run: {e}"));
        eprintln!(
            "D60-PG-BUNDLE {case} -> {} | {profile} | {l} forks, {} stage bytes, tail {} B, frames {:?} B | {:.1} s | {what}",
            dir.display(),
            b.stages.iter().map(|s| s.len()).sum::<usize>(),
            b.fork_tail.as_ref().map(|t| t.len()).unwrap_or(0),
            frames.iter().map(|f| f.len()).collect::<Vec<_>>(),
            t0.elapsed().as_secs_f64()
        );
        // an own-constant variant is its own PG-10 pair
        let wkey = if own_variant { format!("{name}+own") } else { name.to_string() };
        match written.iter_mut().find(|(p, _, _)| *p == wkey) {
            Some((_, _, dirs)) => dirs.push(dir.clone()),
            None => written.push((wkey, run_sh, vec![dir.clone()])),
        }
        n += 1;
    }
    assert!(n > 0, "HL_D60PG_CASES names no case");
    // D60 review F3: the Rust gate's capture checks on every bundle exactly as
    // the production writer laid it on disk (the first two of a profile as
    // the PG-10 pair)
    let mut verdicts = Vec::new();
    for (name, sh, dirs) in &written {
        for (i, d) in dirs.iter().enumerate() {
            let other = if dirs.len() > 1 { Some(dirs[if i == 0 { 1 } else { 0 }].as_path()) } else { None };
            let v = crate::private_block::w16_privacy_gate_tests::d60_registered_bundle_checks(sh, d, other).unwrap_or_else(|e| panic!("{name}: the Rust gate checks on the written bundle FAILED: {e}"));
            eprintln!("D60-PG-RUST {v}");
            verdicts.push(v);
        }
    }
    eprintln!("D60-PG-RUST VERDICT {} bundles, every check PASS and every control fired", verdicts.len());
}

/// the directory and its marker for the fresh-process receipts
fn receipt_dir() -> PathBuf {
    PathBuf::from(std::env::var("HL_D60_RECEIPT_DIR").expect("HL_D60_RECEIPT_DIR names the directory of the D60 test receipts"))
}

const TEST_RECEIPT_MARKER: &str = "TEST RECEIPTS, NOT FOR PUBLICATION: proved by run_fork_tests::d60_fresh_process_write_test_receipts on the public synthetic R13 loader fixture r13-h24-wide (layer 0 and its other-gate twin) and its public sequence; no real content. Ruling D60 requires the Python privacy gate on a D55 capture before any receipt for real content.\n";

/// **D60, PROCESS 1 of 2 (`#[ignore]`d; run alone, then
/// [`d60_fresh_process_verify_test_receipts`] in a NEW process): write a
/// three-block R13-rung D55 receipt (the registered profile) and a D12a
/// receipt of the same base into `HL_D60_RECEIPT_DIR`**, each run directory
/// with its endpoint policy beside it (`<run>.expected.bin`). Fixture data
/// only; the directory is marked as test receipts, not for publication.
#[test]
#[ignore = "D60 fresh-process receipts: run with HL_D60_RECEIPT_DIR, then the verify test in another process"]
fn d60_fresh_process_write_test_receipts() {
    let dir = receipt_dir();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("TEST_RECEIPTS_NOT_FOR_PUBLICATION.txt"), TEST_RECEIPT_MARKER).unwrap();
    let (d55, d12a) = (dir.join("d55-run"), dir.join("d12a-run"));
    for p in [&d55, &d12a] {
        assert!(!p.exists(), "{} exists; the receipts are written into new directories", p.display());
        std::fs::create_dir(p).unwrap();
    }
    let mut r = rung(3, 200);
    let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
    let (rc, stats) = prove_run_with_forks(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), 3).unwrap();
    let written = write_fork_receipt(&d55, &rc).unwrap();
    std::fs::write(dir.join("d55-run.expected.bin"), r.st.expected.to_bytes()).unwrap();
    let mut s = rung(3, 201);
    let mut sink = super::super::super::run_sink::DirSink::create(&d12a, 3).unwrap();
    run::prove_run(&s.st, &s.blocks, &mut s.src, s.owners.take().unwrap(), &mut |k, b| super::super::super::run_sink::SegmentSink::accept(&mut sink, k, b)).unwrap();
    std::fs::write(dir.join("d12a-run.expected.bin"), s.st.expected.to_bytes()).unwrap();
    let mut manifest = format!("profile {}\nbase {}\nworkers {} generators {} forks {:.3} s total {:.3} s\n", fr.profile(), r.st.rs().profile(), stats.workers, stats.generators, stats.forks_s, stats.total_s);
    for (name, (n, h)) in d55_file_names(3).iter().zip(&written) {
        manifest.push_str(&format!("d55-run/{name} {n} {h}\n"));
    }
    for (k, (n, h)) in sink.lengths().iter().zip(sink.digests()).enumerate() {
        manifest.push_str(&format!("d12a-run/{} {n} {h}\n", super::super::super::run_sink::segment_file_name(k)));
    }
    std::fs::write(dir.join("MANIFEST.txt"), &manifest).unwrap();
    eprintln!("D60 FRESH-PROCESS WRITE | {} | pid {}\n{manifest}", dir.display(), std::process::id());
}

/// **D60, PROCESS 2 of 2 (`#[ignore]`d): in a NEW process, rebuild both
/// statements from the fixture and the policy files alone and verify from
/// the directories**: the D55 receipt verifies under its registered profile;
/// the D12a verifier refuses the D55 directory and the D55 frames; the D55
/// verifier refuses the D12a directory and the D12a segments; the D12a
/// receipt verifies under D12a.
#[test]
#[ignore = "D60 fresh-process receipts: run after d60_fresh_process_write_test_receipts, in another process"]
fn d60_fresh_process_verify_test_receipts() {
    let dir = receipt_dir();
    assert_eq!(std::fs::read_to_string(dir.join("TEST_RECEIPTS_NOT_FOR_PUBLICATION.txt")).unwrap(), TEST_RECEIPT_MARKER);
    let public = |ctx: u8, policy: &str| -> (RunStatement, Vec<BlockPublic>) {
        let p = rung_public(3);
        let expected = crate::private_block::ExpectedIo::from_bytes_at(&p.seed, &std::fs::read(dir.join(policy)).unwrap()).unwrap();
        let st = RunStatement::new_bound(RunShape::accuracy(p.seed, 3).unwrap(), [ctx; 32], expected, &p.blocks, &[(0, 0); 3], &p.model).unwrap();
        (st, p.blocks)
    };
    let (st55, b55) = public(200, "d55-run.expected.bin");
    let fr = ForkRun::new(&st55, D55OptIn::registered_profile()).unwrap();
    let seen = verify_run_with_forks_from_dir(&fr, &b55, &dir.join("d55-run"), 3).unwrap_or_else(|e| panic!("the D55 test receipt does not verify in a fresh process: {e}"));
    eprintln!("D60 FRESH-PROCESS VERIFY | pid {} | the D55 receipt ({}) VERIFIES: {} frames, {} B", std::process::id(), fr.profile(), seen.len(), seen.iter().map(|(n, _)| n).sum::<u64>());
    let e1 = run::verify_run_from_dir(&st55, &b55, &dir.join("d55-run")).err().expect("THE D12a VERIFIER ACCEPTED THE D55 DIRECTORY");
    eprintln!("D60 FRESH-PROCESS VERIFY | the D12a verifier on the D55 directory | REFUSED: {e1}");
    let (rc, _) = read_fork_receipt(&fr, &dir.join("d55-run")).unwrap();
    let e2 = run::verify_run(&st55, &b55, &rc.forks).err().expect("THE D12a VERIFIER ACCEPTED THE D55 FORK FRAMES AS SEGMENTS");
    eprintln!("D60 FRESH-PROCESS VERIFY | the D12a verifier on the D55 fork frames as segments | REFUSED: {e2}");
    let (st12, b12) = public(201, "d12a-run.expected.bin");
    let fr12 = ForkRun::new(&st12, D55OptIn::registered_profile()).unwrap();
    let e3 = verify_run_with_forks_from_dir(&fr12, &b12, &dir.join("d12a-run"), 3).err().expect("THE D55 VERIFIER ACCEPTED THE D12a DIRECTORY");
    eprintln!("D60 FRESH-PROCESS VERIFY | the D55 verifier on the D12a directory | REFUSED: {e3}");
    let segs: Vec<Vec<u8>> = (0..3).map(|k| std::fs::read(dir.join("d12a-run").join(super::super::super::run_sink::segment_file_name(k))).unwrap()).collect();
    let e4 = verify_run_with_forks(&fr12, &b12, &ForkReceipt { head: rc.head.clone(), forks: segs.clone(), tail: rc.tail.clone() }, 3).err().expect("THE D55 VERIFIER ACCEPTED D12a SEGMENTS AS FORKS");
    eprintln!("D60 FRESH-PROCESS VERIFY | the D55 verifier on the D12a segments as forks | REFUSED: {e4}");
    run::verify_run_from_dir(&st12, &b12, &dir.join("d12a-run")).unwrap_or_else(|e| panic!("the D12a test receipt does not verify in a fresh process: {e}"));
    eprintln!("D60 FRESH-PROCESS VERIFY | the D12a receipt VERIFIES under D12a; all four cross-checks refused");
}

// ------------------------------------------------------------------ D60 review closure (2026-11-02)

/// a fresh scratch directory for one test (the trained tests' temp root)
fn scratch(tag: &str) -> PathBuf {
    crate::private_block::trained_block_tests::base_dir(&format!("d60-close-{tag}"))
}

/// **D60 REVIEW F1: THE FORK VERIFIER'S OWN PREFLIGHT HAS NEGATIVE CONTROLS.**
/// At the R13 rung with `L = 3` and an HONEST receipt, the verifier is handed
/// public blocks that are not the statement's, and each case is refused by
/// its ruling BEFORE any frame is decoded (no `D55 wire:` text) — through
/// `verify_run_with_forks` and through `verify_run_with_forks_from_dir`, the
/// latter on the honest directory AND on a directory that does not exist
/// (so the refusal comes before the directory is even listed):
/// * (a1) blocks 0 and 1 swapped: block 1 (the other-gate twin) at stage 0
///   meets stage 0's gate denominator (the R13 stage shape, CS-1's check);
/// * (a2) block 1 with one public weight changed — the SAME stage shape,
///   another digest: refused by CS-6 and by nothing else (the preflight with
///   its digest loop off accepts it, so the loop is what this case pins);
/// * (b) a list of two blocks: CS-6's count;
/// * (c1) block 0 at stage 1 (a block that fits another stage's shape);
/// * (c2) block 1 with a feed-forward word outside its support: ruling CS-1;
/// * (d) two fork frames (and, on disk, a directory missing fork 2).
///
/// The honest prover refuses (a1), (a2) and (c2) by the same rulings.
#[test]
fn d60_f1_the_fork_verifier_refuses_blocks_that_are_not_the_statements() {
    let mut r = rung(3, 190);
    let (rc, _) = prove_forks(&mut r, 3);
    let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
    verify_run_with_forks(&fr, &r.blocks, &rc, 3).expect("the honest L3 receipt verifies");
    let root = scratch("f1");
    let dir = root.join("run");
    std::fs::create_dir(&dir).unwrap();
    write_fork_receipt(&dir, &rc).unwrap();
    verify_run_with_forks_from_dir(&fr, &r.blocks, &dir, 3).expect("the honest L3 receipt verifies from its directory");
    let missing = root.join("no-such-run-directory");
    // the mutated block lists
    let changed_weight = |blocks: &[BlockPublic]| -> Vec<BlockPublic> {
        let mut v = blocks.to_vec();
        let w = &mut v[1].attention.wq;
        let i = w.iter().position(|&x| x != 0).expect("a nonzero wq word");
        w[i] = if w[i] > 0 { w[i] - 1 } else { w[i] + 1 };
        v
    };
    let ssh = r.st.stage_shape(1).unwrap();
    let off_support = |blocks: &[BlockPublic]| -> Vec<BlockPublic> {
        let mut v = blocks.to_vec();
        let at = if ssh.d_pad > ssh.width { ssh.width * ssh.f_pad } else { ssh.hidden };
        assert!(ssh.d_pad > ssh.width || ssh.f_pad > ssh.hidden, "the rung's feed-forward plane has no padding to write into");
        v[1].feed_forward.wg_t[at] = 1;
        v
    };
    let swapped = |blocks: &[BlockPublic]| -> Vec<BlockPublic> {
        let mut v = blocks.to_vec();
        v.swap(0, 1);
        v
    };
    let a2 = changed_weight(&r.blocks[..]);
    assert_ne!(a2[1].digest(), r.blocks[1].digest());
    assert!(a2[1].check_for_shape(&ssh).is_ok(), "the changed-weight block does not fit its stage shape, so (a2) would not isolate CS-6");
    let mut c1 = r.blocks.clone();
    c1[1] = r.blocks[0].clone();
    let cases: Vec<(&str, Vec<BlockPublic>, &str)> = vec![
        ("(a1) blocks 0 and 1 swapped", swapped(&r.blocks[..]), "gate denominator differs from the stage shape"),
        ("(a2) block 1 with one public weight changed", a2.clone(), "ruling CS-6 — block 1 handed to the run is not the block the run statement names"),
        ("(b) two blocks for a three-block statement", r.blocks[..2].to_vec(), "ruling CS-6 — the run statement names 3 blocks and 2 public statements were handed"),
        ("(c1) block 0 at stage 1", c1, "private run: block 1: R13 public folded gate denominator differs from the stage shape"),
        ("(c2) block 1 with a feed-forward word outside its support", off_support(&r.blocks[..]), "ruling CS-1"),
    ];
    for (what, blocks, want) in &cases {
        let e = verify_run_with_forks(&fr, blocks, &rc, 3).err().unwrap_or_else(|| panic!("{what}: THE FORK VERIFIER ACCEPTED BLOCKS THAT ARE NOT THE STATEMENT'S"));
        assert!(e.contains(*want) && !e.contains("D55 wire:"), "{what}: not refused by its ruling before any frame was decoded: {e}");
        for (d, which) in [(&dir, "the honest directory"), (&missing, "a directory that does not exist")] {
            let e2 = verify_run_with_forks_from_dir(&fr, blocks, d, 3).err().unwrap_or_else(|| panic!("{what}: THE FORK VERIFIER ACCEPTED IT FROM {which}"));
            assert_eq!(e2, e, "{what}: from {which}, the refusal is not the preflight's (before the directory is listed)");
        }
        eprintln!("D60 F1 | {what} | REFUSED by the preflight (in memory, from the directory and before a missing directory is listed): {e}");
    }
    // (a2) is refused by the digest loop ALONE: the preflight without it admits it
    preflight(&r.st, &a2, false).expect("the preflight without its digest loop refuses the changed-weight block: (a2) does not isolate CS-6");
    assert!(preflight(&r.st, &a2, true).unwrap_err().contains("ruling CS-6"));
    // (d) the frame count: two fork frames, and a directory missing fork 2
    let short = ForkReceipt { forks: rc.forks[..2].to_vec(), ..rc.clone() };
    let e = verify_run_with_forks(&fr, &r.blocks, &short, 3).err().expect("TWO FORK FRAMES VERIFIED FOR A THREE-BLOCK RUN");
    assert!(e.contains("2 fork frames were offered, this run has 3") && !e.contains("D55 wire:"), "{e}");
    eprintln!("D60 F1 | (d) two fork frames for a three-block run | REFUSED before any frame is decoded: {e}");
    let gone = root.join("run-missing-fork-2");
    std::fs::create_dir(&gone).unwrap();
    write_fork_receipt(&gone, &rc).unwrap();
    std::fs::remove_file(gone.join(d55_fork_file_name(2))).unwrap();
    let e = verify_run_with_forks_from_dir(&fr, &r.blocks, &gone, 3).err().expect("A DIRECTORY MISSING FORK 2 VERIFIED");
    assert!(e.contains("is missing d55-fork-002.bin") && !e.contains("D55 wire:"), "{e}");
    eprintln!("D60 F1 | (d) a directory missing fork 2 | REFUSED before any frame is read: {e}");
    // the honest prover refuses the same lists by the same rulings
    type Mutate<'m> = &'m dyn Fn(&[BlockPublic]) -> Vec<BlockPublic>;
    let prover_cases: [(&str, Mutate, &str); 3] = [
        ("(a1) blocks 0 and 1 swapped", &swapped, "gate denominator differs from the stage shape"),
        ("(a2) block 1 with one public weight changed", &changed_weight, "ruling CS-6"),
        ("(c2) a feed-forward word outside its support", &off_support, "ruling CS-1"),
    ];
    for (i, (what, mutate, want)) in prover_cases.into_iter().enumerate() {
        let mut p = rung(3, 191 + i as u8);
        let blocks = mutate(&p.blocks[..]);
        let fp = ForkRun::new(&p.st, D55OptIn::registered_profile()).unwrap();
        let e = prove_run_with_forks(&fp, &blocks, &mut p.src, p.owners.take().unwrap(), 3).err().unwrap_or_else(|| panic!("{what}: THE HONEST FORK PROVER PROVED A RUN OVER BLOCKS THAT ARE NOT THE STATEMENT'S"));
        assert!(e.contains(want), "{what}: the prover's refusal is not its ruling: {e}");
        eprintln!("D60 F1 | the honest prover on {what} | REFUSED: {e}");
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// **D60 REVIEW F3: THE CLI FAILS CLOSED FOR A D55 RUN UNTIL THE PRIVACY GATE
/// HAS PASSED.** The admission rule in both arms of the production constant,
/// then the CLI end to end on a copy of the public synthetic fixture (`L =
/// 1`): (1) `stack-prove --d55-workers 1` WITHOUT the acknowledgement is
/// refused and creates nothing; the acknowledgement without `--d55-workers`
/// is refused too; (2) WITH it the run proves, and its directory holds the
/// three frames and the marker and nothing else, while `segments.json` and
/// `statement.json` name no marker; (3) `stack-verify --d55-workers` verifies
/// and publishes the statement (its `d55-publication` event names the
/// marker); (4) a copy with the marker removed still verifies against the
/// SAME published statement and `segments.json` (so the marker is no
/// verified byte) and is reported ABSENT; (5) a marker of other content, a
/// link or a directory under the marker's name is refused by the reader; (6)
/// `--verify-in-process` reads the marked directory.
#[test]
fn d60_f3_the_cli_fails_closed_for_a_d55_run_until_the_privacy_gate_passes() {
    use crate::private_block::trained_block::{d55_prove_admission, trained_stack_prove_command, trained_stack_verify_command, D55_TEST_RECEIPT_FLAG};
    use crate::private_block::trained_block_tests::{copy_tree_for_tests, verifier_copy};
    // the production constant: false until the coordinator's commit
    assert!(!D55_REAL_CONTENT_PRIVACY_GATE_PASSED, "D55_REAL_CONTENT_PRIVACY_GATE_PASSED was flipped: update this test with the gate verdict recorded in D60");
    // the rule, both arms of the constant
    for gate in [false, true] {
        assert_eq!(d55_prove_admission(None, false, gate), Ok(false), "a D12a run is never affected");
        assert!(d55_prove_admission(None, true, gate).unwrap_err().contains("only with --d55-workers"));
        assert_eq!(d55_prove_admission(Some(3), true, gate), Ok(true), "the acknowledgement always marks a test receipt");
    }
    let e = d55_prove_admission(Some(3), false, false).unwrap_err();
    assert!(e.contains("D60 review F3") && e.contains(D55_TEST_RECEIPT_FLAG), "{e}");
    assert_eq!(d55_prove_admission(Some(3), false, true), Ok(false), "after the gate passes, a D55 run needs no acknowledgement");
    // the CLI on a copy of the fixture
    let root = scratch("f3");
    let ex = root.join("r13-h24-wide");
    copy_tree_for_tests(&fixtures().join("r13-h24-wide"), &ex);
    let vc = verifier_copy(&ex);
    let s = |v: &[&str]| -> Vec<String> { v.iter().map(|x| x.to_string()).collect() };
    let (exd, vcd) = (ex.display().to_string(), vc.display().to_string());
    let out = root.join("run");
    let od = out.display().to_string();
    let unverified = root.join("run.unverified-statement");
    // (1) refused without the acknowledgement; nothing exists
    assert_eq!(trained_stack_prove_command(&s(&["--export", &exd, "--seq", "public", "--out", &od, "--d55-workers", "1"])), 1, "A D55 FORK RUN PROVED WITHOUT THE TEST-RECEIPT ACKNOWLEDGEMENT");
    assert!(!out.exists() && !unverified.exists(), "the refused prover created something");
    assert_eq!(trained_stack_prove_command(&s(&["--export", &exd, "--seq", "public", "--out", &od, D55_TEST_RECEIPT_FLAG])), 1, "the acknowledgement was accepted without --d55-workers");
    assert!(!out.exists() && !unverified.exists());
    eprintln!("D60 F3 | stack-prove --d55-workers 1 without {D55_TEST_RECEIPT_FLAG}: REFUSED, nothing created; the flag without --d55-workers: REFUSED");
    // (2) accepted with it; the marker beside the frames, nowhere else
    assert_eq!(trained_stack_prove_command(&s(&["--export", &exd, "--seq", "public", "--out", &od, "--d55-workers", "1", D55_TEST_RECEIPT_FLAG])), 0, "stack-prove --d55-workers with the acknowledgement failed");
    assert_eq!(std::fs::read(out.join(D55_TEST_RECEIPT_MARKER_FILE)).unwrap(), D55_TEST_RECEIPT_MARKER_TEXT);
    let mut names: Vec<String> = std::fs::read_dir(&out).unwrap().map(|e| e.unwrap().file_name().to_string_lossy().to_string()).collect();
    names.sort();
    let mut want: Vec<String> = d55_file_names(1).into_iter().chain(std::iter::once(D55_TEST_RECEIPT_MARKER_FILE.to_string())).collect();
    want.sort();
    assert_eq!(names, want, "the marked run directory");
    let segs = std::fs::read_to_string(unverified.join("segments.json")).unwrap();
    let stmt = std::fs::read_to_string(unverified.join("statement.json")).unwrap();
    assert!(!segs.contains("NOT_FOR_PUBLICATION") && !stmt.contains("NOT_FOR_PUBLICATION") && segs.matches("\"file\"").count() == 3, "the marker reached segments.json or statement.json");
    let id = stmt.split("\"trained_statement_identity\": \"").nth(1).unwrap().split('"').next().unwrap().to_string();
    assert!(run::fork::d55_test_receipt_marker(&out).unwrap());
    // (3) the fresh verifier verifies, publishes, and reports the marker
    assert_eq!(trained_stack_verify_command(&s(&["--export", &vcd, "--artifact", &od, "--expect-statement", &id, "--d55-workers", "1"])), 0, "stack-verify --d55-workers refused the marked test receipt");
    assert!(out.join("statement").join("statement.json").exists() && !unverified.exists(), "the verified statement was not published");
    assert!(run::fork::d55_test_receipt_marker(&out).unwrap(), "the marker did not survive the verification");
    // (4) the marker is no verified byte: without it the same statement and
    // segments.json still check, and it is reported ABSENT
    let bare = root.join("run-without-marker");
    copy_tree_for_tests(&out, &bare);
    std::fs::remove_file(bare.join(D55_TEST_RECEIPT_MARKER_FILE)).unwrap();
    assert!(!run::fork::d55_test_receipt_marker(&bare).unwrap());
    assert_eq!(trained_stack_verify_command(&s(&["--export", &vcd, "--artifact", &bare.display().to_string(), "--expect-statement", &id, "--d55-workers", "1"])), 0, "without its marker, the receipt no longer checks against its own published statement");
    // (5) anything else under the marker's name is refused by the reader
    let marker = out.join(D55_TEST_RECEIPT_MARKER_FILE);
    let mut other = D55_TEST_RECEIPT_MARKER_TEXT.to_vec();
    other[0] ^= 0x20;
    let elsewhere = root.join("elsewhere.txt");
    std::fs::write(&elsewhere, D55_TEST_RECEIPT_MARKER_TEXT).unwrap();
    for what in ["a marker of other content (its length)", "a symbolic link to a true marker", "a directory"] {
        std::fs::remove_file(&marker).unwrap();
        match what {
            "a directory" => std::fs::create_dir(&marker).unwrap(),
            "a symbolic link to a true marker" => std::os::unix::fs::symlink(&elsewhere, &marker).unwrap(),
            _ => std::fs::write(&marker, &other).unwrap(),
        }
        assert_eq!(trained_stack_verify_command(&s(&["--export", &vcd, "--artifact", &od, "--expect-statement", &id, "--d55-workers", "1"])), 1, "{what} under the marker's name was accepted");
        let e = d55_test_receipt_marker(&out).unwrap_err();
        eprintln!("D60 F3 | {what} under the marker's name | REFUSED: {e}");
        if marker.is_dir() {
            std::fs::remove_dir(&marker).unwrap();
        } else {
            std::fs::remove_file(&marker).unwrap();
        }
        std::fs::write(&marker, D55_TEST_RECEIPT_MARKER_TEXT).unwrap();
    }
    assert_eq!(trained_stack_verify_command(&s(&["--export", &vcd, "--artifact", &od, "--expect-statement", &id, "--d55-workers", "1"])), 0, "the restored marked receipt no longer verifies");
    // (6) --verify-in-process reads the marked directory
    let o2 = root.join("run-in-process");
    assert_eq!(trained_stack_prove_command(&s(&["--export", &exd, "--seq", "public", "--out", &o2.display().to_string(), "--d55-workers", "1", D55_TEST_RECEIPT_FLAG, "--verify-in-process"])), 0, "stack-prove --verify-in-process on a marked run failed");
    assert!(o2.join("statement").join("statement.json").exists() && run::fork::d55_test_receipt_marker(&o2).unwrap());
    eprintln!("D60 F3 | with {D55_TEST_RECEIPT_FLAG}: proved, the directory marked {D55_TEST_RECEIPT_MARKER_FILE} (3 frames + the marker; segments.json and statement.json name no marker); stack-verify verifies and reports it; the receipt without its marker checks against the same statement; other content, a link or a directory under its name is refused; --verify-in-process reads the marked directory");
    std::fs::remove_dir_all(&root).unwrap();
}

/// **D60 REVIEW F4: A FIFO OR A SYMBOLIC LINK SWAPPED IN BETWEEN A BOUNDED
/// READER'S CHECK AND ITS OPEN IS REFUSED, WITHOUT HANGING**, on this target
/// (the macOS work box, where the open flags were x86-64-Linux-only). For the
/// D55 frame reader, D12a's segment reader and regular-file reader, and the
/// token-table reader: a regular file of the counted length passes the
/// `lstat` checks, then the test hook (`run::before_open_hook_for_tests`)
/// swaps in (i) a FIFO with no writer — without `O_NONBLOCK` the open would
/// block for ever; the reader runs on its own thread and the test fails at a
/// timeout instead of hanging — refused by the `fstat` re-check; (ii) a
/// symbolic link to a regular file of the SAME length — without
/// `O_NOFOLLOW` it would be followed and read — refused at the open
/// (`ELOOP`).
#[test]
fn d60_f4_a_fifo_or_symlink_swapped_in_after_the_check_is_refused_without_hanging() {
    use std::sync::atomic::AtomicBool;
    use std::sync::Arc;
    // (`HL_D60_F4_MUTANT=1` skips this precondition only, for the closure's
    // mutation check: a build without the macOS values must then FAIL below)
    if std::env::var("HL_D60_F4_MUTANT").is_err() {
        assert!(run::NOFOLLOW_NONBLOCK.is_some(), "this target has no O_NOFOLLOW | O_NONBLOCK values: the window between the check and the open is unprotected (D60 review F4)");
    }
    let root = scratch("f4");
    // the D12a segment reader's counted length, from a one-block rung statement
    let seg_want = {
        let r = rung(1, 195);
        super::super::super::wire::segment_len(&r.st.stage_layout(0).unwrap(), r.st.seg_geom(0).unwrap())
    };
    let table_want = 4096usize;
    // (`HL_D60_F4_SWAPS`, e.g. `symlink`, narrows the swaps for the mutation check)
    let swaps: Vec<String> = std::env::var("HL_D60_F4_SWAPS").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_else(|_| vec!["FIFO".into(), "symlink".into()]);
    for reader in ["D55 frame", "D12a segment", "D12a regular file", "token table"] {
        for swap in swaps.iter().map(String::as_str) {
            let tag = format!("{}-{}", reader.replace(' ', "-"), swap);
            let p = root.join(format!("{tag}.bin"));
            let decoy = root.join(format!("{tag}.decoy"));
            let want = if reader == "D12a segment" { seg_want } else { table_want };
            let bytes = vec![7u8; want];
            std::fs::write(&p, &bytes).unwrap();
            std::fs::write(&decoy, &bytes).unwrap();
            let sha = crate::private_block::trained_block::hex(&crate::private_block::trained_block::sha256(&bytes));
            let fired = Arc::new(AtomicBool::new(false));
            let (tx, rx) = std::sync::mpsc::channel();
            let (fired2, swap2, reader2) = (fired.clone(), swap.to_string(), reader.to_string());
            std::thread::spawn(move || {
                let st = (reader2 == "D12a segment").then(|| rung(1, 195).st);
                run::before_open_hook_for_tests(Box::new(move |path: &std::path::Path| {
                    std::fs::remove_file(path).unwrap();
                    if swap2 == "FIFO" {
                        assert!(std::process::Command::new("mkfifo").arg(path).status().map(|x| x.success()).unwrap_or(false), "mkfifo");
                    } else {
                        std::os::unix::fs::symlink(&decoy, path).unwrap();
                    }
                    fired2.store(true, Ordering::SeqCst);
                }));
                let r: Result<(), String> = match reader2.as_str() {
                    "D55 frame" => read_frame_bounded("fork frame 0", &p, want, usize::MAX).map(|_| ()),
                    "D12a segment" => run::read_segment_bounded(st.as_ref().unwrap(), 0, &p).map(|_| ()),
                    "D12a regular file" => run::read_regular_file_bounded(&p, want as u64, true).map(|_| ()),
                    _ => crate::private_block::token_io::load::read_exact_streamed(&p, want, &sha, |_| {}),
                };
                let _ = tx.send(r);
            });
            let r = rx.recv_timeout(std::time::Duration::from_secs(60)).unwrap_or_else(|_| panic!("{reader}, a {swap} swapped in after the check: THE READER HUNG (no O_NONBLOCK on this target?)"));
            assert!(fired.load(Ordering::SeqCst), "{reader}, {swap}: the swap hook never ran (the reader did not open through run::open_nofollow_nonblock)");
            let e = r.err().unwrap_or_else(|| panic!("{reader}: A {swap} SWAPPED IN AFTER THE CHECK WAS READ (no O_NOFOLLOW on this target?)"));
            let wanted = if swap == "FIFO" { "changed after its check" } else { "cannot be opened as a regular file" };
            assert!(e.contains(wanted), "{reader}, {swap}: refused, but not at the open / fstat re-check: {e}");
            eprintln!("D60 F4 | {reader} | a {swap} swapped in between the lstat and the open | REFUSED without hanging: {e}");
        }
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// **D60 REVIEW F7: the on-disk reader checks each frame's header against the
/// verifier's own values before it reads the next frame.** A run directory
/// whose frame `j` carries a wrong header is refused by THAT header, and a
/// FIFO standing in for a LATER frame is never reached (its refusal would
/// name it): the head's binding (the tail a FIFO), the head's S0 tag (fork 0
/// a FIFO), fork 0's binding (fork 1 a FIFO), fork 1's start tag (fork 2 a
/// FIFO), the tail's binding; the honest directory verifies.
#[test]
fn d60_f7_the_on_disk_reader_checks_each_header_before_it_reads_the_next_frame() {
    let mut r = rung(3, 196);
    let (rc, _) = prove_forks(&mut r, 3);
    let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
    let root = scratch("f7");
    let flip = |p: &std::path::Path, at: usize| {
        let mut b = std::fs::read(p).unwrap();
        b[at] ^= 1;
        std::fs::write(p, b).unwrap();
    };
    let head_len = super::super::super::wire::fork::head_len(3);
    let cases: [(&str, String, usize, Option<String>, &str); 5] = [
        ("the head's binding", D55_HEAD_FILE.to_string(), 8, Some(D55_TAIL_FILE.to_string()), "the head belongs to another run"),
        ("the head's S0 tag", D55_HEAD_FILE.to_string(), head_len - 1, Some(d55_fork_file_name(0)), "the head's S0 tag is not the verifier's own S0"),
        ("fork 0's binding", d55_fork_file_name(0), 8, Some(d55_fork_file_name(1)), "fork frame 0 belongs to another run"),
        ("fork 1's start tag", d55_fork_file_name(1), 60, Some(d55_fork_file_name(2)), "fork frame 1's start tag is not the verifier's own fork-1 position"),
        ("the tail's binding", D55_TAIL_FILE.to_string(), 8, None, "the tail belongs to another run"),
    ];
    for (i, (what, file, at, fifo, want)) in cases.iter().enumerate() {
        let d = root.join(format!("case-{i}"));
        std::fs::create_dir(&d).unwrap();
        write_fork_receipt(&d, &rc).unwrap();
        flip(&d.join(file), *at);
        if let Some(f) = fifo {
            std::fs::remove_file(d.join(f)).unwrap();
            assert!(std::process::Command::new("mkfifo").arg(d.join(f)).status().map(|x| x.success()).unwrap_or(false), "mkfifo");
        }
        let e = read_fork_receipt(&fr, &d).err().unwrap_or_else(|| panic!("{what}: THE READER ACCEPTED A WRONG HEADER"));
        assert!(e.contains(*want) && !e.contains("not a regular file"), "{what}: not refused by that header before the next frame was read: {e}");
        let e2 = verify_run_with_forks_from_dir(&fr, &r.blocks, &d, 3).err().expect("verified");
        assert_eq!(e2, e, "{what}: the directory verifier's refusal is not the reader's");
        eprintln!("D60 F7 | {what} wrong{} | REFUSED by the reader at that header: {e}", fifo.as_ref().map(|f| format!(" ({f} a FIFO, never reached)")).unwrap_or_default());
    }
    let d = root.join("honest");
    std::fs::create_dir(&d).unwrap();
    write_fork_receipt(&d, &rc).unwrap();
    verify_run_with_forks_from_dir(&fr, &r.blocks, &d, 3).expect("the honest directory verifies");
    std::fs::remove_dir_all(&root).unwrap();
}

/// **D60 REVIEW F8 (b): a prover whose EVERY fork worker panics FAILS, and
/// does not hang.** `L = 3` on two workers, so a third job waits on the
/// rendezvous queue after both workers have panicked on their first (before
/// the fix the feeder blocked there for ever, the receiver kept alive in its
/// `Mutex`). The prover runs on its own thread and the test fails at a
/// timeout instead of hanging.
#[test]
fn d60_f8_a_prover_whose_every_worker_panics_fails_and_does_not_hang() {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut r = rung(3, 197);
        let fr = ForkRun::new(&r.st, D55OptIn::registered_profile()).unwrap();
        let _p = PanicInEveryFork::on();
        let res = prove_run_with_forks(&fr, &r.blocks, &mut r.src, r.owners.take().unwrap(), 2).map(|_| ());
        let _ = tx.send(res);
    });
    let res = rx.recv_timeout(std::time::Duration::from_secs(120)).expect("THE FORK PROVER HUNG after every worker panicked (D60 review F8 (b))");
    let e = res.err().expect("a prover whose every fork panicked returned a receipt");
    assert!(e.contains("its worker panicked") && e.contains("D60 F8 test switch"), "{e}");
    eprintln!("D60 F8 | every fork worker panics (L3, 2 workers) | the prover FAILS and returns: {e}");
}

/// **D60 REVIEW F2, tooling (`#[ignore]`d): write an `L`-layer R13 export
/// from the public synthetic fixture `r13-h24-wide`** into
/// `HL_D60_EXPORT_DIR` (a new directory, outside the repository), `L` =
/// `HL_D60_EXPORT_L` (default 3): every layer is the fixture's layer 0 (its
/// arrays copied, its manifest with `"layer": k`), the variant
/// `r13-h24-wide-x<L>-d60`, and the public sequence `seq_public` chained by
/// the native witness builder (`x_in` of layer `k + 1` is the builder's
/// output of layer `k`; `stack-prove`'s parity pass checks each against the
/// builder again). Public synthetic data only: no real content. With
/// `HL_D60_EXPORT_UP_TO=1`, `L` is a MAXIMUM: the export holds the longest
/// admissible prefix of the repeated-layer chain (the residual stream grows
/// layer by layer until the norm's range refuses).
#[test]
#[ignore = "D60 F2 tooling: HL_D60_EXPORT_DIR (new), HL_D60_EXPORT_L, HL_D60_EXPORT_UP_TO"]
fn d60_close_write_r13_multi_layer_test_export() {
    let out = PathBuf::from(std::env::var("HL_D60_EXPORT_DIR").expect("HL_D60_EXPORT_DIR names the new export directory"));
    let max_l: usize = env_or("HL_D60_EXPORT_L", 3usize);
    let up_to = std::env::var("HL_D60_EXPORT_UP_TO").is_ok_and(|v| v == "1");
    write_r13_multi_layer_export(&out, max_l, up_to, None);
}

/// the writer of [`d60_close_write_r13_multi_layer_test_export`] ([A19]: also
/// the production-path tests'): an `L`-layer R13 export from the fixture
/// `r13-h24-wide` into the new directory `out`; with `flip_out_at = Some(k)`,
/// layer `k`'s reference output `x_out` is off by one word (its manifest
/// digest the flipped bytes', so only the sealing pass's parity check
/// refuses it). Returns `L`.
fn write_r13_multi_layer_export(out: &std::path::Path, max_l: usize, up_to: bool, flip_out_at: Option<usize>) -> usize {
    use crate::private_block::trained_block::{hex, sha256};
    let out = out.to_path_buf();
    assert!(!out.exists(), "{} exists; the export is written into a new directory", out.display());
    let src = fixtures().join("r13-h24-wide");
    let p0 = rung_public(1);
    let (x0, _) = p0.ex.load_seq(&p0.shapes[0], "public", 0).unwrap();
    // the chain first: the longest admissible prefix (or exactly `max_l`)
    let mut chain: Vec<(Vec<i16>, Vec<i16>)> = Vec::new();
    let mut x = x0;
    let lay = crate::private_block::layout::Layout::for_shape(&p0.shapes[0]).unwrap();
    for k in 0..max_l {
        // the sealing pass's two refusals: the builder's, and CS-3's lookup misses
        let built = witness::build_for_block(&p0.shapes[0], &p0.blocks[0], &x).and_then(|w| crate::private_block::protocol::check_lookup_misses(&p0.shapes[0], &lay, &p0.blocks[0], &w).map(|_| w));
        match built {
            Ok(w) => {
                let y = unpad(&p0.seed, &w.output().unwrap());
                chain.push((x, y.clone()));
                x = y;
            }
            Err(e) if up_to && k > 0 => {
                eprintln!("D60 F2 EXPORT | layer {k} of the repeated-layer chain is not admissible ({e}); the export holds layers 0..{k}");
                break;
            }
            Err(e) => panic!("layer {k} of the repeated-layer chain is not admissible: {e}"),
        }
    }
    let l = chain.len();
    let variant = format!("r13-h24-wide-x{l}-d60");
    let manifest0 = std::fs::read_to_string(src.join("layer_00/manifest.json")).unwrap();
    assert_eq!(manifest0.matches("\"layer\": 0\n}").count(), 1, "the fixture manifest's layer field");
    let seq = out.join("seq_public");
    std::fs::create_dir_all(&seq).unwrap();
    let (mut layer_entries, mut arrays) = (Vec::new(), Vec::new());
    let arr = |name: &str, b: &[u8]| format!("    \"{name}\": {{\n      \"dtype\": \"int16\",\n      \"file\": \"{name}.bin\",\n      \"sha256\": \"{}\",\n      \"shape\": [\n        {},\n        {}\n      ]\n    }}", hex(&sha256(b)), p0.seed.tokens, p0.seed.width);
    for k in 0..l {
        let ldir = out.join(format!("layer_{k:02}"));
        std::fs::create_dir_all(&ldir).unwrap();
        for e in std::fs::read_dir(src.join("layer_00")).unwrap() {
            let e = e.unwrap();
            if e.file_name() != "manifest.json" {
                std::fs::copy(e.path(), ldir.join(e.file_name())).unwrap();
            }
        }
        let m = manifest0.replace("\"layer\": 0\n}", &format!("\"layer\": {k}\n}}"));
        std::fs::write(ldir.join("manifest.json"), &m).unwrap();
        layer_entries.push(format!("    {{\n      \"dir\": \"layer_{k:02}\",\n      \"layer\": {k},\n      \"manifest_sha256\": \"{}\"\n    }}", hex(&sha256(m.as_bytes()))));
        let (xk, yk) = &chain[k];
        let (xi, mut xo): (Vec<u8>, Vec<u8>) = (xk.iter().flat_map(|v| v.to_le_bytes()).collect(), yk.iter().flat_map(|v| v.to_le_bytes()).collect());
        if flip_out_at == Some(k) {
            xo[0] ^= 1;
        }
        for (name, b) in [(format!("x_in_L{k:02}"), &xi), (format!("x_out_L{k:02}"), &xo)] {
            std::fs::write(seq.join(format!("{name}.bin")), b).unwrap();
            arrays.push(arr(&name, b));
        }
    }
    std::fs::write(seq.join("manifest.json"), format!("{{\n  \"arrays\": {{\n{}\n  }},\n  \"kind\": \"sequence\"\n}}\n", arrays.join(",\n"))).unwrap();
    let profile = std::fs::read_to_string(src.join("profile.json")).unwrap();
    let start = profile.find("\"layers\": [").expect("the fixture profile's layer list");
    let end = start + profile[start..].find("\n  ],").expect("the end of the layer list") + "\n  ],".len();
    let mut p = format!("{}\"layers\": [\n{}\n  ],{}", &profile[..start], layer_entries.join(",\n"), &profile[end..]);
    assert_eq!(p.matches("\"variant\": \"r13-h24-wide\"").count(), 1);
    p = p.replace("\"variant\": \"r13-h24-wide\"", &format!("\"variant\": \"{variant}\""));
    std::fs::write(out.join("profile.json"), &p).unwrap();
    let ex = TrainedExport::load(&out).unwrap_or_else(|e| panic!("the written {l}-layer export does not load: {e}"));
    assert_eq!(ex.layers.len(), l);
    let id = crate::private_block::trained_block::stack_identity_for_tests(&out).unwrap();
    eprintln!("D60 F2 EXPORT | {} | variant {variant} | {l} layers (each the fixture's layer 0) | seq_public chained by the native builder | trained statement identity {} | public synthetic data, not for publication", out.display(), hex(&id));
    l
}

/// **D60 REVIEW F2, the cross-binary check (`#[ignore]`d): ONE production
/// CLI command run inside the TEST binary** (whose `cfg(test)` arms are
/// compiled in, where the release CLI compiles the production ones):
/// `HL_D60_CLI_ARGS` is the command and its flags, whitespace-separated
/// (`stack-prove …` or `stack-verify …`), `HL_D60_CLI_WANT` the expected
/// exit code (default 0). A receipt the release CLI proved is verified here,
/// and one proved here by the release CLI.
#[test]
#[ignore = "D60 F2 cross-binary: HL_D60_CLI_ARGS, HL_D60_CLI_WANT"]
fn d60_close_cli_in_the_test_binary() {
    use crate::private_block::trained_block::{trained_stack_prove_command, trained_stack_verify_command};
    let line = std::env::var("HL_D60_CLI_ARGS").expect("HL_D60_CLI_ARGS names the command");
    let want: i32 = env_or("HL_D60_CLI_WANT", 0i32);
    let args: Vec<String> = line.split_whitespace().map(str::to_string).collect();
    let (cmd, rest) = args.split_first().expect("a command");
    let got = match cmd.as_str() {
        "stack-prove" => trained_stack_prove_command(rest),
        "stack-verify" => trained_stack_verify_command(rest),
        other => panic!("{other} is not stack-prove or stack-verify"),
    };
    eprintln!("D60 F2 TEST-BINARY CLI | {line} | exit {got} (want {want})");
    assert_eq!(got, want, "the test binary's {cmd} exited {got}, not {want}");
}

/// **D60 REVIEW F5, the measurement's other half (`#[ignore]`d): the bytes
/// ONE public block holds resident**, at each `HL_D60_F5_PROFILES` profile
/// (default the R13 rung and Llama-3-8B T128), from the A/B's synthetic block
/// at the profile's true padded geometry (`range16_tests::case`): every
/// padded weight word (i8), the RoPE / exp tables (i64), the activation
/// table and the encoded R13 accuracy data. `load_fork_blocks` holds `L` of
/// them at once on every D55 CLI path; D12a's `BlockCache` holds one.
#[test]
#[ignore = "D60 F5: the resident bytes of one public block per profile"]
fn d60_close_f5_resident_bytes_of_one_public_block() {
    use crate::private_block::shape;
    let names: String = env_or("HL_D60_F5_PROFILES", "R13_RUNG_H24,R13_8B_T128_H24".to_string());
    for name in names.split(',') {
        let spec = shape::ACCURACY_PROFILES.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("{name} is not an R13 profile"));
        let (sh, data, public, ff) = crate::private_block::range16_tests::case(crate::private_block::range16_tests::built(spec.profile), 3);
        let blk = BlockPublic::new(public, ff).with_accuracy(data);
        let a = &blk.attention;
        let f = &blk.feed_forward;
        let words = a.wq.len() + a.wk.len() + a.wv.len() + a.wo.len() + a.gamma_a.len() + f.gamma_m.len() + f.wg_t.len() + f.wu_t.len() + f.wd_t.len();
        let tables = 8 * (a.rope_cos.len() + a.rope_sin.len() + a.exp.len()) + 2 * f.act.len();
        let acc = blk.accuracy().map(|x| x.encode().len()).unwrap_or(0);
        let total = words + tables + acc;
        eprintln!(
            "D60 F5 BLOCK | {name} (T{}, width {}, hidden {}; d_pad {}, f_pad {}) | one public block: {words} B of padded weight words + {tables} B of tables + {acc} B of accuracy data = {total} B ({:.3} GiB); x32 = {:.2} GiB, x22 = {:.2} GiB, x26 = {:.2} GiB",
            sh.tokens,
            sh.width,
            sh.hidden,
            sh.d_pad,
            sh.f_pad,
            total as f64 / (1u64 << 30) as f64,
            32.0 * total as f64 / (1u64 << 30) as f64,
            22.0 * total as f64 / (1u64 << 30) as f64,
            26.0 * total as f64 / (1u64 << 30) as f64
        );
    }
}

/// **[A11] the fork pools' size rule.** By default each fork worker of a run on
/// `w > 1` workers gets its own pool of ceil(cores / w) threads, and a run on one
/// worker keeps the global pool; an explicit size wins, and 0 is the global pool.
#[test]
fn a11_the_fork_pool_size_rule() {
    let cores = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    set_fork_pool_auto_for_test();
    assert_eq!(fork_pool_threads(1), 0, "one worker keeps the global pool");
    for w in [2usize, 3, 6, 8] {
        assert_eq!(fork_pool_threads(w), cores.div_ceil(w), "the default at {w} workers");
    }
    set_fork_pool_for_test(Some(0));
    assert_eq!(fork_pool_threads(6), 0);
    set_fork_pool_for_test(Some(5));
    assert_eq!(fork_pool_threads(6), 5);
    assert_eq!(fork_pools(3).unwrap().iter().filter(|p| p.as_ref().is_some_and(|p| p.current_num_threads() == 5)).count(), 3);
    set_fork_pool_for_test(None);
}

// ------------------------------------------------------------------ the A/B

fn env_or<T: std::str::FromStr>(name: &str, default: T) -> T {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// A7: this process's user + system CPU seconds so far (`getrusage(RUSAGE_SELF)`;
/// NaN if the call fails)
fn cpu_seconds() -> f64 {
    let u = usage_now();
    u.user + u.sys
}

/// A11: what `getrusage(RUSAGE_SELF)` says of this process so far: user and
/// system CPU seconds, minor and major page faults, voluntary and involuntary
/// context switches (NaN / 0 if the call fails)
#[derive(Clone, Copy, Debug, Default)]
struct Usage {
    user: f64,
    sys: f64,
    minflt: i64,
    majflt: i64,
    nvcsw: i64,
    nivcsw: i64,
}

impl Usage {
    fn since(self, before: Usage) -> Usage {
        Usage { user: self.user - before.user, sys: self.sys - before.sys, minflt: self.minflt - before.minflt, majflt: self.majflt - before.majflt, nvcsw: self.nvcsw - before.nvcsw, nivcsw: self.nivcsw - before.nivcsw }
    }
}

fn usage_now() -> Usage {
    // `tv_usec` is 32-bit on macOS (then 4 bytes of padding) and the low half of a
    // 64-bit word on little-endian Linux
    #[repr(C)]
    struct Timeval {
        sec: i64,
        usec: i32,
    }
    // `struct rusage` on 64-bit macOS and Linux: two timevals, then fourteen longs
    // (maxrss, ixrss, idrss, isrss, minflt, majflt, nswap, inblock, oublock,
    // msgsnd, msgrcv, nsignals, nvcsw, nivcsw)
    #[repr(C)]
    struct Rusage {
        utime: Timeval,
        stime: Timeval,
        rest: [i64; 14],
    }
    extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    let mut r = Rusage { utime: Timeval { sec: 0, usec: 0 }, stime: Timeval { sec: 0, usec: 0 }, rest: [0; 14] };
    // SAFETY: RUSAGE_SELF (0) fills the caller's struct, whose layout is the C one
    if unsafe { getrusage(0, &mut r) } != 0 {
        return Usage { user: f64::NAN, sys: f64::NAN, ..Usage::default() };
    }
    Usage {
        user: r.utime.sec as f64 + r.utime.usec as f64 * 1e-6,
        sys: r.stime.sec as f64 + r.stime.usec as f64 * 1e-6,
        minflt: r.rest[4],
        majflt: r.rest[5],
        nvcsw: r.rest[12],
        nivcsw: r.rest[13],
    }
}

/// A12: one fork call's table builds, per slot: the time a fork spent building
/// the slot's tables (summed over the forks, per block of the call's `l`), and
/// how many of those builds ran on the device. Read and reset by the call.
fn a12_report(name: &str, l: usize, n: usize, arm: &str) {
    let rows = crate::private_block::argument::a12_take_table_times();
    let blocks = l.max(1) as f64;
    let total: u64 = rows.iter().map(|r| r.1).sum();
    let parts: Vec<String> = rows.iter().filter(|r| r.1 as f64 / blocks >= 5e4).map(|(s, ns, b, d)| format!("s{s:02} {:.2} ms ({d}/{b} dev)", *ns as f64 * 1e-6 / blocks)).collect();
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    let dev = format!(" | device builds so far {:?}", crate::gpu::MetalTables::build_stats());
    #[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
    let dev = String::new();
    eprintln!("D55-AB A12 TABLES {name} L{l} forks N{n} [{arm}]: table builds {:.2} ms per block (summed over the forks) | {}{dev}", total as f64 * 1e-6 / blocks, parts.join(", "));
}

/// A11: one fork call's diagnostic lines: the process's usage over the call,
/// the fork workers' own thread CPU against their `prove_core` walls, and,
/// when the phase clock was on, every phase summed over the forks
fn a11_report(name: &str, l: usize, n: usize, arm: &str, wall: f64, u: Usage, st: &ForkStats) {
    let core: f64 = st.fork_core_s.iter().sum();
    let tcpu: f64 = st.fork_thread_cpu_s.iter().sum();
    eprintln!(
        "D55-AB A11 USAGE {name} L{l} forks N{n} [{arm}]: wall {wall:.3} s, forks {:.3} s | process user {:.1} s + sys {:.1} s = {:.1} cores | minor faults {} ({:.0}/s), major {} | csw voluntary {}, involuntary {} | fork workers: prove_core {core:.2} s summed, their own thread CPU {tcpu:.2} s ({:.0}%)",
        st.forks_s,
        u.user,
        u.sys,
        (u.user + u.sys) / wall,
        u.minflt,
        u.minflt as f64 / wall,
        u.majflt,
        u.nvcsw,
        u.nivcsw,
        if core > 0.0 { 100.0 * tcpu / core } else { 0.0 }
    );
    if st.fork_phases.iter().all(|p| p.is_empty()) {
        return;
    }
    let mut order: Vec<String> = Vec::new();
    let mut sum: std::collections::HashMap<String, f64> = std::collections::HashMap::new();
    for rows in &st.fork_phases {
        for (label, s) in rows {
            if !sum.contains_key(label) {
                order.push(label.clone());
            }
            *sum.entry(label.clone()).or_insert(0.0) += s;
        }
    }
    let total: f64 = sum.values().sum();
    let blocks = st.fork_phases.len().max(1) as f64;
    for label in &order {
        let s = sum[label];
        eprintln!("D55-AB A11 PHASE N{n} [{arm}] | {label:<64} | {s:>8.3} s summed over {blocks} forks | {:>8.2} ms per block | {:>5.1}%", 1e3 * s / blocks, 100.0 * s / total.max(1e-12));
    }
    eprintln!("D55-AB A11 PHASE N{n} [{arm}] | {:<64} | {total:>8.3} s summed over {blocks} forks | {:>8.2} ms per block (prove_core {:.2} ms)", "ALL PHASES", 1e3 * total / blocks, 1e3 * core / blocks);
}

/// A7: one arm of the in-process GPU-policy A/B (`HL_D55_GPU_AB`), from `+`-joined
/// words: `shared` / `thread` (the queues), `spin` / `block` / `spin<us>` (the wait),
/// `hostfold` / `devfold` (the opening's row fold). Unnamed parts keep the defaults
/// (spin, host fold; the process's queue mode).
#[derive(Clone, Debug)]
struct GpuArm {
    label: String,
    per_thread: Option<bool>,
    wait: Option<u64>,
    devfold: bool,
    /// A11: `phases` turns the phase clock on in every fork (diagnostic; no byte changes)
    phases: bool,
    /// A11: `fp<t>`: each fork worker's own rayon pool of `t` threads; `fpauto`:
    /// the default rule (ceil(cores / workers)); `global`: the one global pool;
    /// unnamed: as the environment says
    fork_pool: Option<usize>,
    /// A12: `devtab`: a device slot's tables built on the device, ahead of its
    /// first round; `devtabsync`: on the device in a command buffer of their
    /// own; `hosttab`: on the host; unnamed: as the environment says
    device_tables: Option<u8>,
    /// A8: the openings' host store fold, `m11` (0, the forms before A8), `sparse`
    /// (1) or `small` (2); unnamed: as the environment says
    a8_form: Option<u8>,
    /// A14: the generator's XOF form, the transcript's absorb form and the lazy
    /// sums (see [`A14Arm`])
    a14: A14Arm,
    /// A15: where the sealing pass builds its witnesses (see [`A15Seal`]); unnamed:
    /// as the environment says
    seal: Option<A15Seal>,
    /// A17: the looked columns, the checked record, the kept matrices (see [`A17Arm`])
    a17: A17Arm,
    /// A16: the builder's forms (see [`a16_word`]); unnamed: as the environment says
    a16: Option<u32>,
    /// A16: `prod`: every witness through production's `build_for_block`
    prod: bool,
    /// A18: the table forms, the registry record, A13's window (see [`A18Arm`])
    a18: A18Arm,
}

// ---- [A14] the A/B words of efficiency plan A14 (the forks' remaining host work) ----

/// **[A14]** the three byte-preserving forms of A14, each `None` as the
/// environment says: `xofb3` / `xof8` (`fill_fp`'s blocks from blake3's XOF, or
/// eight NEON lanes), `trser` / `trpar` (a long transcript absorb serial, or
/// BLAKE3's tree on rayon), `lazy0` / `lazy1` (the host's `Fp2 x Fp` dot products
/// per term, or summed exactly and reduced once); `a14old` / `a14new` set all
/// three off / on (the tree before A14 / every A14 form), `a14def` the A14
/// default (`xofb3+trser+lazy1`: the parallel absorb did not pay and the lane
/// XOF moved no wall on top of the lazy sums; both are opt-in)
#[derive(Clone, Copy, Debug, Default)]
struct A14Arm {
    xof: Option<zkp_core::rng::XofForm>,
    absorb_par: Option<bool>,
    lazy: Option<bool>,
}

/// [A14] one `+`-joined word of an arm, if it is A14's
fn a14_word(a: &mut A14Arm, w: &str) -> bool {
    use zkp_core::rng::XofForm;
    match w {
        "xofb3" => a.xof = Some(XofForm::Blake3),
        "xof8" => a.xof = Some(XofForm::Lanes8),
        "trser" => a.absorb_par = Some(false),
        "trpar" => a.absorb_par = Some(true),
        "lazy0" => a.lazy = Some(false),
        "lazy1" => a.lazy = Some(true),
        "a14old" => *a = A14Arm { xof: Some(XofForm::Blake3), absorb_par: Some(false), lazy: Some(false) },
        "a14new" => *a = A14Arm { xof: Some(XofForm::Lanes8), absorb_par: Some(true), lazy: Some(true) },
        "a14def" => *a = A14Arm { xof: Some(XofForm::Blake3), absorb_par: Some(false), lazy: Some(true) },
        _ => return false,
    }
    true
}

/// [A14] put an arm's forms in force for the whole process (the fork workers
/// read them); `A14Arm::default()` restores the environment's
#[cfg_attr(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))), allow(dead_code))]
fn a14_apply(a: &A14Arm) {
    zkp_core::rng::set_xof_form(a.xof);
    crate::transcript::set_absorb_parallel(a.absorb_par);
    crate::private_block::argument::set_lazy_for_test(a.lazy);
}

// ---- end of [A14] ----

// ---- [A15] the sealing pass's pool (efficiency plan A15) ----

use crate::private_block::trained_block::SealPool;

/// **[A15]** where the harness's sealing pass builds its witnesses: `sp<t>` in
/// production's sealing pool of `t` threads ([`SealPool`]; `sp0` the global pool,
/// called from the harness thread: the harness before A15); `spauto` production's
/// default rule; `spg` the global pool entered on one of its own workers (as
/// `trained_block::seal_and_record`'s `rayon::join` ran each build before A15)
#[derive(Clone, Copy, Debug, PartialEq)]
enum A15Seal {
    Pool(usize),
    Auto,
    GlobalWarm,
}

/// [A15] one `+`-joined word of an arm, if it is A15's (`spin...` stays A7's)
fn a15_word(w: &str) -> Option<A15Seal> {
    match w {
        "spauto" => Some(A15Seal::Auto),
        "spg" => Some(A15Seal::GlobalWarm),
        _ => w.strip_prefix("sp").and_then(|t| t.parse::<usize>().ok()).map(A15Seal::Pool),
    }
}

/// [A15] `spg` in force (the sealing thread of a stream reads it too)
static A15_WARM: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// [A15] put an arm's sealing form in force for the whole process; `None` restores
/// the environment's
fn a15_apply(s: Option<A15Seal>) {
    use crate::private_block::trained_block::{set_seal_pool_auto_for_test, set_seal_pool_for_test};
    A15_WARM.store(s == Some(A15Seal::GlobalWarm), std::sync::atomic::Ordering::Relaxed);
    match s {
        None => set_seal_pool_for_test(None),
        Some(A15Seal::Pool(t)) => set_seal_pool_for_test(Some(t)),
        Some(A15Seal::Auto) => set_seal_pool_auto_for_test(),
        Some(A15Seal::GlobalWarm) => set_seal_pool_for_test(Some(0)),
    }
}

/// [A15] one sealing pass's builder: the pool in force, or (`spg`) the global pool
/// entered on one of its workers
struct A15Sealer {
    warm: bool,
    pool: SealPool,
}

impl A15Sealer {
    fn now() -> A15Sealer {
        A15Sealer { warm: A15_WARM.load(std::sync::atomic::Ordering::Relaxed), pool: SealPool::get().expect("the sealing pool") }
    }
    /// one witness build (the same words wherever it runs)
    fn run<R: Send>(&self, f: impl FnOnce() -> R + Send) -> R {
        if self.warm {
            rayon::join(f, || ()).0
        } else {
            self.pool.run(f)
        }
    }
    fn label(&self) -> String {
        match (self.warm, self.pool.threads()) {
            (true, _) => format!("the global pool of {}, entered on a worker", rayon::current_num_threads()),
            (false, 0) => format!("the global pool of {}, from the calling thread", rayon::current_num_threads()),
            (false, t) => format!("a sealing pool of {t}"),
        }
    }
}

/// [A15] one digest of every plane of every witness of a chain (each witness hashed
/// on its own rayon task, off the clock): its output plane index, then each plane's
/// length and words
fn a15_digest(ws: &[Witness]) -> String {
    use rayon::prelude::*;
    let parts: Vec<[u8; 32]> = ws
        .par_iter()
        .map(|w| {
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
            *h.finalize().as_bytes()
        })
        .collect();
    let mut h = blake3::Hasher::new();
    for d in &parts {
        h.update(d);
    }
    h.finalize().to_hex().to_string()
}

/// [A15] one request from its input: A13's SEALED line (for `a13/seal_pairs.py`; no
/// before-challenge parts here) and the sealing pass's own CPU
#[allow(clippy::too_many_arguments)]
fn a15_sealed_report(name: &str, l: usize, n: usize, arm: &str, wall: f64, seal: f64, u: Usage, st: &ForkStats, pool: &str) {
    let cpu = u.user + u.sys;
    eprintln!(
        "D55-AB A13 SEALED {name} L{l} N{n} [{arm}]: wall {wall:.3} s; sealing pass {seal:.3} s ({:.1} cores busy, {cpu:.1} CPU-s); prove call {:.3} s: preflight {:.3}, commit {:.3}, forks {:.3}, join {:.3} s; 0/{l} forks parked (A15: no before-challenge parts)",
        cpu / seal.max(1e-9),
        st.total_s,
        st.preflight_s,
        st.commit_s,
        st.forks_s,
        st.join_s
    );
    eprintln!(
        "D55-AB A15 SEALED {name} L{l} N{n} [{arm}]: sealing pass {seal:.3} s in {pool}: user {:.2} s + sys {:.2} s = {:.1} cores; csw voluntary {}, involuntary {}; minor faults {}",
        u.user,
        u.sys,
        cpu / seal.max(1e-9),
        u.nvcsw,
        u.nivcsw,
        u.minflt
    );
}

// ---- end of [A15] ----

// ---- [A17] the forks' host work (efficiency plan A17) ----

/// **[A17]** the two forms of `protocol.rs`'s `[A17]` block, each `None` as the
/// environment says: `looked0` / `looked1` (a W16 profile's one-term looked
/// columns copied out first, or read from their planes), `checked0` /
/// `checked1` (each fork re-checks its block's public data, or the preflight's
/// record of that very block stands in); `a17old` / `a17new` both off / on.
/// (Stage 3 also measured a third form, each fork worker's kept `A` and `H`, as
/// the word `reuse1` of the work-in-progress commit; it lost and was removed.)
type A17Arm = (Option<bool>, Option<bool>);

/// [A17] one `+`-joined word of an arm, if it is A17's
fn a17_word(a: &mut A17Arm, w: &str) -> bool {
    match w {
        "looked0" => a.0 = Some(false),
        "looked1" => a.0 = Some(true),
        "checked0" => a.1 = Some(false),
        "checked1" => a.1 = Some(true),
        "a17old" => *a = (Some(false), Some(false)),
        "a17new" => *a = (Some(true), Some(true)),
        _ => return false,
    }
    true
}

/// [A17] put an arm's forms in force for the whole process (the fork workers
/// read them); `(None, None)` restores the environment's
#[cfg_attr(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))), allow(dead_code))]
fn a17_apply(a: A17Arm) {
    crate::private_block::protocol::set_a17_for_test(a.0, a.1);
}

/// [A17] a fork run's blocks that are NOT the same twice: the first `get` of each
/// block (the preflight's) is the honest block, every later one (the fork's) is
/// `other`; the digests are the honest blocks' (so CS-6 passes)
struct A17Turncoat<'b> {
    honest: &'b [BlockPublic],
    other: &'b BlockPublic,
    asked: Vec<std::sync::atomic::AtomicUsize>,
}

impl ForkBlocks for A17Turncoat<'_> {
    fn count(&self) -> usize {
        self.honest.len()
    }
    fn get(&self, k: usize) -> Result<&BlockPublic, String> {
        let b = self.honest.get(k).ok_or_else(|| format!("private run: no public statement for block {k}"))?;
        Ok(if self.asked[k].fetch_add(1, std::sync::atomic::Ordering::SeqCst) == 0 { b } else { self.other })
    }
    fn digest_of(&self, k: usize) -> Result<Digest, String> {
        self.honest.get(k).map(|b| b.digest()).ok_or_else(|| format!("private run: no public statement for block {k}"))
    }
}

/// **[A17] the preflight's record never lets a fork prove a block it did not
/// check.** At the R13 rung (`L = 3`, two workers), with the record in force:
/// (1) the honest run proves (every fork's record covering its block) and
/// verifies; (2) a block source that hands each fork a DIFFERENT block than
/// the preflight checked (the honest block without its public accuracy data,
/// which CS-1 / CS-4 refuse) is refused at the fork by that check's own words,
/// so the run fails closed; (3) the same with the record switched off. A block
/// object cannot change while its record lives (the record borrows it), so "a
/// modified block" is always another object, which is case (2).
#[test]
fn a17_a_fork_refuses_a_block_its_preflight_did_not_check() {
    use crate::private_block::protocol::set_a17_for_test;
    let mut r = rung(3, 171);
    set_a17_for_test(None, Some(true));
    let (rc, _) = prove_forks(&mut r, 2);
    let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
    let ok = verify_run_with_forks(&fr, &r.blocks, &rc, 3);
    set_a17_for_test(None, None);
    ok.expect("the honest D55 fork run with the preflight's records verifies");
    let other = BlockPublic::new(r.blocks[1].attention().clone(), r.blocks[1].feed_forward().clone());
    let want = other.check_for_shape(&r.st.stage_shape(1).unwrap()).expect_err("the block without its accuracy data is refused by CS-1 / CS-4");
    for checked in [true, false] {
        let mut r = rung(3, 172 + checked as u8);
        let turncoat = A17Turncoat { honest: &r.blocks, other: &other, asked: (0..3).map(|_| std::sync::atomic::AtomicUsize::new(0)).collect() };
        let fr = ForkRun::new(&r.st, D55OptIn::unreviewed_prototype()).unwrap();
        set_a17_for_test(None, Some(checked));
        let got = prove_run_with_forks(&fr, &turncoat, &mut r.src, r.owners.take().unwrap(), 2);
        set_a17_for_test(None, None);
        let e = got.err().unwrap_or_else(|| panic!("A FORK PROVED A BLOCK ITS PREFLIGHT DID NOT CHECK (record {checked})"));
        assert!(e.contains(&want), "the refusal is not CS-1 / CS-4's own (record {checked}): {e}");
        assert!(turncoat.asked.iter().all(|n| n.load(std::sync::atomic::Ordering::SeqCst) >= 1), "the preflight did not ask for every block");
        eprintln!("A17 | turncoat blocks, record {checked}: refused at the fork: {}", e.chars().take(160).collect::<String>());
    }
}

// ---- end of [A17] ----

// ---- [A16] the builder's serial remainder (efficiency plan A16) ----

/// [A16] a form's word (`cache`, `quant`, `norm`, `loops`, `once`, `overlap`, `kernels`)
fn a16_form(w: &str) -> Option<u32> {
    use crate::private_block::witness::{A16_CACHE, A16_KERNELS, A16_LOOPS, A16_NORM, A16_ONCE, A16_OVERLAP, A16_QUANT};
    Some(match w {
        "cache" => A16_CACHE,
        "quant" => A16_QUANT,
        "norm" => A16_NORM,
        "loops" => A16_LOOPS,
        "once" => A16_ONCE,
        "overlap" => A16_OVERLAP,
        "kernels" => A16_KERNELS,
        _ => return None,
    })
}

/// **[A16]** one `+`-joined word of an arm, if it is A16's: `a16old` (no form: the
/// builder before A16), `a16all`, `a16def` (the default), `a16<form>` (adds the form to
/// the arm's set, which starts empty), `a16x<form>` (every form but this one; joined
/// words take more out), and `prod` (every witness through production's
/// `witness::build_for_block`, as `seal_and_record` builds it, instead of
/// `build_accuracy`: the same words; `once` acts on that path only)
fn a16_word(forms: &mut Option<u32>, prod: &mut bool, w: &str) -> bool {
    use crate::private_block::witness::{A16_ALL, A16_DEFAULT};
    match w {
        "prod" => *prod = true,
        "a16old" => *forms = Some(0),
        "a16all" => *forms = Some(A16_ALL),
        "a16def" => *forms = Some(A16_DEFAULT),
        _ => {
            if let Some(f) = w.strip_prefix("a16x").and_then(a16_form) {
                *forms = Some(forms.unwrap_or(A16_ALL) & !f);
            } else if let Some(f) = w.strip_prefix("a16").and_then(a16_form) {
                *forms = Some(forms.unwrap_or(0) | f);
            } else {
                return false;
            }
        }
    }
    true
}

/// [A16] `prod` in force (the harness's `build`, on every thread, reads it)
static A16_PROD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// [A16] put an arm's forms and builder in force for the whole process; `(None, false)`
/// restores the environment's forms and `build_accuracy`
fn a16_apply(forms: Option<u32>, prod: bool) {
    crate::private_block::witness::set_a16_for_test(forms);
    A16_PROD.store(prod, std::sync::atomic::Ordering::Relaxed);
}

/// [A16] an arm of the sealing-alone A/B: A15's place and A16's forms and builder
fn a16_seal_arm(spec: &str) -> Option<(Option<A15Seal>, Option<u32>, bool)> {
    let (mut seal, mut forms, mut prod) = (None, None, false);
    for w in spec.split('+').map(str::trim).filter(|w| !w.is_empty()) {
        if let Some(sp) = a15_word(w) {
            seal = Some(sp);
        } else if !a16_word(&mut forms, &mut prod, w) {
            return None;
        }
    }
    Some((seal, forms, prod))
}

// ---- end of [A16] ----

fn gpu_arm(spec: &str) -> Option<GpuArm> {
    let mut a = GpuArm { label: spec.to_string(), per_thread: None, wait: None, devfold: false, phases: false, fork_pool: None, device_tables: None, a8_form: None, a14: A14Arm::default(), seal: None, a17: (None, None), a16: None, prod: false, a18: A18Arm::default() };
    for w in spec.split('+').map(str::trim) {
        if let Some(t) = w.strip_prefix("fp").and_then(|t| t.parse::<usize>().ok()) {
            a.fork_pool = Some(t);
            continue;
        }
        // [A14]
        if a14_word(&mut a.a14, w) {
            continue;
        }
        // [A17]
        if a17_word(&mut a.a17, w) {
            continue;
        }
        // [A15]
        if let Some(sp) = a15_word(w) {
            a.seal = Some(sp);
            continue;
        }
        // [A16]
        if a16_word(&mut a.a16, &mut a.prod, w) {
            continue;
        }
        // [A18]
        if a18_word(&mut a.a18, w) {
            continue;
        }
        match w {
            "global" => a.fork_pool = Some(0),
            "fpauto" => a.fork_pool = Some(usize::MAX),
            "shared" => a.per_thread = Some(false),
            "thread" => a.per_thread = Some(true),
            "spin" => a.wait = None,
            "block" => a.wait = Some(0),
            "hostfold" => a.devfold = false,
            "devfold" => a.devfold = true,
            "phases" => a.phases = true,
            #[cfg(feature = "gpu-metal")]
            "devtab" => a.device_tables = Some(crate::private_block::argument::DT_DEVICE),
            #[cfg(feature = "gpu-metal")]
            "devtabsync" => a.device_tables = Some(crate::private_block::argument::DT_SYNC),
            #[cfg(feature = "gpu-metal")]
            "hosttab" => a.device_tables = Some(crate::private_block::argument::DT_HOST),
            "m11" => a.a8_form = Some(0),
            "sparse" => a.a8_form = Some(1),
            "small" => a.a8_form = Some(2),
            _ => a.wait = Some(w.strip_prefix("spin")?.parse().ok()?),
        }
    }
    Some(a)
}

thread_local! {
    /// A11: the label of the A/B arm the harness thread is running (for the A11 lines)
    static A11_ARM: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

fn a11_arm_label() -> String {
    A11_ARM.with(|a| a.borrow().clone())
}

fn a11_set_arm(label: &str) {
    A11_ARM.with(|a| *a.borrow_mut() = label.to_string());
}

/// **THE D55 A/B ON ONE REQUEST** (`#[ignore]`d; run guarded, alone): a W16
/// 8B T128 stack of `HL_D55_L` layers (default 32) at its true geometry, ONE
/// public synthetic block (M10's recipe: `range16_tests::case`, diagonal
/// weights) at every layer, an honest witness chain from M10's admissible
/// input; D12a serial (`run::prove_run_with`) against the fork run at each
/// `HL_D55_WORKERS` (default 1,2,4,6), `HL_D55_PASSES` warm passes each
/// (default 2) after one cold serial pass, interleaved. Every witness is
/// built BEFORE the timed call (the sealing pass), so both arms time the same
/// thing: the prove call, statement checks to last byte. The first warm pass
/// of every arm is verified. Proved tokens/s per request = T / wall.
#[test]
#[ignore = "heavy: W16 8B T128 32-block runs; guarded, alone, HL_GPU=1 HL_PB_ORACLE=0"]
fn d55_ab_one_request_serial_against_forks() {
    use crate::private_block::shape;
    let name: String = env_or("HL_D55_PROFILE", "W16_8B_T128_H24".to_string());
    // D59: a W16R2 (rate 1/2) base too; D60: and an R13 base, whose fork run
    // is under its REGISTERED D55 profile (the W16 / W16R2 ones under their
    // test-only identities)
    let spec = shape::ACCURACY_PROFILES.iter().chain(shape::W16_PROFILES.iter()).chain(shape::W16R2_PROFILES.iter()).find(|s| s.name == name).expect("an R13, W16 or W16R2 profile name");
    // D60: `HL_D55_ORDER` = `serial-first` (the default), `forks-first`, or
    // `both` (alternating per pass, serial first in even passes)
    let order: String = env_or("HL_D55_ORDER", "serial-first".to_string());
    let l: usize = env_or("HL_D55_L", 32usize);
    let workers: Vec<usize> = std::env::var("HL_D55_WORKERS").unwrap_or_else(|_| "1,2,4,6".into()).split(',').filter_map(|v| v.trim().parse().ok()).collect();
    let passes: usize = env_or("HL_D55_PASSES", 2usize).max(1);
    let builders: usize = env_or("HL_D55_BUILDERS", 8usize).max(1);
    // D64 / H124c: `HL_D55_JIT` = `builders:ahead` pairs (e.g. `4:6,8:8`), one
    // extra fork arm each with every witness built ON the clock ([`Jit`])
    let jit: Vec<(usize, usize)> = std::env::var("HL_D55_JIT")
        .unwrap_or_default()
        .split(',')
        .filter_map(|p| {
            let (b, a) = p.trim().split_once(':')?;
            Some((b.parse::<usize>().ok()?.max(1), a.parse::<usize>().ok()?.max(1)))
        })
        .collect();
    let t0 = Instant::now();
    let original = crate::private_block::range16_tests::built(spec.profile);
    let (sh, data, public, ff) = crate::private_block::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    // [A16] `prod`: production's builder (`build_for_block`, as `seal_and_record`), the same words
    let build = |x: &[i16]| if A16_PROD.load(std::sync::atomic::Ordering::Relaxed) { witness::build_for_block(&sh, &blk, x) } else { witness::build_accuracy(&sh, &public, &ff, &data, x) };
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
    let (mut xs, mut planes) = (vec![x0], Vec::with_capacity(l));
    let (mut input, mut output, mut witness_bytes) = (Vec::new(), Vec::new(), 0usize);
    // the sealing pass: the forward chain, one full witness build per block, serial
    let t_seal = Instant::now();
    for k in 0..l {
        let w = build(&xs[k]).unwrap_or_else(|e| panic!("{}: layer {k} of the synthetic chain is not admissible: {e}", sh.name));
        if k == 0 {
            input = w.planes[ids.at(A_X)].iter().map(|&v| v as i16).collect::<Vec<i16>>();
            witness_bytes = w.planes.iter().map(|p| p.len() * 8).sum();
        }
        let out = w.output().unwrap();
        xs.push(unpad(&sh, &out));
        if k + 1 < l {
            planes.push(out);
        } else {
            output = out;
        }
    }
    let seal_s = t_seal.elapsed().as_secs_f64();
    eprintln!("D55-AB {name} L{l} T{}: the sealing pass (the forward chain as {l} serial full witness builds) {seal_s:.3} s", sh.tokens);
    let digest = blk.digest();
    let run_profile = run::accuracy_run_profile(sh.profile)
        .or_else(|| crate::private_block::w16_privacy_gate_tests::W16_TEST_RUN_PROFILES.iter().find(|(_, b)| *b == sh.profile).map(|(r, _)| *r))
        .expect("an R13 run profile or a W16 test-only run identity");
    let mut prov = Provenance::recipe("D55 A/B fixture (public synthetic)", 1.0, [3; 32], [4; 32]);
    prov.rope_theta = shape::trained_rope_theta(sh.profile).expect("a W16 profile's pinned RoPE base");
    prov.rope_scaling = shape::trained_rope_scaling(sh.profile).expect("a W16 profile's pinned RoPE transform");
    let source = ModelSource { kind: SourceKind::PublicSyntheticRecipe, repo: "synthetic/d55-ab".into(), revision: "d55".into(), weights_sha256: [0; 32], config_sha256: [0; 32], checkpoint_parameters: 0, checkpoint_layers: l as u32 };
    let r0 = LayerRecord::of_block(0, &blk, vec![]);
    let records: Vec<LayerRecord> = (0..l)
        .map(|i| {
            let mut r = r0.clone();
            r.index = i as u32;
            r
        })
        .collect();
    let model = TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(&sh, run_profile, source, IntegerCalibration::as_the_code_proves(&sh, &prov), records).unwrap_or_else(|e| panic!("the synthetic {l}-layer statement: {e}"));
    let rep = RepeatBlock::new(&blk, l);
    eprintln!("D55-AB {name} L{l} T{}: setup {:.1} s (one witness {:.2} GB; {l} alive per call)", sh.tokens, t0.elapsed().as_secs_f64(), witness_bytes as f64 / 1e9);
    // every witness of one call, built before the call on `builders` threads
    let witnesses = || -> Chain {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut got: Vec<(usize, Witness)> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..builders.min(l))
                .map(|_| {
                    let (next, xs, build) = (&next, &xs, &build);
                    sc.spawn(move || {
                        let mut mine = Vec::new();
                        loop {
                            let k = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                            if k >= l {
                                break;
                            }
                            mine.push((k, build(&xs[k]).expect("the chain was admissible")));
                        }
                        mine
                    })
                })
                .collect();
            hs.into_iter().flat_map(|h| h.join().expect("a witness builder")).collect()
        });
        got.sort_by_key(|(k, _)| *k);
        Chain { witnesses: got.into_iter().map(|(_, w)| Some(w)).collect(), planes: planes.clone(), tamper: None }
    };
    let statement = |ctx: u8| -> (RunStatement, Endpoints) {
        let c = [ctx; 32];
        let (expected, owners) = prepare_endpoints(IoSpec::new_shaped(&sh, c, 0, 0).unwrap(), &input, &output).unwrap();
        let st = RunStatement::new_bound_from_digests(RunShape::new(sh.clone(), l, run_profile).unwrap(), c, expected, vec![digest; l], &vec![(0, 0); l], &model).unwrap();
        (st, owners)
    };
    let tok = |wall: f64| sh.tokens as f64 / wall;
    // A7: `HL_D55_TIMELINE=1` records every command buffer's GPU timestamps over
    // each timed call and prints what the GPU did (diagnostic; no byte changes)
    let timeline: bool = env_or("HL_D55_TIMELINE", 0usize) == 1;
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    let tl_start = || if timeline { Some(crate::gpu::gpu_timeline_start()) } else { None };
    #[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
    let tl_start = || -> Option<f64> {
        let _ = timeline;
        None
    };
    // the timeline over `[h0, h0 + wall]` and, when given, the window `(from, len)` in it
    let tl_report = |arm: &str, h0: Option<f64>, wall: f64, window: Option<(f64, f64)>| {
        #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
        if let Some(h0) = h0 {
            let spans = crate::gpu::gpu_timeline_take();
            eprintln!("D55-AB A7 TIMELINE {name} L{l} {arm} (queues {}): the whole call, {wall:.3} s\n{}", crate::gpu::metal_queues_for_test(), crate::gpu::gpu_timeline_report(&spans, h0, h0 + wall));
            if let Some((from, len)) = window {
                eprintln!("D55-AB A7 TIMELINE {name} L{l} {arm} (queues {}): the forks phase, {len:.3} s\n{}", crate::gpu::metal_queues_for_test(), crate::gpu::gpu_timeline_report(&spans, h0 + from, h0 + from + len));
            }
        }
        let _ = (arm, h0, wall, window);
    };
    // arm 0 = D12a serial, arm n = forks on n workers
    let serial = |ctx: u8, verify: bool| -> (f64, usize) {
        let mut src = witnesses();
        let (st, owners) = statement(ctx);
        let mut rep_d12a = RepeatBlock::new(&blk, l);
        let mut segs: Vec<Vec<u8>> = Vec::new();
        let mut bytes = 0usize;
        let h0 = tl_start();
        let t = Instant::now();
        run::prove_run_with(&st, &mut rep_d12a, &mut src, owners, &mut |_, b| {
            bytes += b.len();
            if verify {
                segs.push(b);
            }
            Ok(())
        })
        .expect("the D12a serial run proves");
        let wall = t.elapsed().as_secs_f64();
        tl_report("serial (D12a)", h0, wall, None);
        if verify {
            let tv = Instant::now();
            run::verify_run_with(&st, &mut rep_d12a, &segs).expect("the D12a serial run verifies");
            eprintln!("D55-AB {name} L{l} serial: verified (D12a verifier, one thread) in {:.2} s", tv.elapsed().as_secs_f64());
        }
        (wall, bytes)
    };
    let forked = |ctx: u8, n: usize, verify: bool| -> (f64, usize, ForkStats) {
        let mut src = witnesses();
        let (st, owners) = statement(ctx);
        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
        let h0 = tl_start();
        let u0 = usage_now();
        let _ = crate::private_block::argument::a12_take_table_times();
        let t = Instant::now();
        let (rc, stats) = prove_run_with_forks(&fr, &rep, &mut src, owners, n).expect("the D55 fork run proves");
        let wall = t.elapsed().as_secs_f64();
        let u = usage_now().since(u0);
        let cpu = u.user + u.sys;
        eprintln!("D55-AB A7 CPU {name} L{l} forks N{n}: {cpu:.1} CPU-seconds (user + system, the whole process) over the {wall:.3} s call = {:.1} cores busy on average", cpu / wall);
        a11_report(&name, l, n, &a11_arm_label(), wall, u, &stats);
        a12_report(&name, l, n, &a11_arm_label());
        tl_report(&format!("forks N{n}"), h0, wall, Some((stats.preflight_s + stats.commit_s, stats.forks_s)));
        if verify {
            let tv = Instant::now();
            verify_run_with_forks(&fr, &rep, &rc, 6).expect("the D55 fork run verifies");
            eprintln!("D55-AB {name} L{l} forks N{n}: verified (D55 verifier, 6 threads) in {:.2} s", tv.elapsed().as_secs_f64());
        }
        (wall, rc.bytes(), stats)
    };
    // D64 / H124c: the fork arm with every witness built ON the clock by `b`
    // builder threads, at most `ahead` blocks beyond the feeder
    let forked_jit = |ctx: u8, n: usize, b: usize, ahead: usize, verify: bool| -> (f64, usize, ForkStats) {
        let (st, owners) = statement(ctx);
        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
        let state = std::sync::Mutex::new(JitState { built: (0..l).map(|_| None).collect(), given: vec![false; l], taken: 0, stop: false });
        let cv = std::sync::Condvar::new();
        let next = std::sync::atomic::AtomicUsize::new(0);
        let bk = |k: usize| build(&xs[k]);
        let t = Instant::now();
        let proved = std::thread::scope(|sc| {
            for _ in 0..b.min(l) {
                let (state, cv, next, bk) = (&state, &cv, &next, &bk);
                sc.spawn(move || jit_builder(state, cv, next, ahead, bk));
            }
            let mut src = Jit { state: &state, cv: &cv, planes: &planes };
            let r = prove_run_with_forks(&fr, &rep, &mut src, owners, n);
            if let Ok(mut g) = state.lock() {
                g.stop = true;
            }
            cv.notify_all();
            r
        });
        let wall = t.elapsed().as_secs_f64();
        let (rc, stats) = proved.expect("the D55 fork run proves (witness on the clock)");
        if verify {
            let tv = Instant::now();
            verify_run_with_forks(&fr, &rep, &rc, 6).expect("the D55 fork run verifies (witness on the clock)");
            eprintln!("D55-AB {name} L{l} forks N{n} JIT {b}:{ahead}: verified (D55 verifier, 6 threads) in {:.2} s", tv.elapsed().as_secs_f64());
        }
        (wall, rc.bytes(), stats)
    };
    let mut jit_table: Vec<(String, Vec<f64>)> = jit.iter().flat_map(|&(b, a)| workers.iter().map(move |n| (format!("forks N={n} JIT {b}:{a}"), Vec::new()))).collect();
    // H124c: `HL_D55_SEALED=1` adds the arm a single request would really run: the sealing
    // pass ON the clock (the forward chain, one full build per block, from the run's input),
    // KEEPING its witnesses and boundary planes, then the fork run on them
    let sealed_on: bool = env_or("HL_D55_SEALED", 0usize) == 1;
    let forked_sealed = |ctx: u8, n: usize, verify: bool| -> (f64, f64, usize) {
        let (st, owners) = statement(ctx);
        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
        // [A15] the sealing pass in the pool the arm (or the environment) names, and its CPU
        let sealer = A15Sealer::now();
        // [A18] A13's window: the sealing pass through `prove_run_with_forks_sealing`, each
        // witness handed over as it is built and the first W forks' before-challenge parts
        // made beside it (no byte changes)
        if ahead_window() > 0 {
            let mem = A18Mem::start();
            let (u0, h0) = (usage_now(), tl_start());
            let t = Instant::now();
            let (mut seal, mut us) = (0.0f64, None);
            let (rc, stats) = prove_run_with_forks_sealing(&fr, &rep, owners, n, |push| {
                let mut pls = Vec::with_capacity(l);
                let mut x = xs[0].clone();
                for k in 0..l {
                    let w = sealer.run(|| build(&x)).expect("the chain was admissible");
                    let out = w.output().unwrap();
                    x = unpad(&sh, &out);
                    if k + 1 < l {
                        pls.push(out);
                    }
                    push(k, w)?;
                }
                seal = t.elapsed().as_secs_f64();
                us = Some(usage_now().since(u0));
                Ok(Chain { witnesses: (0..l).map(|_| None).collect(), planes: pls, tamper: None })
            })
            .expect("the D55 fork run proves (sealing pass on the clock, before-challenge parts beside it)");
            let wall = t.elapsed().as_secs_f64();
            let mem = mem.stop();
            tl_report(&format!("A18 sealing pass with its parts N{n} [{}]", a11_arm_label()), h0, seal, None);
            a18_sealed_report(&name, l, n, &a11_arm_label(), wall, seal, us.expect("the sealing pass ran"), &stats, &sealer.label(), mem);
            if verify {
                verify_run_with_forks(&fr, &rep, &rc, 6).expect("the D55 fork run verifies (sealing pass on the clock, before-challenge parts beside it)");
                eprintln!("D55-AB {name} L{l} forks N{n} SEALED: verified (D55 verifier, 6 threads)");
            }
            return (wall, seal, rc.bytes());
        }
        let (u0, h0) = (usage_now(), tl_start());
        let t = Instant::now();
        let (mut ws, mut pls) = (Vec::with_capacity(l), Vec::with_capacity(l));
        let mut x = xs[0].clone();
        for k in 0..l {
            let w = sealer.run(|| build(&x)).expect("the chain was admissible");
            let out = w.output().unwrap();
            x = unpad(&sh, &out);
            if k + 1 < l {
                pls.push(out);
            }
            ws.push(Some(w));
        }
        let seal = t.elapsed().as_secs_f64();
        let us = usage_now().since(u0);
        tl_report(&format!("A15 sealing pass N{n} [{}]", a11_arm_label()), h0, seal, None);
        let mut src = Chain { witnesses: ws, planes: pls, tamper: None };
        let (rc, stats) = prove_run_with_forks(&fr, &rep, &mut src, owners, n).expect("the D55 fork run proves (sealing pass on the clock)");
        let wall = t.elapsed().as_secs_f64();
        a15_sealed_report(&name, l, n, &a11_arm_label(), wall, seal, us, &stats, &sealer.label());
        if verify {
            verify_run_with_forks(&fr, &rep, &rc, 6).expect("the D55 fork run verifies (sealing pass on the clock)");
            eprintln!("D55-AB {name} L{l} forks N{n} SEALED: verified (D55 verifier, 6 threads)");
        }
        (wall, seal, rc.bytes())
    };
    let mut sealed_table: Vec<(String, Vec<f64>)> = if sealed_on { workers.iter().map(|n| (format!("forks N={n} SEALED"), Vec::new())).collect() } else { Vec::new() };
    // D64 / H124d: `HL_D55_PIPE=R` streams R requests. A sealing thread runs request
    // r + 1's sealing pass (from its input, witnesses kept) while the prover runs request
    // r's fork run; at most one sealed request waits. Returns the total wall, each
    // request's completion time and its latency (from the start of its sealing pass),
    // and the receipts with their contexts, verified by the caller after the clock.
    let pipe: usize = env_or("HL_D55_PIPE", 0usize);
    let piped = |ctx0: u8, n: usize, r: usize| -> (f64, Vec<f64>, Vec<f64>, Vec<(RunStatement, ForkReceipt)>) {
        // [A18] `stsl` (or A13's window, which needs it): each request's statement made
        // on the sealing thread; with a window its sealing pass makes its forks'
        // before-challenge parts beside it (`seal_ahead`); and the stream's footprint
        let (stsl, window) = (a18_stsl(), ahead_window());
        let mem = if stsl { Some(A18Mem::start()) } else { None };
        let t = Instant::now();
        let (tx, rx) = std::sync::mpsc::sync_channel::<(usize, Option<(RunStatement, Endpoints)>, A18Sealed, f64)>(1);
        let (mut done, mut lat, mut rcs) = (Vec::new(), Vec::new(), Vec::new());
        std::thread::scope(|sc| {
            let (xs, build, sh, statement, rep_r) = (&xs, &build, &sh, &statement, &rep);
            // [A15] the arm's label for the sealing thread's lines
            let (name, arm) = (&name, a11_arm_label());
            sc.spawn(move || {
                for q in 0..r {
                    let t_in = t.elapsed().as_secs_f64();
                    // [A15] the sealing pass in the pool in force (beside the forks' own pools)
                    let sealer = A15Sealer::now();
                    // [A18] the statement is kept with its receipt (`statement` draws fresh
                    // endpoint commitments on every call, so a rebuilt one would be another run)
                    let made = if stsl { Some(statement(ctx0.wrapping_add(q as u8))) } else { None };
                    let seal_all = |push: &mut dyn FnMut(usize, Witness) -> Result<(), String>| -> Result<Vec<Vec<i16>>, String> {
                        let mut pls = Vec::with_capacity(l);
                        let mut x = xs[0].clone();
                        for k in 0..l {
                            let w = sealer.run(|| build(&x)).expect("the chain was admissible");
                            let out = w.output().unwrap();
                            x = unpad(sh, &out);
                            if k + 1 < l {
                                pls.push(out);
                            }
                            push(k, w)?;
                        }
                        Ok(pls)
                    };
                    let sealed = match &made {
                        Some((st, _)) if window > 0 => {
                            let fr = ForkRun::new(st, D55OptIn::unreviewed_prototype()).unwrap();
                            let (ahead, pls) = seal_ahead(&fr, rep_r, seal_all).expect("the stream's sealing pass with its before-challenge parts");
                            eprintln!("D55-AB A18 PIPE-SEAL {name} L{l} N{n} [{arm}] request {q}: sealing pass with its parts {:.3} s; {} parts parked, holding {:.2} GB on the host", t.elapsed().as_secs_f64() - t_in, ahead.parked, ahead.host_bytes as f64 / 1e9);
                            A18Sealed::Ahead(ahead, pls)
                        }
                        _ => {
                            let mut ws = Vec::with_capacity(l);
                            let pls = seal_all(&mut |_, w| {
                                ws.push(Some(w));
                                Ok(())
                            })
                            .expect("the stream's sealing pass");
                            A18Sealed::Whole(ws, pls)
                        }
                    };
                    eprintln!("D55-AB A15 PIPE-SEAL {name} L{l} N{n} [{arm}] request {q}: sealing pass {:.3} s in {}", t.elapsed().as_secs_f64() - t_in, sealer.label());
                    if tx.send((q, made, sealed, t_in)).is_err() {
                        break;
                    }
                }
            });
            for _ in 0..r {
                let (q, made, sealed, t_in) = rx.recv().expect("a sealed request");
                // the statement is kept with its receipt: `statement` draws fresh endpoint
                // commitments on every call, so a rebuilt one would be another run
                let (st, owners) = match made {
                    Some(m) => m,
                    None => statement(ctx0.wrapping_add(q as u8)),
                };
                let rc = {
                    let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
                    match sealed {
                        A18Sealed::Whole(ws, pls) => {
                            let mut src = Chain { witnesses: ws, planes: pls, tamper: None };
                            prove_run_with_forks(&fr, &rep, &mut src, owners, n)
                        }
                        A18Sealed::Ahead(ahead, pls) => {
                            let mut src = Chain { witnesses: (0..l).map(|_| None).collect(), planes: pls, tamper: None };
                            prove_run_with_forks_ahead(&fr, &rep, ahead, &mut src, owners, n)
                        }
                    }
                    .expect("the D55 fork run proves (stream)")
                    .0
                };
                let now = t.elapsed().as_secs_f64();
                done.push(now);
                lat.push(now - t_in);
                rcs.push((st, rc));
            }
        });
        let wall = t.elapsed().as_secs_f64();
        if let Some(mem) = mem {
            let (f0, peak, f1) = mem.stop();
            eprintln!("D55-AB A18 PIPE-MEM {name} L{l} N{n} [{}]: {r} requests in {wall:.3} s; footprint start {f0:.1} GiB, peak {peak:.1} GiB, end {f1:.1} GiB", a11_arm_label());
        }
        (wall, done, lat, rcs)
    };
    // [A15] `HL_A15_SEAL_AB=<arms>` (A15's words `sp<t>`, `spauto`, `spg`): the sealing pass
    // ALONE, `HL_A15_SEAL_PASSES` passes (default 3), each arm once per pass (reversed in
    // odd passes with `HL_D55_AB_ALTERNATE=1`): its wall and the process's usage over it.
    // In each arm's first pass, one digest of every plane of every witness of the chain
    // (off the clock), which must be the first arm's. Then `HL_A15_SAMPLE=K`: for each arm
    // of `HL_A15_SAMPLE_ARMS` (default `sp0,spauto`), K sealing passes between two
    // handshakes with an outside sampler (`A15-SAMPLE READY <arm> pid <pid>`, the files
    // `$HL_A15_SAMPLE_DIR/go.<arm>` and `next.<arm>`). `HL_A15_ONLY=1` ends the test there.
    let a15_alone = |check: bool| -> (f64, Usage, String, String) {
        let sealer = A15Sealer::now();
        let u0 = usage_now();
        let t = Instant::now();
        let mut ws: Vec<Witness> = Vec::with_capacity(l);
        let mut x = xs[0].clone();
        for _ in 0..l {
            let w = sealer.run(|| build(&x)).expect("the chain was admissible");
            x = unpad(&sh, &w.output().unwrap());
            ws.push(w);
        }
        let wall = t.elapsed().as_secs_f64();
        let u = usage_now().since(u0);
        assert_eq!(ws[l - 1].output().unwrap(), output, "A15: the chain's last output moved");
        let digest = if check { a15_digest(&ws) } else { String::new() };
        drop(ws);
        (wall, u, sealer.label(), digest)
    };
    let a15_arms: Vec<(String, A15Seal)> = std::env::var("HL_A15_SEAL_AB")
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| (s.to_string(), a15_word(s).unwrap_or_else(|| panic!("HL_A15_SEAL_AB: an unknown arm {s:?}"))))
        .collect();
    if !a15_arms.is_empty() {
        let a15_passes: usize = env_or("HL_A15_SEAL_PASSES", 3usize).max(1);
        let alternate: bool = env_or("HL_D55_AB_ALTERNATE", 0usize) == 1;
        let mut first: Option<(String, String)> = None;
        for p in 0..a15_passes {
            let order: Vec<usize> = if alternate && p % 2 == 1 { (0..a15_arms.len()).rev().collect() } else { (0..a15_arms.len()).collect() };
            for ai in order {
                let (label, s) = &a15_arms[ai];
                a15_apply(Some(*s));
                let (wall, u, pool, digest) = a15_alone(p == 0);
                a15_apply(None);
                let mut same = String::new();
                if p == 0 {
                    match &first {
                        None => first = Some((label.clone(), digest.clone())),
                        Some((l0, d0)) => assert_eq!(&digest, d0, "A15: a plane of the chain's witnesses differs between [{l0}] and [{label}]"),
                    }
                    same = format!("; every plane of every witness: digest {} (equal to the first arm's, [{}])", &digest[..16], first.as_ref().map(|(l0, _)| l0.as_str()).unwrap_or("-"));
                }
                eprintln!(
                    "D55-AB A15 SEALONLY {name} L{l} [{label}] pass {p}: wall {wall:.3} s in {pool}; user {:.2} s + sys {:.2} s = {:.1} cores; csw voluntary {}, involuntary {}; minor faults {}{same}",
                    u.user,
                    u.sys,
                    (u.user + u.sys) / wall,
                    u.nvcsw,
                    u.nivcsw,
                    u.minflt
                );
            }
        }
    }
    let a15_sample: usize = env_or("HL_A15_SAMPLE", 0usize);
    if a15_sample > 0 {
        let dir = PathBuf::from(std::env::var("HL_A15_SAMPLE_DIR").expect("HL_A15_SAMPLE_DIR names the handshake directory"));
        let wait_for = |f: &std::path::Path, secs: u64| {
            let t = Instant::now();
            while !f.exists() {
                assert!(t.elapsed().as_secs() < secs, "A15-SAMPLE: no {} after {secs} s", f.display());
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
        };
        let arms: Vec<String> = std::env::var("HL_A15_SAMPLE_ARMS").unwrap_or_else(|_| "sp0,spauto".into()).split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect();
        for label in &arms {
            a15_apply(Some(a15_word(label).unwrap_or_else(|| panic!("HL_A15_SAMPLE_ARMS: an unknown arm {label:?}"))));
            eprintln!("A15-SAMPLE READY {label} pid {}", std::process::id());
            wait_for(&dir.join(format!("go.{label}")), 600);
            let t = Instant::now();
            for i in 0..a15_sample {
                let (wall, u, pool, _) = a15_alone(false);
                eprintln!("A15-SAMPLE {label} pass {i}: wall {wall:.3} s in {pool}; user {:.2} s + sys {:.2} s; csw voluntary {}, involuntary {}; minor faults {}", u.user, u.sys, u.nvcsw, u.nivcsw, u.minflt);
            }
            eprintln!("A15-SAMPLE DONE {label} after {:.3} s", t.elapsed().as_secs_f64());
            wait_for(&dir.join(format!("next.{label}")), 600);
            a15_apply(None);
        }
    }
    // [A16] `HL_A16_SEAL_AB=<arms>`, each `+`-joined A15 words (`sp<t>`, `spauto`, `spg`) and
    // A16 words ([`a16_word`]: `a16old`, `a16all`, `a16def`, `a16<form>`, `a16x<form>`, `prod`):
    // the sealing pass ALONE, `HL_A16_SEAL_PASSES` passes (default 3), each arm once per pass
    // (reversed in odd passes with `HL_D55_AB_ALTERNATE=1`); in each arm's first pass one
    // digest of every plane of every witness of the chain, which must be the first arm's. Then
    // `HL_A16_SAMPLE=K` over `HL_A16_SAMPLE_ARMS` (A15's handshake, `A16-SAMPLE READY <arm> pid
    // <pid>`, `$HL_A16_SAMPLE_DIR/go.<arm>` and `next.<arm>`). `HL_A16_ONLY=1` ends the test there.
    {
        let arm_of = |s: &str| a16_seal_arm(s).unwrap_or_else(|| panic!("HL_A16_SEAL_AB / HL_A16_SAMPLE_ARMS: an unknown arm {s:?}"));
        let a16_put = |s: &str| {
            let (seal, forms, prod) = arm_of(s);
            a15_apply(seal);
            a16_apply(forms, prod);
            format!("forms {:#04x}, {}", crate::private_block::witness::a16_forms(), if prod { "build_for_block" } else { "build_accuracy" })
        };
        let a16_off = || {
            a15_apply(None);
            a16_apply(None, false);
        };
        let arms: Vec<String> = std::env::var("HL_A16_SEAL_AB").unwrap_or_default().split(',').map(str::trim).filter(|s| !s.is_empty()).map(str::to_string).collect();
        if !arms.is_empty() {
            let passes: usize = env_or("HL_A16_SEAL_PASSES", 3usize).max(1);
            let alternate: bool = env_or("HL_D55_AB_ALTERNATE", 0usize) == 1;
            let mut first: Option<(String, String)> = None;
            for p in 0..passes {
                let order: Vec<usize> = if alternate && p % 2 == 1 { (0..arms.len()).rev().collect() } else { (0..arms.len()).collect() };
                for ai in order {
                    let label = &arms[ai];
                    let what = a16_put(label);
                    let (wall, u, pool, digest) = a15_alone(p == 0);
                    a16_off();
                    let mut same = String::new();
                    if p == 0 {
                        match &first {
                            None => first = Some((label.clone(), digest.clone())),
                            Some((l0, d0)) => assert_eq!(&digest, d0, "A16: a plane of the chain's witnesses differs between [{l0}] and [{label}]"),
                        }
                        same = format!("; every plane of every witness: digest {} (equal to the first arm's, [{}])", &digest[..16], first.as_ref().map(|(l0, _)| l0.as_str()).unwrap_or("-"));
                    }
                    eprintln!(
                        "D55-AB A16 SEALONLY {name} L{l} [{label}] pass {p}: wall {wall:.3} s in {pool}; user {:.2} s + sys {:.2} s = {:.1} cores; csw voluntary {}, involuntary {}; minor faults {}; {what}{same}",
                        u.user,
                        u.sys,
                        (u.user + u.sys) / wall,
                        u.nvcsw,
                        u.nivcsw,
                        u.minflt
                    );
                }
            }
        }
        let k: usize = env_or("HL_A16_SAMPLE", 0usize);
        if k > 0 {
            let dir = PathBuf::from(std::env::var("HL_A16_SAMPLE_DIR").expect("HL_A16_SAMPLE_DIR names the handshake directory"));
            let wait_for = |f: &std::path::Path, secs: u64| {
                let t = Instant::now();
                while !f.exists() {
                    assert!(t.elapsed().as_secs() < secs, "A16-SAMPLE: no {} after {secs} s", f.display());
                    std::thread::sleep(std::time::Duration::from_millis(20));
                }
            };
            let sample_arms: Vec<String> = std::env::var("HL_A16_SAMPLE_ARMS").unwrap_or_else(|_| "spauto+a16old,spauto+a16def".into()).split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect();
            for (si, label) in sample_arms.iter().enumerate() {
                let what = a16_put(label);
                eprintln!("A16-SAMPLE READY s{si} [{label}] pid {}", std::process::id());
                wait_for(&dir.join(format!("go.s{si}")), 600);
                let t = Instant::now();
                for i in 0..k {
                    let (wall, u, pool, _) = a15_alone(false);
                    eprintln!("A16-SAMPLE s{si} [{label}] pass {i}: wall {wall:.3} s in {pool}; {what}; user {:.2} s + sys {:.2} s; csw voluntary {}, involuntary {}; minor faults {}", u.user, u.sys, u.nvcsw, u.nivcsw, u.minflt);
                }
                eprintln!("A16-SAMPLE DONE s{si} [{label}] after {:.3} s", t.elapsed().as_secs_f64());
                wait_for(&dir.join(format!("next.s{si}")), 600);
                a16_off();
            }
        }
        if env_or("HL_A16_ONLY", 0usize) == 1 {
            eprintln!("D55-AB A16: HL_A16_ONLY=1, the test ends after the sealing passes");
            return;
        }
    }
    if env_or("HL_A15_ONLY", 0usize) == 1 {
        eprintln!("D55-AB A15: HL_A15_ONLY=1, the test ends after the sealing passes");
        return;
    }
    let (cold, _) = serial(1, false);
    eprintln!("D55-AB {name} L{l} serial cold (kernel compiles): wall {cold:.3} s = {:.2} proved tok/s", tok(cold));
    let mut table: Vec<(String, Vec<f64>)> = std::iter::once(("serial (D12a)".to_string(), Vec::new())).chain(workers.iter().map(|n| (format!("forks N={n}"), Vec::new()))).collect();
    let mut ctx = 2u8;
    // D60: every wall with the order of its pass (`true`: the forks ran first)
    let mut by_order: Vec<(bool, usize, f64)> = Vec::new();
    for p in 0..passes {
        let forks_first = match order.as_str() {
            "forks-first" => true,
            "both" => p % 2 == 1,
            _ => false,
        };
        for phase in if forks_first { [1, 0] } else { [0, 1] } {
            if phase == 0 {
                let (wall, bytes) = serial(ctx, p == 0);
                ctx += 1;
                eprintln!("D55-AB {name} L{l} T{} serial pass {p} ({}): wall {wall:.3} s = {:.2} proved tok/s; receipt {bytes} B", sh.tokens, if forks_first { "forks first" } else { "serial first" }, tok(wall));
                table[0].1.push(wall);
                by_order.push((forks_first, 0, wall));
                continue;
            }
            for (i, &n) in workers.iter().enumerate() {
                let (wall, bytes, st) = forked(ctx, n, p == 0);
                ctx += 1;
                let mut core = st.fork_core_s.clone();
                core.sort_by(|a, b| a.partial_cmp(b).unwrap());
                eprintln!(
                    "D55-AB {name} L{l} T{} forks N{n} pass {p} ({}): wall {wall:.3} s = {:.2} proved tok/s; {} workers; preflight {:.3} s, commit {:.3} s, forks {:.3} s, join {:.3} s; fork prove_core min {:.3} median {:.3} max {:.3} s; receipt {bytes} B",
                    sh.tokens,
                    if forks_first { "forks first" } else { "serial first" },
                    tok(wall),
                    st.workers,
                    st.preflight_s,
                    st.commit_s,
                    st.forks_s,
                    st.join_s,
                    core[0],
                    core[core.len() / 2],
                    core[core.len() - 1]
                );
                table[i + 1].1.push(wall);
                by_order.push((forks_first, i + 1, wall));
            }
            for (j, &(b, a)) in jit.iter().enumerate() {
                for (i, &n) in workers.iter().enumerate() {
                    let (wall, bytes, st) = forked_jit(ctx, n, b, a, p == 0);
                    ctx += 1;
                    eprintln!(
                        "D55-AB {name} L{l} T{} forks N{n} JIT {b}:{a} pass {p}: wall {wall:.3} s = {:.2} proved tok/s WITH every witness built on the clock; preflight {:.3} s, commit {:.3} s, forks {:.3} s, join {:.3} s; receipt {bytes} B",
                        sh.tokens,
                        tok(wall),
                        st.preflight_s,
                        st.commit_s,
                        st.forks_s,
                        st.join_s
                    );
                    jit_table[j * workers.len() + i].1.push(wall);
                }
            }
            if sealed_on {
                for (i, &n) in workers.iter().enumerate() {
                    let (wall, seal, bytes) = forked_sealed(ctx, n, p == 0);
                    ctx += 1;
                    eprintln!("D55-AB {name} L{l} T{} forks N{n} SEALED pass {p}: wall {wall:.3} s = {:.2} proved tok/s FROM THE RUN'S INPUT (sealing pass {seal:.3} s on the clock, its witnesses kept); receipt {bytes} B", sh.tokens, tok(wall));
                    sealed_table[i].1.push(wall);
                }
            }
        }
    }
    // A7: `HL_D55_GPU_AB=shared+spin,thread+spin,thread+block,...` (see [`GpuArm`]):
    // after the warm passes, the fork arm at every worker count once per GPU policy
    // per pass (`HL_D55_AB_PASSES`, default `HL_D55_PASSES`), interleaved, in this
    // process (the first pass verified); the process's own policy is restored after
    let gpu_ab: Vec<GpuArm> = std::env::var("HL_D55_GPU_AB").unwrap_or_default().split(',').filter(|s| !s.trim().is_empty()).map(|s| gpu_arm(s).unwrap_or_else(|| panic!("HL_D55_GPU_AB: an unknown arm {s:?}"))).collect();
    let ab_passes: usize = env_or("HL_D55_AB_PASSES", passes).max(1);
    // and per arm and pass, `HL_D55_AB_SEALED=1`: one request from its input; and
    // `HL_D55_AB_PIPE=R`: a stream of R requests, every receipt verified after its clock
    let ab_sealed: bool = env_or("HL_D55_AB_SEALED", 0usize) == 1;
    let ab_pipe: usize = env_or("HL_D55_AB_PIPE", 0usize);
    #[allow(unused_mut)]
    let mut queue_table: Vec<(String, Vec<f64>)> = Vec::new();
    #[allow(unused_mut)]
    let mut ab_sealed_table: Vec<(String, Vec<f64>)> = Vec::new();
    #[allow(unused_mut)]
    let mut ab_pipe_table: Vec<(String, Vec<(f64, f64)>)> = Vec::new();
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    if !gpu_ab.is_empty() {
        let _hf_lock = crate::zk::host_fast_test_lock();
        let own_q = crate::gpu::metal_set_queues_for_test(false);
        let own_w = crate::gpu::metal_set_wait_for_test(None);
        crate::gpu::metal_set_queues_for_test(own_q);
        crate::gpu::metal_set_wait_for_test(own_w);
        // A8: the process's store fold form, restored after
        let own_form = crate::gpu::metal_set_a8_fold_for_test(None);
        crate::gpu::metal_set_a8_fold_for_test(own_form);
        queue_table = gpu_ab.iter().flat_map(|a| workers.iter().map(move |n| (format!("forks N={n} {}", a.label), Vec::new()))).collect();
        ab_sealed_table = gpu_ab.iter().flat_map(|a| workers.iter().map(move |n| (format!("forks N={n} SEALED {}", a.label), Vec::new()))).collect();
        ab_pipe_table = gpu_ab.iter().flat_map(|a| workers.iter().map(move |n| (format!("PIPE {ab_pipe} N={n} {}", a.label), Vec::new()))).collect();
        // A11: `HL_D55_AB_ALTERNATE=1` runs the arms in reverse order in every odd
        // pass, so one process gives paired changes in both arm orders (the second
        // arm of a pass ran about 4.5% faster whichever it was, A7)
        let alternate: bool = env_or("HL_D55_AB_ALTERNATE", 0usize) == 1;
        for p in 0..ab_passes {
            let order: Vec<usize> = if alternate && p % 2 == 1 { (0..gpu_ab.len()).rev().collect() } else { (0..gpu_ab.len()).collect() };
            for ai in order {
                let a = &gpu_ab[ai];
                crate::gpu::metal_set_queues_for_test(a.per_thread.unwrap_or(own_q));
                crate::gpu::metal_set_wait_for_test(a.wait);
                crate::gpu::metal_set_device_fold_for_test(Some(a.devfold));
                crate::private_block::argument::set_device_tables_for_test(a.device_tables);
                crate::gpu::metal_set_a8_fold_for_test(match a.a8_form {
                    Some(0) => Some(crate::gpu::MetalA8Form::M11),
                    Some(1) => Some(crate::gpu::MetalA8Form::Sparse),
                    Some(_) => Some(crate::gpu::MetalA8Form::Small),
                    None => own_form,
                });
                a11_set_arm(&a.label);
                // [A14]
                a14_apply(&a.a14);
                // [A15]
                a15_apply(a.seal);
                // [A17]
                a17_apply(a.a17);
                // [A16]
                a16_apply(a.a16, a.prod);
                // [A18]
                a18_apply(&a.a18);
                if a.fork_pool == Some(usize::MAX) {
                    set_fork_pool_auto_for_test();
                } else {
                    set_fork_pool_for_test(a.fork_pool);
                }
                for (i, &n) in workers.iter().enumerate() {
                    // A11: the phase clock in every fork of this arm's proof-only call
                    // (the workers inherit this thread's switch, D55 review F5)
                    crate::private_block::timing::force(if a.phases { Some(true) } else { None });
                    let (wall, bytes, st) = forked(ctx, n, p == 0);
                    crate::private_block::timing::force(None);
                    ctx = ctx.wrapping_add(1);
                    eprintln!(
                        "D55-AB GPU-AB {name} L{l} T{} forks N{n} [{}] pass {p}: wall {wall:.3} s = {:.2} proved tok/s; preflight {:.3} s, commit {:.3} s, forks {:.3} s, join {:.3} s; receipt {bytes} B",
                        sh.tokens,
                        a.label,
                        tok(wall),
                        st.preflight_s,
                        st.commit_s,
                        st.forks_s,
                        st.join_s
                    );
                    queue_table[ai * workers.len() + i].1.push(wall);
                }
                if ab_sealed {
                    for (i, &n) in workers.iter().enumerate() {
                        let (wall, seal, bytes) = forked_sealed(ctx, n, p == 0);
                        ctx = ctx.wrapping_add(1);
                        eprintln!("D55-AB GPU-AB {name} L{l} T{} forks N{n} [{}] SEALED pass {p}: wall {wall:.3} s = {:.2} proved tok/s FROM THE RUN'S INPUT (sealing pass {seal:.3} s on the clock); receipt {bytes} B", sh.tokens, a.label, tok(wall));
                        ab_sealed_table[ai * workers.len() + i].1.push(wall);
                    }
                }
                if ab_pipe > 0 {
                    for (i, &n) in workers.iter().enumerate() {
                        let (wall, done, lat, rcs) = piped(ctx, n, ab_pipe);
                        ctx = ctx.wrapping_add(ab_pipe as u8);
                        let amortized = (ab_pipe * sh.tokens) as f64 / wall;
                        let steady = if ab_pipe > 1 { ((ab_pipe - 1) * sh.tokens) as f64 / (done[ab_pipe - 1] - done[0]) } else { f64::NAN };
                        for (st, rc) in &rcs {
                            let fr = ForkRun::new(st, D55OptIn::unreviewed_prototype()).unwrap();
                            verify_run_with_forks(&fr, &rep, rc, 6).expect("a streamed request's receipt verifies (GPU-policy A/B)");
                        }
                        eprintln!(
                            "D55-AB GPU-AB PIPE {name} L{l} T{} forks N{n} [{}] pass {p}: {ab_pipe} requests in {wall:.3} s; amortized {amortized:.2} proved tok/s; steady state {steady:.2} tok/s (completions {}); per-request latency {}; all {ab_pipe} receipts verified after the clock",
                            sh.tokens,
                            a.label,
                            done.iter().map(|d| format!("{d:.2}")).collect::<Vec<_>>().join(", "),
                            lat.iter().map(|d| format!("{d:.2}")).collect::<Vec<_>>().join(", ")
                        );
                        ab_pipe_table[ai * workers.len() + i].1.push((steady, amortized));
                    }
                }
            }
        }
        crate::gpu::metal_set_queues_for_test(own_q);
        crate::gpu::metal_set_wait_for_test(own_w);
        crate::gpu::metal_set_device_fold_for_test(None);
        crate::private_block::argument::set_device_tables_for_test(None);
        crate::gpu::metal_set_a8_fold_for_test(own_form);
        // [A14]
        a14_apply(&A14Arm::default());
        // [A15]
        a15_apply(None);
        // [A17]
        a17_apply((None, None));
        // [A16]
        a16_apply(None, false);
        // [A18]
        a18_apply(&A18Arm::default());
        a11_set_arm("");
        set_fork_pool_for_test(None);
    }
    #[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
    let _ = (&gpu_ab, ab_passes, ab_sealed, ab_pipe);
    // A11: `HL_A11_SAMPLE=K`: at each worker count, K proof-only fork calls back to
    // back, on witness sets built before the first, between two handshakes with an
    // outside sampler (`/usr/bin/sample`): the harness prints `A11-SAMPLE READY
    // N<n> pid <pid>`, waits for the file `$HL_A11_SAMPLE_DIR/go.N<n>`, runs the K
    // calls, prints `A11-SAMPLE DONE N<n>` and waits for `next.N<n>`. These calls are
    // not verified (every other arm verifies its first pass); their receipts are
    // dropped after the window.
    let sample_k: usize = env_or("HL_A11_SAMPLE", 0usize);
    if sample_k > 0 {
        let dir = PathBuf::from(std::env::var("HL_A11_SAMPLE_DIR").expect("HL_A11_SAMPLE_DIR names the handshake directory"));
        let wait_for = |f: &std::path::Path, secs: u64| {
            let t = Instant::now();
            while !f.exists() {
                assert!(t.elapsed().as_secs() < secs, "A11-SAMPLE: no {} after {secs} s", f.display());
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
        };
        for &n in &workers {
            let mut sets = Vec::with_capacity(sample_k);
            for _ in 0..sample_k {
                let src = witnesses();
                let (st, owners) = statement(ctx);
                ctx = ctx.wrapping_add(1);
                sets.push((src, st, owners));
            }
            eprintln!("A11-SAMPLE READY N{n} pid {}", std::process::id());
            wait_for(&dir.join(format!("go.N{n}")), 600);
            let t = Instant::now();
            let mut keep = Vec::with_capacity(sample_k);
            for (i, (mut src, st, owners)) in sets.into_iter().enumerate() {
                let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
                let u0 = usage_now();
                let t1 = Instant::now();
                let (rc, stats) = prove_run_with_forks(&fr, &rep, &mut src, owners, n).expect("the D55 fork run proves (A11 sampling window)");
                let wall = t1.elapsed().as_secs_f64();
                a11_report(&name, l, n, "sample", wall, usage_now().since(u0), &stats);
                eprintln!("A11-SAMPLE N{n} call {i}: started {:.3} s into the window, wall {wall:.3} s, forks {:.3} s", t.elapsed().as_secs_f64() - wall, stats.forks_s);
                keep.push(rc);
            }
            eprintln!("A11-SAMPLE DONE N{n} after {:.3} s", t.elapsed().as_secs_f64());
            wait_for(&dir.join(format!("next.N{n}")), 600);
            drop(keep);
        }
    }
    // D64 / H124d: the stream, once, after the warm passes
    if pipe > 0 {
        for &n in &workers {
            let (wall, done, lat, rcs) = piped(ctx, n, pipe);
            ctx = ctx.wrapping_add(pipe as u8);
            let amortized = (pipe * sh.tokens) as f64 / wall;
            let steady = if pipe > 1 { ((pipe - 1) * sh.tokens) as f64 / (done[pipe - 1] - done[0]) } else { f64::NAN };
            eprintln!(
                "D55-AB PIPE {name} L{l} T{} forks N{n}: {pipe} requests in {wall:.3} s; amortized {amortized:.2} proved tok/s (all witness work on the clock); steady state {steady:.2} tok/s (completions {}); per-request latency {}",
                sh.tokens,
                done.iter().map(|d| format!("{d:.2}")).collect::<Vec<_>>().join(", "),
                lat.iter().map(|d| format!("{d:.2}")).collect::<Vec<_>>().join(", ")
            );
            let tv = Instant::now();
            for (st, rc) in &rcs {
                let fr = ForkRun::new(st, D55OptIn::unreviewed_prototype()).unwrap();
                verify_run_with_forks(&fr, &rep, rc, 6).expect("a streamed request's receipt verifies");
            }
            eprintln!("D55-AB PIPE {name} L{l} forks N{n}: all {pipe} receipts verified after the clock in {:.1} s", tv.elapsed().as_secs_f64());
        }
    }
    // D60: the same table split by order
    for ff in [false, true] {
        for (i, (arm, _)) in table.iter().enumerate() {
            let walls: Vec<f64> = by_order.iter().filter(|(f, a, _)| *f == ff && *a == i).map(|(_, _, w)| *w).collect();
            if walls.is_empty() {
                continue;
            }
            let best = walls.iter().cloned().fold(f64::INFINITY, f64::min);
            let mean = walls.iter().sum::<f64>() / walls.len() as f64;
            eprintln!("D55-AB ORDER {} | {arm:<14} | {} passes | best {best:.3} s = {:.2} tok/s | mean {mean:.3} s = {:.2} tok/s", if ff { "forks-first " } else { "serial-first" }, walls.len(), tok(best), tok(mean));
        }
    }
    eprintln!("D55-AB {name} L{l}: the fork run's profile {}", { let (st, _o) = statement(250); ForkRun::new(&st, D55OptIn::unreviewed_prototype()).map(|f| format!("{} (registered: {})", f.profile(), f.is_registered())).unwrap_or_else(|e| e) });
    let base = table[0].1.iter().cloned().fold(f64::INFINITY, f64::min);
    eprintln!("D55-AB SUMMARY {name} L{l} T{} ({passes} warm passes; best and mean wall; proved tokens/s per request = T / wall):", sh.tokens);
    for (arm, walls) in &table {
        let best = walls.iter().cloned().fold(f64::INFINITY, f64::min);
        let mean = walls.iter().sum::<f64>() / walls.len() as f64;
        eprintln!("D55-AB SUMMARY | {arm:<14} | best {best:.3} s = {:.2} tok/s | mean {mean:.3} s = {:.2} tok/s | {:.2}x serial (best)", tok(best), tok(mean), base / best);
    }
    for (arm, walls) in sealed_table.iter().filter(|(_, w)| !w.is_empty()) {
        let best = walls.iter().cloned().fold(f64::INFINITY, f64::min);
        let mean = walls.iter().sum::<f64>() / walls.len() as f64;
        eprintln!("D55-AB SUMMARY | {arm:<14} | one request end to end from its input, measured | best {best:.3} s = {:.2} tok/s | mean {mean:.3} s = {:.2} tok/s", tok(best), tok(mean));
    }
    for (arm, walls) in queue_table.iter().filter(|(_, w)| !w.is_empty()) {
        let best = walls.iter().cloned().fold(f64::INFINITY, f64::min);
        let mean = walls.iter().sum::<f64>() / walls.len() as f64;
        eprintln!("D55-AB SUMMARY | {arm:<14} | A7 GPU-policy A/B, interleaved, {} passes | best {best:.3} s = {:.2} tok/s | mean {mean:.3} s = {:.2} tok/s", walls.len(), tok(best), tok(mean));
    }
    for (arm, walls) in ab_sealed_table.iter().filter(|(_, w)| !w.is_empty()) {
        let best = walls.iter().cloned().fold(f64::INFINITY, f64::min);
        let mean = walls.iter().sum::<f64>() / walls.len() as f64;
        eprintln!("D55-AB SUMMARY | {arm:<14} | A7 GPU-policy A/B, one request from its input, interleaved, {} passes | best {best:.3} s = {:.2} tok/s | mean {mean:.3} s = {:.2} tok/s", walls.len(), tok(best), tok(mean));
    }
    for (arm, v) in ab_pipe_table.iter().filter(|(_, v)| !v.is_empty()) {
        let k = v.len() as f64;
        let (steady, amortized) = (v.iter().map(|x| x.0).sum::<f64>() / k, v.iter().map(|x| x.1).sum::<f64>() / k);
        let best = v.iter().map(|x| x.0).fold(0.0f64, f64::max);
        eprintln!("D55-AB SUMMARY | {arm:<14} | A7 GPU-policy A/B, stream, interleaved, {} passes | steady state mean {steady:.2} tok/s (best {best:.2}) | amortized mean {amortized:.2} tok/s", v.len());
    }
    for (arm, walls) in jit_table.iter().filter(|(_, w)| !w.is_empty()) {
        let best = walls.iter().cloned().fold(f64::INFINITY, f64::min);
        let mean = walls.iter().sum::<f64>() / walls.len() as f64;
        eprintln!(
            "D55-AB SUMMARY | {arm:<14} | witness on the clock | best {best:.3} s = {:.2} tok/s | mean {mean:.3} s = {:.2} tok/s | with the sealing pass ({seal_s:.3} s) one request end to end {:.3} s = {:.2} tok/s",
            tok(best),
            tok(mean),
            best + seal_s,
            tok(best + seal_s)
        );
    }
    #[cfg(feature = "gpu-metal")]
    {
        let (compile, rounds) = crate::gpu::metal_sumcheck_stats();
        eprintln!("D55-AB device evidence: HL_GPU={:?}, Metal kernel compile {compile:.3} s, device sumcheck rounds {rounds:.3} s", std::env::var("HL_GPU").ok());
    }
    // A4: how many witness weight products ran on the device, and where their time went
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    {
        let (n, in_place, s) = crate::gpu::witness_product_stats();
        let phases: Vec<String> = crate::gpu::WITNESS_PRODUCT_PHASES.iter().zip(s).map(|(p, s)| format!("{p} {s:.3} s")).collect();
        eprintln!(
            "D55-AB A4 witness products on the device: {n}, {in_place} written in place (HL_GPU_WITNESS={:?}, route {:?}); summed {}",
            std::env::var("HL_GPU_WITNESS").ok(),
            std::env::var("HL_GPU_WITNESS_ROUTE").ok(),
            phases.join(", ")
        );
    }
    eprintln!("D55-AB {name} L{l}: total {:.1} s", t0.elapsed().as_secs_f64());
}

// ---- [A18] the forks' host work, and A13's before-challenge parts on the new base (efficiency plan A18) ----
//
// The harness's arm words (joinable with every other word) and the byte tests of
// A13's port. `protocol.rs`'s two forms: `tabinv0` / `tabinv1` (the table helpers
// inverted again, or read from the inverse tables already made), `registry0` /
// `registry1` (`define` re-checks its block's registry per slot, or the
// preflight's record stands in); `a18old` / `a18new` both off / on (`a18def`, the
// default, is `a18new`). A13's window
// (`run_fork.rs`, `HL_D55_AHEAD`): `noahead` / `ahead<W>`, `aw<k>` side workers,
// `ap<t>` threads each, `qos<q>`; and `stsl`: a stream's statements made on its
// sealing thread (forced by any window; the harness before A18 made them on the
// prover thread), so a window can be compared at an equal statement placement.

/// **[A18]** one arm's A18 words (see the block comment above)
#[derive(Clone, Copy, Debug, Default)]
struct A18Arm {
    tabinv: Option<bool>,
    registry: Option<bool>,
    ahead: [Option<usize>; 4],
    stsl: bool,
}

/// [A18] one `+`-joined word of an arm, if it is A18's. `a18old`: both forms
/// off (the code before A18); `a18new` and `a18def` (the default): both on. (The
/// stage-3 / stage-5 words `pubtab*` and `tabpar*` were for two forms measured and
/// removed; the results' README, section 4.)
fn a18_word(a: &mut A18Arm, w: &str) -> bool {
    let all = |a: &mut A18Arm, t: bool, r: bool| {
        a.tabinv = Some(t);
        a.registry = Some(r);
    };
    match w {
        "tabinv0" => a.tabinv = Some(false),
        "tabinv1" => a.tabinv = Some(true),
        "registry0" => a.registry = Some(false),
        "registry1" => a.registry = Some(true),
        "a18old" => all(a, false, false),
        "a18new" | "a18def" => all(a, true, true),
        "noahead" => a.ahead[0] = Some(0),
        "stsl" => a.stsl = true,
        _ => {
            for (p, i) in [("ahead", 0usize), ("aw", 1), ("ap", 2), ("qos", 3)] {
                if let Some(v) = w.strip_prefix(p).and_then(|t| t.parse::<usize>().ok()) {
                    a.ahead[i] = Some(v);
                    return true;
                }
            }
            return false;
        }
    }
    true
}

/// [A18] `stsl` in force (the stream's sealing thread reads it)
static A18_STSL: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// [A18] put an arm's words in force for the whole process; `A18Arm::default()`
/// restores the environment's
#[cfg_attr(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))), allow(dead_code))]
fn a18_apply(a: &A18Arm) {
    crate::private_block::protocol::set_a18_for_test(a.tabinv, a.registry);
    set_ahead_for_test(a.ahead[0], a.ahead[1], a.ahead[2]);
    set_ahead_qos_for_test(a.ahead[3]);
    A18_STSL.store(a.stsl, std::sync::atomic::Ordering::Relaxed);
}

/// [A18] whether a stream's statements are made on its sealing thread
fn a18_stsl() -> bool {
    A18_STSL.load(std::sync::atomic::Ordering::Relaxed) || ahead_window() > 0
}

/// [A18] (A13's) this process's physical footprint in GiB (macOS
/// `proc_pid_rusage`, `ri_phys_footprint`, which counts Metal's shared buffers;
/// NaN elsewhere)
fn a18_footprint_gib() -> f64 {
    #[cfg(target_os = "macos")]
    {
        extern "C" {
            fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut u64) -> i32;
            fn getpid() -> i32;
        }
        // RUSAGE_INFO_V2: a 16-byte uuid, then u64 fields; ri_phys_footprint is the 8th
        let mut b = [0u64; 64];
        // SAFETY: fills at most sizeof(rusage_info_v2) = 152 bytes of the 512-byte buffer
        if unsafe { proc_pid_rusage(getpid(), 2, b.as_mut_ptr()) } == 0 {
            return b[9] as f64 / (1u64 << 30) as f64;
        }
    }
    f64::NAN
}

/// [A18] (A13's) the footprint at the start of a call, its peak (sampled every
/// 10 ms on a side thread) and at the end
struct A18Mem {
    f0: f64,
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    h: std::thread::JoinHandle<f64>,
}

impl A18Mem {
    fn start() -> A18Mem {
        let f0 = a18_footprint_gib();
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let s = stop.clone();
        let h = std::thread::spawn(move || {
            let mut peak = f0;
            while !s.load(std::sync::atomic::Ordering::Relaxed) {
                peak = peak.max(a18_footprint_gib());
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            peak
        });
        A18Mem { f0, stop, h }
    }
    fn stop(self) -> (f64, f64, f64) {
        self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
        let f1 = a18_footprint_gib();
        let peak = self.h.join().unwrap_or(f64::NAN).max(f1);
        (self.f0, peak, f1)
    }
}

/// [A18] one request from its input with A13's window: A13's SEALED line (with
/// the forks parked, the parts taken back whole, the feeder's wait and the
/// footprint; `a13/seal_pairs.py`) and A15's (`a15/seal_pairs.py`)
#[allow(clippy::too_many_arguments)]
fn a18_sealed_report(name: &str, l: usize, n: usize, arm: &str, wall: f64, seal: f64, u: Usage, st: &ForkStats, pool: &str, mem: (f64, f64, f64)) {
    let cpu = u.user + u.sys;
    let mean = |v: &[f64]| if v.is_empty() { f64::NAN } else { v.iter().sum::<f64>() / v.len() as f64 };
    let parked: Vec<f64> = st.fork_before_s.iter().filter(|(_, p)| *p).map(|(s, _)| *s).collect();
    let inline: Vec<f64> = st.fork_before_s.iter().filter(|(_, p)| !*p).map(|(s, _)| *s).collect();
    eprintln!(
        "D55-AB A13 SEALED {name} L{l} N{n} [{arm}]: wall {wall:.3} s; sealing pass {seal:.3} s ({:.1} cores busy, {cpu:.1} CPU-s); prove call {:.3} s: preflight {:.3}, commit {:.3}, forks {:.3}, join {:.3} s; {}/{l} forks parked ({} queued parts taken back whole), feeder waited {:.3} s; before-challenge parts: parked mean {:.1} ms (sum {:.2} s), in a fork mean {:.1} ms (sum {:.2} s); footprint start {:.1} GiB, peak {:.1} GiB, end {:.1} GiB",
        cpu / seal.max(1e-9),
        st.total_s,
        st.preflight_s,
        st.commit_s,
        st.forks_s,
        st.join_s,
        st.ahead_parked,
        st.ahead_taken_back,
        st.ahead_wait_s,
        1e3 * mean(&parked),
        parked.iter().sum::<f64>(),
        1e3 * mean(&inline),
        inline.iter().sum::<f64>(),
        mem.0,
        mem.1,
        mem.2
    );
    eprintln!(
        "D55-AB A15 SEALED {name} L{l} N{n} [{arm}]: sealing pass {seal:.3} s in {pool}: user {:.2} s + sys {:.2} s = {:.1} cores; csw voluntary {}, involuntary {}; minor faults {}",
        u.user,
        u.sys,
        cpu / seal.max(1e-9),
        u.nvcsw,
        u.nivcsw,
        u.minflt
    );
}

/// [A18] a stream's sealed request: its witnesses whole, or its forks'
/// before-challenge parts made beside the sealing pass (`seal_ahead`)
enum A18Sealed {
    Whole(Vec<Option<Witness>>, Vec<Vec<i16>>),
    Ahead(ForkAhead, Vec<Vec<i16>>),
}

// ---- [A18] the byte tests of A13's port: a parked fork is the same fork, byte for byte ----
//
// A D55 receipt cannot be made twice: its generators are the operating system's
// and its endpoint owners are consumed (and have no `Clone`, by design). So the
// tests hold the randomness fixed with `run_fork.rs`'s test-only seeded
// generators ([`SeededForks`]: the commit phase's and every fork's replaced,
// right after construction, by [`a18_seeded`]) and compare what CAN be compared
// on one statement (A13's `run_fork_a13_tests.rs`, ported onto A14-A17):
// * **all forks, directly** ([`a18_check_direct`]): on one statement, one
//   commit phase and the preflight's records, every fork `k` proved whole
//   against the same fork with its before-challenge part made first on other
//   threads in rayon pools of 1, 2 and 6, PARKED, moved and finished in reverse
//   block order on yet other threads: the fork frame, the end state and the
//   joined claims, byte for byte;
// * **the real paths** ([`a18_check_paths`]): `prove_run_with_forks` (no
//   window), `prove_run_with_forks_sealing` and `seal_ahead` (on another thread,
//   as a stream's sealing thread runs it) then `prove_run_with_forks_ahead`, at
//   several windows, fork-worker counts, side-worker counts and side pools. Each
//   receipt verifies, its head is the replayed commit phase's, its forks parked
//   are the window's, and each interior fork equals that fork recomputed the
//   OTHER way.
// Both at the W16R2 rung, under the A17 and A18 forms in force (the defaults):
// on the CPU in the suite, and on the Metal device (ignored; run alone by name).

const A18_SEED: u64 = 20261105;

/// the seeded generator these tests install in place of generator `k`
/// (`usize::MAX`: the commit phase's)
fn a18_seeded(seed: u64, k: usize) -> ZkRng {
    let mut d = b"a13 byte test: the seeded generator of fork ".to_vec();
    d.extend_from_slice(&(k as u64).to_le_bytes());
    ZkRng::new(seed, &d)
}

/// the D55 harness's fixture at a W16R2 profile: ONE public synthetic block at
/// every layer and the honest chain from M10's admissible input
struct A18Fix {
    sh: crate::private_block::shape::Shape,
    blk: BlockPublic,
    xs: Vec<Vec<i16>>,
    planes: Vec<Vec<i16>>,
    input: Vec<i16>,
    output: Vec<i16>,
    model: TrainedModelStatement,
    run_profile: &'static str,
    l: usize,
}

impl A18Fix {
    fn new(profile: &str, l: usize) -> A18Fix {
        use crate::private_block::shape;
        let original = crate::private_block::range16_tests::built(profile);
        let (sh, data, public, ff) = crate::private_block::range16_tests::case(original, 3);
        let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
        let build = |x: &[i16]| witness::build_accuracy(&sh, &public, &ff, &data, x);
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
        let run_profile = crate::private_block::w16_privacy_gate_tests::W16_TEST_RUN_PROFILES.iter().find(|(_, b)| *b == sh.profile).map(|(r, _)| *r).expect("a W16R2 test-only run identity");
        let mut prov = Provenance::recipe("A18 byte test fixture (public synthetic)", 1.0, [3; 32], [4; 32]);
        prov.rope_theta = shape::trained_rope_theta(sh.profile).expect("the profile's pinned RoPE base");
        prov.rope_scaling = shape::trained_rope_scaling(sh.profile).expect("the profile's pinned RoPE transform");
        let source = ModelSource { kind: SourceKind::PublicSyntheticRecipe, repo: "synthetic/a18".into(), revision: "a18".into(), weights_sha256: [0; 32], config_sha256: [0; 32], checkpoint_parameters: 0, checkpoint_layers: l as u32 };
        let r0 = LayerRecord::of_block(0, &blk, vec![]);
        let records: Vec<LayerRecord> = (0..l)
            .map(|i| {
                let mut r = r0.clone();
                r.index = i as u32;
                r
            })
            .collect();
        let model = TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(&sh, run_profile, source, IntegerCalibration::as_the_code_proves(&sh, &prov), records).unwrap();
        A18Fix { sh, blk, xs, planes, input, output, model, run_profile, l }
    }

    fn witness(&self, k: usize) -> Witness {
        let data = self.blk.accuracy().expect("an accuracy block");
        witness::build_accuracy(&self.sh, self.blk.attention(), self.blk.feed_forward(), data, &self.xs[k]).expect("the chain was admissible")
    }

    /// a fresh statement (its endpoint commitments drawn anew) and its owners
    fn statement(&self, ctx: u8) -> (RunStatement, Endpoints) {
        let c = [ctx; 32];
        let (expected, owners) = prepare_endpoints(IoSpec::new_shaped(&self.sh, c, 0, 0).unwrap(), &self.input, &self.output).unwrap();
        let st = RunStatement::new_bound_from_digests(RunShape::new(self.sh.clone(), self.l, self.run_profile).unwrap(), c, expected, vec![self.blk.digest(); self.l], &vec![(0, 0); self.l], &self.model).unwrap();
        (st, owners)
    }

    /// every boundary plane only (every witness handed over)
    fn planes_only(&self) -> Chain {
        Chain { witnesses: (0..self.l).map(|_| None).collect(), planes: self.planes.clone(), tamper: None }
    }

    /// every witness and boundary plane, kept whole
    fn whole(&self) -> Chain {
        Chain { witnesses: (0..self.l).map(|k| Some(self.witness(k))).collect(), planes: self.planes.clone(), tamper: None }
    }
}

/// the commit phase replayed with the seeded commit generator: the boundary
/// owners, their roots, the binding and the head those make
fn a18_commit_phase(fr: &ForkRun, fix: &A18Fix, ntt: &NttTables) -> (Vec<PreparedBoundary>, Vec<Digest>, Digest, Vec<u8>) {
    let st = fr.st;
    let l = st.rs.l;
    let tag = st.rs.sh.hash_tag();
    let mut rng0 = seeded_generator(usize::MAX).expect("a SeededForks guard is live");
    let bounds: Vec<PreparedBoundary> = (0..l - 1).map(|k| boundary::prepare(&st.boundary_spec(k).unwrap(), &words(&fix.planes[k]), ntt, &mut rng0, &tag).unwrap()).collect();
    let roots: Vec<Digest> = bounds.iter().map(|p| p.root()).collect();
    let mut tr = fr.transcript().unwrap();
    let binding = tr.state();
    absorb_commit(&mut tr, st, &roots, None).unwrap();
    let head = fw::encode_head(&binding, l, &roots, &position_tag(&tr)).unwrap();
    (bounds, roots, binding, head)
}

fn a18_whole_out(d: Done) -> ForkOut {
    match d {
        Done::Out(o) => o,
        Done::Parked(_) => panic!("a fork parked after the commit phase"),
    }
}

fn a18_parked_of(d: Done) -> Box<Parked> {
    match d {
        Done::Parked(p) => p,
        Done::Out(_) => panic!("a fork finished before the commit phase"),
    }
}

fn a18_pool(t: usize) -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new().num_threads(t).build().expect("a rayon pool")
}

/// the same fork, compared: its frame, its end state and its joined claims
fn a18_same(what: &str, a: &ForkOut, b: &ForkOut) {
    assert_eq!(a.k, b.k, "{what}: two forks compared");
    assert!(a.bytes == b.bytes, "{what}: fork {}'s frames differ ({} B against {} B)", a.k, a.bytes.len(), b.bytes.len());
    assert_eq!(a.end, b.end, "{what}: fork {}'s end states differ", a.k);
    assert_eq!([claim_bytes(&a.claims[0]), claim_bytes(&a.claims[1])], [claim_bytes(&b.claims[0]), claim_bytes(&b.claims[1])], "{what}: fork {}'s joined claims differ", a.k);
}

/// **All forks, directly**: on one statement, one commit phase and the
/// preflight's records, each fork whole against the same fork parked (its part
/// made on another thread in a pool of `parts` threads, all of them at once)
/// and finished in reverse block order on other threads in a pool of `finish`.
/// Returns a summary line.
fn a18_check_direct(fix: &A18Fix) -> String {
    let _seeded = SeededForks::on(A18_SEED, a18_seeded);
    let hooks = ForkHooks::capture();
    let (st, owners) = fix.statement(7);
    let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
    let l = st.rs.l;
    let [ein, eout] = protocol::check_endpoints(&st.rs.sh, &st.expected, owners).unwrap();
    let ntt = NttTables::new(st.rs.ntt_log());
    let (bounds, roots, binding, _) = a18_commit_phase(&fr, fix, &ntt);
    let in_data: Vec<&[Fp]> = (0..l).map(|k| if k == 0 { &ein.data[..] } else { bounds[k - 1].data() }).collect();
    let out_data: Vec<&[Fp]> = (0..l).map(|k| if k + 1 == l { &eout.data[..] } else { bounds[k].data() }).collect();
    let blocks = RepeatBlock::new(&fix.blk, l);
    let checked = preflight(&st, &blocks, true).expect("the preflight passes");
    let late = ForkCtx { stages: Stages::Run(&fr), blocks: &blocks, ntt: &ntt, cheat: Cheat::default(), late: Some(ForkLate { fr: &fr, checked: &checked, roots: &roots, joint: None, in_data, out_data, binding }) };
    let early = ForkCtx { stages: Stages::Run(&fr), blocks: &blocks, ntt: &ntt, cheat: Cheat::default(), late: None };
    let whole: Vec<ForkOut> = (0..l).map(|k| a18_whole_out(late.prove_one(k, protocol::SealedWitness::unsealed(fix.witness(k))).unwrap())).collect();
    let mut sizes = Vec::new();
    for (parts, finish) in [(1usize, 1usize), (2, 3), (6, 2)] {
        let (pp, pf) = (a18_pool(parts), a18_pool(finish));
        let parked: Vec<Box<Parked>> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..l)
                .map(|k| {
                    let (early, pp) = (&early, &pp);
                    s.spawn(move || {
                        let _h = hooks.install();
                        pp.install(|| {
                            let _h = hooks.install();
                            early.prove_one(k, protocol::SealedWitness::unsealed(fix.witness(k)))
                        })
                    })
                })
                .collect();
            hs.into_iter().map(|h| a18_parked_of(h.join().expect("a part's thread").expect("a fork's before-challenge part"))).collect()
        });
        assert!(parked.iter().enumerate().all(|(k, p)| p.k == k && p.sealing), "the parts are not each block's, parked");
        let mut outs: Vec<ForkOut> = std::thread::scope(|s| {
            let hs: Vec<_> = parked
                .into_iter()
                .rev()
                .map(|p| {
                    let (late, pf) = (&late, &pf);
                    s.spawn(move || {
                        let _h = hooks.install();
                        pf.install(|| {
                            let _h = hooks.install();
                            late.finish_one(*p)
                        })
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().expect("a finishing thread").expect("a parked fork's rest")).collect()
        });
        outs.sort_by_key(|o| o.k);
        for (a, b) in whole.iter().zip(&outs) {
            a18_same(&format!("parts in a pool of {parts}, finished in a pool of {finish}"), a, b);
        }
        sizes.push(format!("{parts}/{finish}"));
    }
    format!("{} L{l}: all {l} forks parked (parts / finish pools {}) equal the whole forks byte for byte ({} B of fork frames)", fix.sh.name, sizes.join(", "), whole.iter().map(|o| o.bytes.len()).sum::<usize>())
}

/// the interior forks of `rc` (both IO commitments boundaries) recomputed the
/// other way on its own statement's replayed commit phase: whole if
/// `parked_in_rc`, else parked on another thread and finished here
fn a18_recompute_interior(fr: &ForkRun, fix: &A18Fix, rc: &ForkReceipt, parked_in_rc: bool, hooks: ForkHooks) {
    let l = fr.st.rs.l;
    let ntt = NttTables::new(fr.st.rs.ntt_log());
    let (bounds, roots, binding, head) = a18_commit_phase(fr, fix, &ntt);
    assert!(head == rc.head, "the replayed commit phase is not the receipt's head");
    let none: &[Fp] = &[];
    let in_data: Vec<&[Fp]> = (0..l).map(|k| if k == 0 { none } else { bounds[k - 1].data() }).collect();
    let out_data: Vec<&[Fp]> = (0..l).map(|k| if k + 1 == l { none } else { bounds[k].data() }).collect();
    let blocks = RepeatBlock::new(&fix.blk, l);
    let checked = preflight(fr.st, &blocks, true).expect("the preflight passes");
    let late = ForkCtx { stages: Stages::Run(fr), blocks: &blocks, ntt: &ntt, cheat: Cheat::default(), late: Some(ForkLate { fr: fr, checked: &checked, roots: &roots, joint: None, in_data, out_data, binding }) };
    let early = ForkCtx { stages: Stages::Run(fr), blocks: &blocks, ntt: &ntt, cheat: Cheat::default(), late: None };
    let p3 = a18_pool(3);
    for k in 1..l - 1 {
        let o = if parked_in_rc {
            a18_whole_out(late.prove_one(k, protocol::SealedWitness::unsealed(fix.witness(k))).unwrap())
        } else {
            let p = std::thread::scope(|s| {
                let (early, p3) = (&early, &p3);
                s.spawn(move || {
                    let _h = hooks.install();
                    p3.install(|| {
                        let _h = hooks.install();
                        early.prove_one(k, protocol::SealedWitness::unsealed(fix.witness(k)))
                    })
                })
                .join()
                .expect("a part's thread")
            });
            late.finish_one(*a18_parked_of(p.unwrap())).unwrap()
        };
        assert!(o.bytes == rc.forks[k], "fork {k} of a receipt made {} is not that fork made {}", if parked_in_rc { "with parts" } else { "whole" }, if parked_in_rc { "whole" } else { "parked" });
    }
}

/// **The real paths**, at `n` fork workers, each window and each
/// `(side workers, side pool threads)`. Returns the summary lines.
fn a18_check_paths(fix: &A18Fix, ns: &[usize], windows: &[usize], sides: &[(usize, usize)]) -> Vec<String> {
    // [A19] the window's switches are the process's: one test at a time sets them
    let _knobs = a19_knobs();
    let _seeded = SeededForks::on(A18_SEED, a18_seeded);
    let hooks = ForkHooks::capture();
    let l = fix.l;
    let blocks = RepeatBlock::new(&fix.blk, l);
    let mut ctx = 40u8;
    let mut lines = Vec::new();
    let mut prove = |path: &str, n: usize, window: usize, side: (usize, usize)| -> (usize, usize) {
        set_ahead_for_test(Some(window), Some(side.0), Some(side.1));
        ctx = ctx.wrapping_add(1);
        let (st, owners) = fix.statement(ctx);
        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
        let (rc, stats) = match path {
            "whole" => prove_run_with_forks(&fr, &blocks, &mut fix.whole(), owners, n),
            "sealing" => prove_run_with_forks_sealing(&fr, &blocks, owners, n, |push| {
                for k in 0..l {
                    push(k, fix.witness(k))?;
                }
                Ok(fix.planes_only())
            }),
            _ => {
                // a stream's: the sealing pass and its parts on another thread
                let ahead = std::thread::scope(|s| {
                    let (fr, blocks) = (&fr, &blocks);
                    s.spawn(move || {
                        let _h = hooks.install();
                        seal_ahead(fr, blocks, |push| {
                            for k in 0..l {
                                push(k, fix.witness(k))?;
                            }
                            Ok(())
                        })
                    })
                    .join()
                    .expect("the sealing thread")
                })
                .expect("the sealing pass with its parts")
                .0;
                prove_run_with_forks_ahead(&fr, &blocks, ahead, &mut fix.planes_only(), owners, n)
            }
        }
        .unwrap_or_else(|e| panic!("{path} N{n} window {window}: the fork run proves: {e}"));
        set_ahead_for_test(None, None, None);
        verify_run_with_forks(&fr, &blocks, &rc, 2).unwrap_or_else(|e| panic!("{path} N{n} window {window}: the receipt verifies: {e}"));
        let want = if path == "whole" { 0 } else { window.min(l) };
        // one request's form hands a part not yet started when the forks run back
        // to its fork whole; a stream's (`seal_ahead`) makes every part first
        let handed = if path == "sealing" { stats.ahead_parked + stats.ahead_taken_back } else { stats.ahead_parked };
        assert_eq!(handed, want, "{path} N{n} window {window}: forks parked (and parts taken back whole)");
        assert!(path == "sealing" || stats.ahead_taken_back == 0, "{path}: a part was taken back");
        assert_eq!(stats.generators, l + 1, "{path}: L + 1 generators");
        assert!(stats.fork_hooks.iter().all(|h| h.seeded == Some(A18_SEED)), "{path}: a fork did not hold the seeded switch");
        a18_recompute_interior(&fr, fix, &rc, stats.ahead_parked > 0, hooks);
        (rc.bytes(), stats.ahead_parked)
    };
    for &n in ns {
        let (bytes, _) = prove("whole", n, 0, (1, 0));
        lines.push(format!("{} L{l} N{n} whole: {bytes} B, verified; its interior forks parked equal it", fix.sh.name));
        for &w in windows {
            for &side in sides {
                for path in ["sealing", "seal_ahead"] {
                    let (b, parked) = prove(path, n, w, side);
                    assert_eq!(b, bytes, "{path}: the receipt's size moved");
                    lines.push(format!("{} L{l} N{n} {path} window {w} side {side:?}: {parked} parked, {b} B, verified; its interior forks whole equal it", fix.sh.name));
                }
            }
        }
    }
    lines
}

/// **[A18] A13's parked forks equal whole forks, byte for byte, at the W16R2
/// rung, on the CPU** (in the suite): A13's byte test on the A14-A17 base, every
/// fork beside the preflight's record
#[test]
fn a18_parked_forks_equal_whole_forks_byte_for_byte_at_the_w16r2_rung() {
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4);
    eprintln!("A18-BYTES {}", a18_check_direct(&fix));
    for line in a18_check_paths(&fix, &[1, 3], &[1, 4, 9], &[(1, 0), (2, 3)]) {
        eprintln!("A18-BYTES {line}");
    }
}

/// **[A18] the same on the Metal device** (`A`'s commitment made by a side
/// worker on the device, finished by a fork worker), and under the A18 forms
/// off and on: toggles `HL_GPU` in-process, so it is ignored and run alone by
/// name
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A18: toggles HL_GPU and the A18 forms in-process; run alone by name on a Mac"]
fn a18_parked_forks_equal_whole_forks_byte_for_byte_at_the_w16r2_rung_on_the_device() {
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4);
    std::env::set_var("HL_GPU", "1");
    let before = crate::gpu::metal_sumcheck_stats().1;
    let mut lines = Vec::new();
    for (label, on) in [("a18old", false), ("a18new", true)] {
        crate::private_block::protocol::set_a18_for_test(Some(on), Some(on));
        lines.push(format!("[{label}] {}", a18_check_direct(&fix)));
        lines.extend(a18_check_paths(&fix, &[1, 3, 6], &[2, 4], &[(1, 0), (2, 3), (3, 6)]).into_iter().map(|s| format!("[{label}] {s}")));
    }
    crate::private_block::protocol::set_a18_for_test(None, None);
    let ran = crate::gpu::metal_sumcheck_stats().1 - before;
    std::env::remove_var("HL_GPU");
    for line in lines {
        eprintln!("A18-BYTES (Metal) {line}");
    }
    assert!(ran > 0.0, "no sumcheck round ran on the device");
}

// ---- end of [A18] ----

// ---- [A19] production's window: A13's parts from a plan, and production's D55 path ----
//
// (`results/zk60_effplan_20261105/a19/README.md`.) A19 makes A13's window usable from
// production's D55 path (`trained_block::d55_seal_and_prove`, `stack-prove
// --d55-workers`): the parts are made from a [`ForkPlan`] (the run shape's, before the
// statement exists) and the sealing pass's own blocks ([`SealedBlocks`]). The tests:
// * **the planned path, at the W16R2 rung** (CPU in the suite, Metal ignored): with the
//   seeded generators, through `prove_run_with_forks_planned` at several windows and
//   fork-worker counts, the statement made only after the sealing pass (production's
//   order): every receipt verifies, the parts handed over are the window's, the head is
//   the replayed commit phase's and every interior fork equals that fork proved whole;
// * **the controls**: a chain refused partway through the sealing pass returns the
//   pass's own refusal, never reaches the continuation and drops every part it made; a
//   plan under another profile or with another stage's IO rows is refused by the check;
//   a part finished against another blocks object, or against an equal copy of its
//   block, is refused; a part's layout with its IO rows swapped is not its stage's;
// * **production's path itself** (CPU in the suite, Metal ignored): `stack-prove
//   --d55-workers` on a 4-layer R13 export (the registered D55 profile), the window off
//   and on and the blocks shared and reloaded: each receipt verifies in a fresh
//   verifier, the parts parked are the window's, every interior fork equals that fork
//   proved whole on the run's own statement, and a chain refused at layer 1 is refused
//   with the same string at every window, creates nothing and drops its parts;
// * **the A/B** (`a19_production_d55_ab`, ignored): production's `d55_seal_and_prove` on
//   the D55 harness's synthetic W16R2 8B T128 stack, arms in-process, both orders.

/// [A19] the window's switches (`set_ahead_for_test`) and the blocks' switch
/// (`set_a19_share_for_test`) are the whole process's, so the suite's tests that SET
/// them take this lock, one at a time (a test that only reads them is unaffected:
/// the window moves no byte)
fn a19_knobs() -> std::sync::MutexGuard<'static, ()> {
    static KNOBS: Mutex<()> = Mutex::new(());
    KNOBS.lock().unwrap_or_else(|e| e.into_inner())
}

/// [A19] the commit phase replayed with the seeded commit generator over `planes`
/// (A18's `a18_commit_phase`, for any chain)
fn a19_commit_phase(fr: &ForkRun, planes: &[Vec<i16>], ntt: &NttTables) -> (Vec<PreparedBoundary>, Vec<Digest>, Digest, Vec<u8>) {
    let st = fr.st;
    let l = st.rs.l;
    let tag = st.rs.sh.hash_tag();
    let mut rng0 = seeded_generator(usize::MAX).expect("a SeededForks guard is live");
    let bounds: Vec<PreparedBoundary> = (0..l - 1).map(|k| boundary::prepare(&st.boundary_spec(k).unwrap(), &words(&planes[k]), ntt, &mut rng0, &tag).unwrap()).collect();
    let roots: Vec<Digest> = bounds.iter().map(|p| p.root()).collect();
    let mut tr = fr.transcript().unwrap();
    let binding = tr.state();
    absorb_commit(&mut tr, st, &roots, None).unwrap();
    let head = fw::encode_head(&binding, l, &roots, &position_tag(&tr)).unwrap();
    (bounds, roots, binding, head)
}

/// [A19] `rc`'s head against the replayed commit phase, and each interior fork of
/// `rc` against that fork proved WHOLE (at once, at the fork run's own stage) with
/// `witness(k)` and `blocks` on the receipt's own statement. Returns how many forks
/// were compared.
fn a19_interior_forks_whole(fr: &ForkRun, blocks: &dyn ForkBlocks, planes: &[Vec<i16>], witness: &dyn Fn(usize) -> Witness, rc: &ForkReceipt) -> usize {
    let l = fr.st.rs.l;
    let ntt = NttTables::new(fr.st.rs.ntt_log());
    let (bounds, roots, binding, head) = a19_commit_phase(fr, planes, &ntt);
    assert!(head == rc.head, "the replayed commit phase is not the receipt's head");
    let none: &[Fp] = &[];
    let in_data: Vec<&[Fp]> = (0..l).map(|k| if k == 0 { none } else { bounds[k - 1].data() }).collect();
    let out_data: Vec<&[Fp]> = (0..l).map(|k| if k + 1 == l { none } else { bounds[k].data() }).collect();
    let checked = preflight(fr.st, blocks, true).expect("the preflight passes");
    let late = ForkCtx { stages: Stages::Run(fr), blocks, ntt: &ntt, cheat: Cheat::default(), late: Some(ForkLate { fr, checked: &checked, roots: &roots, joint: None, in_data, out_data, binding }) };
    for k in 1..l - 1 {
        let o = a18_whole_out(late.prove_one(k, protocol::SealedWitness::unsealed(witness(k))).unwrap());
        assert!(o.bytes == rc.forks[k], "fork {k} of the receipt is not that fork proved whole");
    }
    l.saturating_sub(2)
}

/// [A19] the shape the sealing pass builds a W16R2 rung witness at (production's:
/// the layer record's `shape_at`)
fn a19_stage_shape(fix: &A18Fix) -> crate::private_block::shape::Shape {
    LayerRecord::of_block(0, &fix.blk, vec![]).shape_at(&fix.sh).expect("the rung block's stage shape")
}

/// **[A19] the planned path**, at `n` fork workers and each window (2 side workers of
/// 2 threads): the sealing pass puts each block and hands each witness over; the
/// statement and the fork run are made in the continuation, as production makes them.
fn a19_check_planned(fix: &A18Fix, ns: &[usize], windows: &[usize]) -> Vec<String> {
    let _knobs = a19_knobs();
    let _seeded = SeededForks::on(A18_SEED, a18_seeded);
    let l = fix.l;
    let ssh = a19_stage_shape(fix);
    let mut ctx = 90u8;
    let mut lines = Vec::new();
    for &n in ns {
        for &w in windows {
            set_ahead_for_test(Some(w), Some(2), Some(2));
            ctx = ctx.wrapping_add(1);
            let c = ctx;
            let rs = RunShape::new(fix.sh.clone(), l, fix.run_profile).unwrap();
            let plan = ForkPlan::for_run(&rs, [c; 32], &D55OptIn::unreviewed_prototype()).expect("the plan");
            let blocks = SealedBlocks::new(l);
            let (bytes, stats, handed, compared) = prove_run_with_forks_planned(
                Some(&plan),
                &blocks,
                |push| {
                    let mut kept: Vec<Option<Witness>> = Vec::with_capacity(l);
                    for k in 0..l {
                        blocks.put(k, fix.blk.clone())?;
                        kept.push(push(k, fix.witness(k), &ssh)?);
                    }
                    Ok(kept)
                },
                |kept, planned| {
                    let (st, owners) = fix.statement(c);
                    let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype())?;
                    planned.check(&fr)?;
                    let mut src = Chain { witnesses: kept, planes: fix.planes.clone(), tamper: None };
                    let (rc, stats) = planned.prove(&fr, &blocks, &mut src, owners, n)?;
                    verify_run_with_forks(&fr, &blocks, &rc, 2)?;
                    let compared = a19_interior_forks_whole(&fr, &blocks, &fix.planes, &|k| fix.witness(k), &rc);
                    Ok((rc.bytes(), stats, planned.handed(), compared))
                },
            )
            .unwrap_or_else(|e| panic!("planned N{n} window {w}: {e}"));
            set_ahead_for_test(None, None, None);
            let want = w.min(l);
            assert_eq!(handed, want, "planned N{n} window {w}: witnesses handed to the window");
            assert_eq!(stats.ahead_parked + stats.ahead_taken_back, want, "planned N{n} window {w}: forks parked (and parts taken back whole)");
            assert_eq!(stats.generators, l + 1, "planned: L + 1 generators");
            assert!(stats.fork_hooks.iter().all(|h| h.seeded == Some(A18_SEED)), "planned: a fork did not hold the seeded switch");
            lines.push(format!("{} L{l} N{n} planned window {w}: {} parked, {} taken back whole, {bytes} B, verified; head = the replayed commit phase; {compared} interior forks = those forks proved whole", fix.sh.name, stats.ahead_parked, stats.ahead_taken_back));
        }
    }
    lines
}

/// [A19] blocks that hand out `a`'s objects until `flip` is set, then `b`'s (an
/// equal copy): a part made against one object, its fork finished against another
struct A19Turncoat<'b> {
    a: &'b SealedBlocks,
    b: &'b SealedBlocks,
    flip: std::sync::atomic::AtomicBool,
}

impl ForkBlocks for A19Turncoat<'_> {
    fn count(&self) -> usize {
        self.a.count()
    }
    fn get(&self, k: usize) -> Result<&BlockPublic, String> {
        if self.flip.load(Ordering::SeqCst) {
            self.b.get(k)
        } else {
            self.a.get(k)
        }
    }
}

/// **[A19] the controls of the planned path** (see the block comment)
fn a19_controls(fix: &A18Fix) -> Vec<String> {
    static COUNT: A19Count = A19Count { made: AtomicUsize::new(0), live: AtomicUsize::new(0) };
    let _knobs = a19_knobs();
    let _seeded = SeededForks::on(A18_SEED, a18_seeded);
    let _counting = A19Counting::on(&COUNT);
    let l = fix.l;
    let ssh = a19_stage_shape(fix);
    let rs = RunShape::new(fix.sh.clone(), l, fix.run_profile).unwrap();
    let plan = || ForkPlan::for_run(&rs, [120; 32], &D55OptIn::unreviewed_prototype()).unwrap();
    let mut lines = Vec::new();
    set_ahead_for_test(Some(l), Some(2), Some(2));
    // (1) a chain refused partway through the sealing pass: two witnesses handed
    // over and both parts made, then the pass refuses
    {
        let blocks = SealedBlocks::new(l);
        let mut reached = false;
        let refusal = "layer 2: the sealing pass refuses this chain (the A19 control)";
        let e = prove_run_with_forks_planned(
            Some(&plan()),
            &blocks,
            |push| -> Result<(), String> {
                for k in 0..2 {
                    blocks.put(k, fix.blk.clone())?;
                    assert!(push(k, fix.witness(k), &ssh)?.is_none(), "a witness inside the window came back");
                }
                let t = Instant::now();
                while COUNT.made.load(Ordering::SeqCst) < 2 && t.elapsed().as_secs() < 120 {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(refusal.to_string())
            },
            |_, _| -> Result<(), String> {
                reached = true;
                Ok(())
            },
        )
        .expect_err("a refused sealing pass returned Ok");
        assert_eq!(e, refusal, "the refusal is not the sealing pass's own");
        assert!(!reached, "the continuation ran after a refused sealing pass");
        assert_eq!(COUNT.made.load(Ordering::SeqCst), 2, "the two parts were not made");
        assert_eq!(COUNT.live.load(Ordering::SeqCst), 0, "A REFUSED CHAIN KEPT A PART ALIVE");
        lines.push(format!("a chain refused partway through the sealing pass: its refusal returned as is, the continuation never ran, {} parts made and 0 alive", COUNT.made.load(Ordering::SeqCst)));
    }
    let (st, _owners) = fix.statement(121);
    let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
    // (2) a plan that is not the fork run's, refused by the check before anything
    // (stage 1's rows: at stage 0 both reserved pairs sit at the data rows, the
    // external endpoint's and boundary 0's site 0, so a swap there moves nothing)
    let other_profile = plan().with_profile_for_test("d55-commit-fork-join-runs/opt-in-prototype-unregistered/test-only/v1/another");
    assert_eq!(plan().io_rows[0][0], plan().io_rows[0][1], "stage 0's two reserved pairs");
    assert_ne!(plan().io_rows[1][0], plan().io_rows[1][1], "stage 1's two reserved pairs");
    for (what, bad, want) in [("another profile", other_profile, "(its profile)"), ("stage 1's IO rows swapped", plan().with_rows_swapped_for_test(1), "(stage 1's IO rows)")] {
        let blocks = SealedBlocks::new(l);
        let e = prove_run_with_forks_planned(
            Some(&bad),
            &blocks,
            |push| {
                for k in 0..l {
                    blocks.put(k, fix.blk.clone())?;
                    push(k, fix.witness(k), &ssh)?;
                }
                Ok(())
            },
            |_, planned| planned.check(&fr),
        )
        .expect_err("a plan that is not the fork run's passed the check");
        assert!(e.contains("the fork plan made before the run statement is not this fork run's") && e.contains(want), "{what}: {e}");
        lines.push(format!("a plan with {what}: REFUSED by the check: {e}"));
    }
    // (3) parts finished against another blocks object, and against an equal copy
    // of their block behind the same object
    {
        let (a, b) = (SealedBlocks::new(l), SealedBlocks::new(l));
        let e = prove_run_with_forks_planned(
            Some(&plan()),
            &a,
            |push| {
                let mut kept = Vec::new();
                for k in 0..l {
                    a.put(k, fix.blk.clone())?;
                    b.put(k, fix.blk.clone())?;
                    kept.push(push(k, fix.witness(k), &ssh)?);
                }
                Ok(kept)
            },
            |kept, planned| {
                let (st, owners) = fix.statement(122);
                let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype())?;
                planned.prove(&fr, &b, &mut Chain { witnesses: kept, planes: fix.planes.clone(), tamper: None }, owners, 2).map(|_| ())
            },
        )
        .expect_err("parts made against one blocks object were finished against another");
        assert!(e.contains("the before-challenge parts were made against another blocks object"), "{e}");
        lines.push(format!("parts finished against another blocks object: REFUSED: {e}"));
        let (a, b) = (SealedBlocks::new(l), SealedBlocks::new(l));
        let turncoat = A19Turncoat { a: &a, b: &b, flip: std::sync::atomic::AtomicBool::new(false) };
        let e = prove_run_with_forks_planned(
            Some(&plan()),
            &turncoat,
            |push| {
                let mut kept = Vec::new();
                for k in 0..l {
                    a.put(k, fix.blk.clone())?;
                    b.put(k, fix.blk.clone())?;
                    kept.push(push(k, fix.witness(k), &ssh)?);
                }
                Ok(kept)
            },
            |kept, planned| {
                let (st, owners) = fix.statement(123);
                let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype())?;
                // every part made (against `a`'s objects) before the forks see `b`'s
                let t = Instant::now();
                while planned.parked().0 < l && t.elapsed().as_secs() < 120 {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                turncoat.flip.store(true, Ordering::SeqCst);
                planned.prove(&fr, &turncoat, &mut Chain { witnesses: kept, planes: fix.planes.clone(), tamper: None }, owners, 2).map(|_| ())
            },
        )
        .expect_err("a part finished against an equal copy of its block");
        assert!(e.contains("the before-challenge state was made for another block"), "{e}");
        lines.push(format!("a part finished against an equal copy of its block (the same blocks object): REFUSED by the part: {e}"));
    }
    // (4) a part's layout with its IO rows swapped is not its stage's
    {
        let k = 1;
        let ssh = st.stage_shape(k).unwrap();
        let lay = st.stage_layout(k).unwrap();
        let swapped = crate::private_block::layout::Layout::for_shape(&ssh).unwrap().with_io_mask_rows([lay.io_mask_row(true), lay.io_mask_row(false)]);
        fr.is_the_stage(k, &ssh, &lay).expect("the stage's own layout");
        let e = fr.is_the_stage(k, &ssh, &swapped).expect_err("a layout with its IO rows swapped was the stage's");
        lines.push(format!("a part whose layout has its IO rows swapped: REFUSED at its finish: {e}"));
    }
    set_ahead_for_test(None, None, None);
    lines
}

/// **[A19] the planned path and its controls at the W16R2 rung, on the CPU** (in the suite)
#[test]
fn a19_planned_parts_equal_whole_forks_and_every_control_refuses_at_the_w16r2_rung() {
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4);
    for line in a19_check_planned(&fix, &[1, 3], &[0, 1, 2, 4, 9]) {
        eprintln!("A19-BYTES {line}");
    }
    for line in a19_controls(&fix) {
        eprintln!("A19-CONTROL {line}");
    }
}

/// **[A19] the same on the Metal device** (the parts' `A` committed on the device by a
/// side worker, finished by a fork worker): toggles `HL_GPU` in-process, so it is
/// ignored and run alone by name
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A19: toggles HL_GPU in-process; run alone by name on a Mac"]
fn a19_planned_parts_equal_whole_forks_and_every_control_refuses_at_the_w16r2_rung_on_the_device() {
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4);
    std::env::set_var("HL_GPU", "1");
    let before = crate::gpu::metal_sumcheck_stats().1;
    let mut lines = a19_check_planned(&fix, &[1, 3, 6], &[0, 2, 4]);
    lines.extend(a19_controls(&fix));
    let ran = crate::gpu::metal_sumcheck_stats().1 - before;
    std::env::remove_var("HL_GPU");
    for line in lines {
        eprintln!("A19-BYTES (Metal) {line}");
    }
    assert!(ran > 0.0, "no sumcheck round ran on the device");
}

/// **[A19] production's D55 path** (`stack-prove --d55-workers`, the registered D55
/// profile of a 4-layer R13 export written from the fixture), each arm `(window,
/// fork workers, blocks shared)`, with the seeded generators: the receipt verifies in
/// a fresh verifier, the parts parked are the window's, its head is the replayed
/// commit phase's and every interior fork equals that fork proved whole on the run's
/// own statement; then a chain whose layer-1 output is off by one word is refused at
/// every window with window 0's string, creates nothing and drops its parts.
fn a19_check_production(tag: &str, arms: &[(usize, usize, bool)]) -> Vec<String> {
    use crate::private_block::trained_block::{a19_proved_hook_for_tests, set_a19_share_for_test, stack_prove_inner_for_tests, trained_stack_prove_command, trained_stack_verify_command, D55_TEST_RECEIPT_FLAG};
    use crate::private_block::trained_block_tests::verifier_copy;
    let _knobs = a19_knobs();
    let root = scratch(&format!("a19-{tag}"));
    let ex_dir = root.join("export");
    let l = write_r13_multi_layer_export(&ex_dir, 4, true, None);
    assert!(l >= 3, "the R13 export holds {l} layers; the interior-fork comparison needs 3 or more");
    let vc = verifier_copy(&ex_dir);
    let s = |v: &[&str]| -> Vec<String> { v.iter().map(|x| x.to_string()).collect() };
    let (exd, vcd) = (ex_dir.display().to_string(), vc.display().to_string());
    let mut lines = Vec::new();
    let _seeded = SeededForks::on(A18_SEED, a18_seeded);
    for (i, &(window, n, share)) in arms.iter().enumerate() {
        set_ahead_for_test(Some(window), Some(2), Some(2));
        set_a19_share_for_test(Some(share));
        let count: &'static A19Count = Box::leak(Box::default());
        let _counting = A19Counting::on(count);
        let seen: std::rc::Rc<std::cell::RefCell<Option<(usize, usize, usize, usize)>>> = Default::default();
        let (seen2, exd2) = (seen.clone(), ex_dir.clone());
        a19_proved_hook_for_tests(Some(Box::new(move |fr: &ForkRun<'_>, blocks: &dyn ForkBlocks, rc: &ForkReceipt, fs: &ForkStats| {
            // the run's witnesses, rebuilt from the export's own sequence at the
            // fork run's stage shapes against the blocks it proved with
            let ex = TrainedExport::load(&exd2).unwrap();
            let sh = &fr.st.rs.sh;
            let (mut x, _) = ex.load_seq(sh, "public", 0).unwrap();
            let (mut ws, mut planes) = (Vec::new(), Vec::new());
            for k in 0..fr.st.rs.l {
                let w = witness::build_for_block(&fr.st.stage_shape(k).unwrap(), blocks.get(k).unwrap(), &x).unwrap();
                let out = w.output().unwrap();
                x = unpad(sh, &out);
                if k + 1 < fr.st.rs.l {
                    planes.push(out);
                }
                ws.push(w);
            }
            let compared = a19_interior_forks_whole(fr, blocks, &planes, &|k| ws[k].clone(), rc);
            assert!(fs.fork_hooks.iter().all(|h| h.seeded == Some(A18_SEED)), "a fork did not hold the seeded switch");
            *seen2.borrow_mut() = Some((fs.ahead_parked, fs.ahead_taken_back, fs.generators, compared));
        })));
        let out = root.join(format!("run-{i}"));
        let od = out.display().to_string();
        let ns = n.to_string();
        let rc = trained_stack_prove_command(&s(&["--export", &exd, "--seq", "public", "--out", &od, "--d55-workers", &ns, D55_TEST_RECEIPT_FLAG]));
        a19_proved_hook_for_tests(None);
        set_ahead_for_test(None, None, None);
        set_a19_share_for_test(None);
        assert_eq!(rc, 0, "window {window} N{n} shared {share}: stack-prove --d55-workers failed");
        let (parked, taken_back, generators, compared) = seen.borrow().expect("the proved hook ran");
        let want = if share { window.min(l) } else { 0 };
        assert_eq!(parked + taken_back, want, "window {window} N{n} shared {share}: forks parked (and parts taken back whole)");
        assert_eq!(generators, l + 1);
        assert_eq!(count.live.load(Ordering::SeqCst), 0, "a part outlived its run");
        let stmt = std::fs::read_to_string(root.join(format!("run-{i}.unverified-statement")).join("statement.json")).unwrap();
        let id = stmt.split("\"trained_statement_identity\": \"").nth(1).unwrap().split('"').next().unwrap().to_string();
        assert_eq!(trained_stack_verify_command(&s(&["--export", &vcd, "--artifact", &od, "--expect-statement", &id, "--d55-workers", &ns])), 0, "window {window} N{n} shared {share}: the fresh verifier refused the receipt");
        lines.push(format!("stack-prove --d55-workers {n}, window {window}, blocks {}: {parked} parked, {taken_back} taken back whole ({} parts made); verified by a fresh stack-verify; head = the replayed commit phase; {compared} interior forks = those forks proved whole", if share { "shared" } else { "reloaded" }, count.made.load(Ordering::SeqCst)));
    }
    // the refused chain: layer 1's reference output off by one word
    let bad = root.join("export-bad");
    write_r13_multi_layer_export(&bad, l, false, Some(1));
    let bd = bad.display().to_string();
    let mut refusal: Option<String> = None;
    for (j, window) in [0usize, 1, l].into_iter().enumerate() {
        set_ahead_for_test(Some(window), Some(2), Some(2));
        let count: &'static A19Count = Box::leak(Box::default());
        let _counting = A19Counting::on(count);
        let out = root.join(format!("run-bad-{j}"));
        let e = stack_prove_inner_for_tests(&s(&["--export", &bd, "--seq", "public", "--out", &out.display().to_string(), "--d55-workers", "2", D55_TEST_RECEIPT_FLAG])).expect_err("A CHAIN WHOSE LAYER-1 PARITY FAILS WAS PROVED");
        set_ahead_for_test(None, None, None);
        assert!(e.contains("before the run header; ruling H-1"), "window {window}: not the sealing pass's refusal: {e}");
        match &refusal {
            None => refusal = Some(e.clone()),
            Some(r) => assert_eq!(&e, r, "window {window}: the refusal is not window 0's"),
        }
        assert!(!out.exists() && !root.join(format!("run-bad-{j}.unverified-statement")).exists(), "window {window}: a refused chain left a run directory or a statement");
        assert_eq!(count.live.load(Ordering::SeqCst), 0, "window {window}: A REFUSED CHAIN KEPT A PART ALIVE");
        lines.push(format!("a chain refused at layer 1, window {window}: the same refusal as window 0's, nothing created, {} parts made and 0 alive: {e}", count.made.load(Ordering::SeqCst)));
    }
    std::fs::remove_dir_all(&root).unwrap();
    lines
}

/// **[A19] production's D55 path at the R13 rung, on the CPU** (in the suite)
#[test]
fn a19_production_d55_path_window_on_and_off_and_a_refused_chain_at_the_r13_rung() {
    for line in a19_check_production("cpu", &[(0, 2, true), (0, 2, false), (2, 2, true), (4, 1, true), (4, 3, true)]) {
        eprintln!("A19-PROD {line}");
    }
}

/// **[A19] the same on the Metal device**: toggles `HL_GPU` in-process, so it is
/// ignored and run alone by name
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A19: toggles HL_GPU in-process; run alone by name on a Mac"]
fn a19_production_d55_path_window_on_and_off_and_a_refused_chain_at_the_r13_rung_on_the_device() {
    std::env::set_var("HL_GPU", "1");
    let before = crate::gpu::metal_sumcheck_stats().1;
    let lines = a19_check_production("metal", &[(0, 3, true), (0, 3, false), (2, 3, true), (4, 2, true), (4, 6, true)]);
    let ran = crate::gpu::metal_sumcheck_stats().1 - before;
    std::env::remove_var("HL_GPU");
    for line in lines {
        eprintln!("A19-PROD (Metal) {line}");
    }
    assert!(ran > 0.0, "no sumcheck round ran on the device");
}

/// **[A19] the D55 harness's synthetic stack as production's model**: ONE public
/// synthetic block (A18's fixture) loaded at every layer as production loads a
/// layer (a distinct copy each time, its record hashed: `LayerRecord::of_block`'s
/// SHA-256s and digest; production also reads and hashes the export's files, so this
/// load is a lower bound of production's), and the fixture's honest chain as the
/// run's private sequence.
struct A19Synth<'f> {
    fix: &'f A18Fix,
    layers: Vec<u32>,
    ctx: Digest,
    /// `HL_A19_SYNTH_LOAD=copy`: each load only copies the block and takes the
    /// fixture's record (the D55 harness's sealing pass, which loads nothing,
    /// plus a copy); `hash` (the default) also hashes the record, as production's
    /// load does
    hash_load: bool,
    record0: LayerRecord,
}

impl crate::private_block::trained_block::StackModel for A19Synth<'_> {
    fn shape(&self) -> &crate::private_block::shape::Shape {
        &self.fix.sh
    }
    fn layers(&self) -> &[u32] {
        &self.layers
    }
    fn load_layer(&self, k: usize) -> Result<crate::private_block::trained_block::TrainedLayer, String> {
        let blk = self.fix.blk.clone();
        let record = if self.hash_load {
            LayerRecord::of_block(k as u32, &blk, vec![])
        } else {
            let mut r = self.record0.clone();
            r.index = k as u32;
            r
        };
        Ok(crate::private_block::trained_block::TrainedLayer { index: k as u32, manifest_sha256: [0; 32], blk, record, rope_note: String::new() })
    }
    fn reload_block(&self, _k: usize) -> Result<BlockPublic, String> {
        Ok(self.fix.blk.clone())
    }
    fn seq(&self, layer: u32) -> Result<(Vec<i16>, Vec<i16>), String> {
        let k = layer as usize;
        Ok((self.fix.xs[k].clone(), self.fix.xs[k + 1].clone()))
    }
    fn statement_of_records(&self, records: Vec<LayerRecord>) -> Result<TrainedModelStatement, String> {
        if records != self.fix.model.layers {
            return Err("A19 synthetic stack: the records are not the fixture's".into());
        }
        Ok(self.fix.model.clone())
    }
    fn run_shape(&self) -> Result<RunShape, String> {
        RunShape::new(self.fix.sh.clone(), self.fix.l, self.fix.run_profile)
    }
    fn context(&self) -> Result<Digest, String> {
        Ok(self.ctx)
    }
    fn variant(&self) -> &str {
        "a19-synthetic"
    }
    fn scope(&self) -> &'static str {
        "the D55 harness's synthetic stack (A19)"
    }
}

/// **[A19] THE A/B THROUGH PRODUCTION'S D55 PATH**: `trained_block::d55_seal_and_prove`
/// (what `stack-prove --d55-workers` runs) on the D55 harness's synthetic stack
/// (`HL_D55_PROFILE`, default W16R2_8B_T128_H24; `HL_D55_L` layers, default 32), one
/// request from its input per call: the sealing pass from the first layer's load, the
/// statement, the fork run, the run directory and the receipt written into it. Arms
/// `HL_A19_AB` (`+`-joined A18 words `noahead`, `ahead<W>`, `aw<k>`, `ap<t>`, `qos<q>`
/// and A19's `share0` / `share1`), `HL_A19_AB_PASSES` passes (default 6), reversed in odd
/// passes with `HL_D55_AB_ALTERNATE=1`, at `HL_D55_WORKERS` (default 6) fork workers and
/// a witness budget of `HL_A19_BUDGET_GIB` (default 32, the Mac's default). One cold call
/// first. Each arm's first pass is verified (after its clock) from the run directory;
/// every directory is removed after its call. Lines: `a11/pairs.py`'s (`SEALED` = the
/// request, the plain line = its prove call, `A11 USAGE` = the request's CPU) and
/// `a15/seal_pairs.py`'s (`A15 SEALED` = its sealing pass), and A19's own.
#[test]
#[ignore = "heavy: W16R2 8B T128 32-block runs through production's D55 path; guarded, alone, HL_GPU=1 HL_PB_ORACLE=0"]
fn a19_production_d55_ab() {
    use crate::private_block::trained_block::{a19_sealed_hook_for_tests, d55_seal_and_prove, set_a19_share_for_test, D55Run};
    let name: String = env_or("HL_D55_PROFILE", "W16R2_8B_T128_H24".to_string());
    let spec = crate::private_block::shape::W16R2_PROFILES.iter().chain(crate::private_block::shape::W16_PROFILES.iter()).find(|s| s.name == name).expect("a W16 or W16R2 profile name");
    let l: usize = env_or("HL_D55_L", 32usize);
    let n: usize = env_or("HL_D55_WORKERS", 6usize);
    let passes: usize = env_or("HL_A19_AB_PASSES", 6usize).max(1);
    let alternate: bool = env_or("HL_D55_AB_ALTERNATE", 0usize) == 1;
    let budget = (env_or("HL_A19_BUDGET_GIB", 32.0f64) * (1u64 << 30) as f64) as u64;
    let arms: Vec<String> = std::env::var("HL_A19_AB").unwrap_or_else(|_| "noahead,ahead16".into()).split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect();
    let parse = |label: &str| -> (A18Arm, Option<bool>, A20Arm, A21Arm) {
        let mut a = A18Arm::default();
        let mut share = None;
        // [A20] the forms' words (`a20old`, `cast0/1`, `recpar0/1`, `loads<n>`, `write<n>`)
        let mut a20 = A20Arm::default();
        // [A21] the forms' words (`a21old`, `sha0/1`, `b3par0/1`)
        let mut a21 = A21Arm::default();
        for w in label.split('+') {
            match w {
                "share0" => share = Some(false),
                "share1" => share = Some(true),
                // the defaults as they stand (the environment's)
                "default" => {}
                _ if a20_word(&mut a20, w) => {}
                _ if a21_word(&mut a21, w) => {}
                _ => assert!(a18_word(&mut a, w), "HL_A19_AB: an unknown word {w:?} in {label:?}"),
            }
        }
        (a, share, a20, a21)
    };
    for a in &arms {
        let _ = parse(a);
    }
    let t0 = Instant::now();
    let fix = A18Fix::new(spec.profile, l);
    let sh = &fix.sh;
    eprintln!("D55-AB A19 {name} L{l} T{}: the fixture (one synthetic block, the honest chain) in {:.1} s", sh.tokens, t0.elapsed().as_secs_f64());
    let hash_load = env_or("HL_A19_SYNTH_LOAD", "hash".to_string()) != "copy";
    let model = A19Synth { fix: &fix, layers: (0..l as u32).collect(), ctx: [19; 32], hash_load, record0: LayerRecord::of_block(0, &fix.blk, vec![]) };
    eprintln!("D55-AB A19 {name} L{l}: each layer's load {}", if hash_load { "copies the block and hashes its record (production's load, less the export's file reads and array hashes)" } else { "copies the block only (HL_A19_SYNTH_LOAD=copy)" });
    let root = scratch("a19-ab");
    let rep = RepeatBlock::new(&fix.blk, l);
    let tok = |wall: f64| sh.tokens as f64 / wall;
    let mut call = 0usize;
    let mut one = |label: &str, p: Option<usize>, verify: bool| {
        let (arm, share, a20, a21) = parse(label);
        a18_apply(&arm);
        set_a19_share_for_test(share);
        a20_apply(&a20);
        a21_apply(&a21);
        call += 1;
        let out = root.join(format!("run-{call}"));
        // the sealing pass's CPU and context switches, from its start to its end
        let at_seal: std::rc::Rc<std::cell::Cell<Option<Usage>>> = Default::default();
        let at2 = at_seal.clone();
        a19_sealed_hook_for_tests(Some(Box::new(move || at2.set(Some(usage_now())))));
        let mem = A18Mem::start();
        let u0 = usage_now();
        let t = Instant::now();
        let proved = d55_seal_and_prove(&model, D55OptIn::unreviewed_prototype(), &D55Run { workers: n, out: &out, budget, test_receipt: true, events: false, turn: None }).unwrap_or_else(|e| panic!("[{label}]: production's D55 path: {e}"));
        let wall = t.elapsed().as_secs_f64();
        let u = usage_now().since(u0);
        let (f0, peak, f1) = mem.stop();
        a19_sealed_hook_for_tests(None);
        let us = at_seal.get().expect("the sealing pass's hook ran").since(u0);
        let a20_in_force = a20_settings();
        let a21_in_force = a21_settings();
        a18_apply(&A18Arm::default());
        set_a19_share_for_test(None);
        a20_apply(&A20Arm::default());
        a21_apply(&A21Arm::default());
        let tm = proved.times().clone();
        let fs = &tm.fork;
        let mean = |v: &[f64]| if v.is_empty() { f64::NAN } else { v.iter().sum::<f64>() / v.len() as f64 };
        let parked: Vec<f64> = fs.fork_before_s.iter().filter(|(_, p)| *p).map(|(s, _)| *s).collect();
        let tag = match p {
            Some(p) => format!("pass {p}"),
            None => "cold".to_string(),
        };
        eprintln!(
            "D55-AB A19 PROD {name} L{l} N{n} [{label}] {tag}: wall {wall:.3} s = {:.2} proved tok/s, one request from its input through production's d55_seal_and_prove; sealing pass {:.3} s (loads {:.3} s beside it, witnesses {:.3} s, pool {}); window {}, {} parts handed ({:.2} GB budgeted), {} witnesses kept ({:.2} GB); blocks {} (reload {:.3} s); prove call {:.3} s: preflight {:.3}, commit {:.3}, forks {:.3}, join {:.3} s; {} forks parked (mean {:.1} ms), {} taken back whole, feeder waited {:.3} s; directory to receipt written {:.3} s; receipt {} B; footprint start {f0:.1} GiB, peak {peak:.1} GiB, end {f1:.1} GiB; A20: {a20_in_force}; the pass waited {:.3} s for its loads ({} ahead); receipt write {:.3} s ({} writers); A21: {a21_in_force}",
            tok(wall),
            tm.seal_s,
            tm.seal_load_s,
            tm.seal_witness_s,
            tm.seal_pool_threads,
            tm.window,
            tm.handed,
            tm.part_bytes as f64 / 1e9,
            tm.kept,
            tm.kept_bytes as f64 / 1e9,
            if tm.shared { "shared" } else { "reloaded" },
            tm.block_load_s,
            fs.total_s,
            fs.preflight_s,
            fs.commit_s,
            fs.forks_s,
            fs.join_s,
            fs.ahead_parked,
            1e3 * mean(&parked),
            fs.ahead_taken_back,
            fs.ahead_wait_s,
            tm.prove_s,
            tm.receipt_bytes,
            tm.seal_load_wait_s,
            tm.seal_loads_ahead,
            tm.write_s,
            tm.writers
        );
        if let Some(p) = p {
            eprintln!("D55-AB A11 USAGE {name} L{l} forks N{n} [{label}]: wall {wall:.3} s; user {:.2} s + sys {:.2} s; csw voluntary {}, involuntary {}; minor faults {}", u.user, u.sys, u.nvcsw, u.nivcsw, u.minflt);
            eprintln!("D55-AB GPU-AB {name} L{l} T{} forks N{n} [{label}] pass {p}: wall {:.3} s = {:.2} proved tok/s (production's prove call); preflight {:.3} s, commit {:.3} s, forks {:.3} s, join {:.3} s; receipt {} B", sh.tokens, fs.total_s, tok(fs.total_s), fs.preflight_s, fs.commit_s, fs.forks_s, fs.join_s, tm.receipt_bytes);
            eprintln!("D55-AB GPU-AB {name} L{l} T{} forks N{n} [{label}] SEALED pass {p}: wall {wall:.3} s = {:.2} proved tok/s FROM THE RUN'S INPUT (production's d55_seal_and_prove, sealing pass {:.3} s); receipt {} B", sh.tokens, tok(wall), tm.seal_s, tm.receipt_bytes);
            eprintln!(
                "D55-AB A15 SEALED {name} L{l} N{n} [{label}]: sealing pass {:.3} s in a sealing pool of {}: user {:.2} s + sys {:.2} s = {:.1} cores; csw voluntary {}, involuntary {}; minor faults {}",
                tm.seal_s,
                tm.seal_pool_threads,
                us.user,
                us.sys,
                (us.user + us.sys) / tm.seal_s.max(1e-9),
                us.nvcsw,
                us.nivcsw,
                us.minflt
            );
        }
        if verify {
            let tv = Instant::now();
            let fr = ForkRun::new(proved.statement(), D55OptIn::unreviewed_prototype()).unwrap();
            verify_run_with_forks_from_dir(&fr, &rep, &out, 6).unwrap_or_else(|e| panic!("[{label}]: the receipt in the run directory does not verify: {e}"));
            eprintln!("D55-AB A19 PROD {name} L{l} N{n} [{label}] {tag}: the receipt in the run directory verified (D55 verifier, 6 threads) in {:.2} s", tv.elapsed().as_secs_f64());
        }
        drop(proved);
        std::fs::remove_dir_all(&out).unwrap_or_else(|e| panic!("{}: {e}", out.display()));
        wall
    };
    one(&arms[0], None, true);
    let mut walls: Vec<Vec<f64>> = vec![Vec::new(); arms.len()];
    for p in 0..passes {
        let order: Vec<usize> = if alternate && p % 2 == 1 { (0..arms.len()).rev().collect() } else { (0..arms.len()).collect() };
        for ai in order {
            let w = one(&arms[ai], Some(p), p == 0);
            walls[ai].push(w);
        }
    }
    for (a, w) in arms.iter().zip(&walls) {
        let best = w.iter().cloned().fold(f64::INFINITY, f64::min);
        let mean = w.iter().sum::<f64>() / w.len() as f64;
        eprintln!("D55-AB SUMMARY | A19 production one request [{a}] | {} passes | best {best:.3} s = {:.2} tok/s | mean {mean:.3} s = {:.2} tok/s", w.len(), tok(best), tok(mean));
    }
    std::fs::remove_dir_all(&root).ok();
    eprintln!("D55-AB A19 {name} L{l}: total {:.1} s", t0.elapsed().as_secs_f64());
}

// ---- end of [A19] ----

// ---- [A20] production's per-request host work: the sealing pass's loads and the receipt write ----
//
// (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A20;
// `results/zk60_effplan_20261105/a20/README.md`.) Three byte-preserving forms, each
// restored by its switch at 0: `HL_A20_RECPAR` (the layer record's block digest beside
// its SHA-256s, `trained_statement.rs`), `HL_A20_LOADS` (the sealing pass's loads ahead
// of its builds, on threads of their own, `trained_block.rs`) and `HL_A20_WRITE` (the
// receipt's frames written by several threads, `run_fork.rs`). A fourth, the words
// hashed in place, was measured (stage 2) and removed; its A/B word `cast0` is kept as
// a no-op so that stage 2's arms still parse. The tests:
// * **the records** (suite): every layer record, its block digest, its nine word
//   SHA-256s against an independent hash of each word's bytes, and the statement
//   identity, under both record settings: the W16R2 rung block, a legacy block and
//   every layer of the R13 export through the loader (the 8B block: ignored);
// * **the sealing pass** (suite): everything `seal_chain` returns but its clocks, on
//   the R13 export, under every load and record setting at two budgets; and its
//   refusals: a parity failure, a load failure, two load failures, and a parity failure
//   at layer 1 with load failures at layers 2 and 3. Every setting refuses with the
//   same string from the same (earliest) layer: the loads ahead are taken in order;
// * **the receipt write** (suite): the same files, bytes, list and refusals at every
//   writer count (no directory, a directory not empty, a directory not writable);
// * **production's D55 path** (suite on the CPU, ignored on Metal): A19's production
//   check (fresh verifier, the replayed head, interior forks = forks proved whole, the
//   refused chain) under the forms off and on, the same statement identity and the same
//   refusal under every arm;
// * **the 8B synthetic block** (ignored): records, the sealing pass over A19's
//   synthetic 8B stack, and production's path on Metal, under the forms off and on;
// * the profile (stage 1) and the A/B words of `a19_production_d55_ab`: `a20old`
//   (every form off), `recpar0/1`, `loads<n>`, `write<n>` (and the no-op `cast0`).

/// [A20] the forms' switches are the whole process's: the suite's tests that SET them
/// take this lock (a test that only reads them is unaffected: no form moves a byte)
fn a20_knobs() -> std::sync::MutexGuard<'static, ()> {
    static KNOBS: Mutex<()> = Mutex::new(());
    KNOBS.lock().unwrap_or_else(|e| e.into_inner())
}

/// [A20] one arm's forms (`None`: as the environment says)
#[derive(Clone, Copy, Debug, Default)]
struct A20Arm {
    recpar: Option<bool>,
    loads: Option<usize>,
    write: Option<usize>,
}

/// [A20] one `+`-joined word of an arm, if it is A20's (`cast0`: the removed form's
/// off, now the only path, a no-op kept so that stage 2's arms parse)
fn a20_word(a: &mut A20Arm, w: &str) -> bool {
    match w {
        "cast0" => {}
        "recpar0" => a.recpar = Some(false),
        "recpar1" => a.recpar = Some(true),
        "a20old" => *a = A20Arm { recpar: Some(false), loads: Some(0), write: Some(0) },
        _ => {
            if let Some(v) = w.strip_prefix("loads").and_then(|t| t.parse::<usize>().ok()) {
                a.loads = Some(v);
                return true;
            }
            if let Some(v) = w.strip_prefix("write").and_then(|t| t.parse::<usize>().ok()) {
                a.write = Some(v);
                return true;
            }
            return false;
        }
    }
    true
}

/// [A20] an arm in force for the whole process (`A20Arm::default()`: the environment's)
fn a20_apply(a: &A20Arm) {
    crate::private_block::trained_statement::set_a20_record_for_test(a.recpar);
    crate::private_block::trained_block::set_a20_loads_for_test(a.loads);
    set_a20_writers_for_test(a.write);
}

/// [A20] an arm from its `+`-joined words (`default`: the environment's)
fn a20_arm(label: &str) -> A20Arm {
    let mut a = A20Arm::default();
    for w in label.split('+') {
        assert!(w == "default" || a20_word(&mut a, w), "an unknown A20 word {w:?} in {label:?}");
    }
    a
}

/// [A20] the forms in force, as one line
fn a20_settings() -> String {
    format!(
        "recpar {} loads {} writers {}",
        crate::private_block::trained_statement::a20_recpar(),
        crate::private_block::trained_block::a20_loads(),
        a20_writers()
    )
}

/// [A20] the first 8 bytes of a digest, in hex
fn a20_hex8(d: &[u8]) -> String {
    crate::private_block::trained_block::hex(&d[..8])
}

/// [A20] the record settings (`HL_A20_RECPAR`), the path before A20 first
const A20_RECORD_SETTINGS: [bool; 2] = [false, true];

/// [A20] `LayerRecord::of_block` of `blk` under both record settings: one record, its
/// block digest `blk.digest()`, each word SHA-256 the SHA-256 of that word's bytes
/// computed here independently
fn a20_one_record_under_every_setting(what: &str, blk: &BlockPublic) -> String {
    use sha2::Digest as _;
    let (a, f) = (blk.attention(), blk.feed_forward());
    let words: [&Vec<i8>; 9] = [&a.wq, &a.wk, &a.wv, &a.wo, &a.gamma_a, &f.gamma_m, &f.wg_t, &f.wu_t, &f.wd_t];
    let mut first: Option<LayerRecord> = None;
    for recpar in A20_RECORD_SETTINGS {
        crate::private_block::trained_statement::set_a20_record_for_test(Some(recpar));
        let r = LayerRecord::of_block(7, blk, vec![("b".into(), [2; 32]), ("a".into(), [1; 32])]);
        assert_eq!(r.block_digest, blk.digest(), "{what}, recpar {recpar}: the record's block digest");
        for (k, w) in words.iter().enumerate() {
            let want: [u8; 32] = sha2::Sha256::digest(w.iter().map(|x| *x as u8).collect::<Vec<u8>>()).into();
            assert_eq!(r.word_sha256[k], want, "{what}, recpar {recpar}: word {k}'s SHA-256");
        }
        match &first {
            None => first = Some(r),
            Some(f0) => assert!(*f0 == r, "{what}: the record under recpar {recpar} is not the record of the path before A20"),
        }
    }
    crate::private_block::trained_statement::set_a20_record_for_test(None);
    let r = first.expect("two settings");
    format!("{what}: one record under both settings (block digest {}, word 0 {}, word 8 {}, act table {})", a20_hex8(&r.block_digest), a20_hex8(&r.word_sha256[0]), a20_hex8(&r.word_sha256[8]), a20_hex8(&r.table_sha256[2]))
}

/// **[A20] the records and the statement identity under every record setting** (in the suite)
#[test]
fn a20_layer_records_and_the_statement_identity_are_the_same_under_every_record_setting() {
    use crate::private_block::trained_block::stack_identity_for_tests;
    let _k = a20_knobs();
    let mut lines = Vec::new();
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 1);
    lines.push(a20_one_record_under_every_setting("the W16R2 rung block", &fix.blk));
    let (legacy, _) = BlockPublic::synthetic_fixture();
    lines.push(a20_one_record_under_every_setting("the legacy synthetic block", &legacy));
    // every layer of the R13 export through the loader, and the digest pass's identity
    let root = scratch("a20-records");
    let ex_dir = root.join("export");
    let l = write_r13_multi_layer_export(&ex_dir, 4, true, None);
    let ex = TrainedExport::load(&ex_dir).unwrap();
    let c = ex.run_constants(&ex.layers).unwrap();
    let sh = ex.shape_for(&c).unwrap();
    let mut base: Option<(Vec<LayerRecord>, Digest)> = None;
    for recpar in A20_RECORD_SETTINGS {
        crate::private_block::trained_statement::set_a20_record_for_test(Some(recpar));
        let records: Vec<LayerRecord> = ex.layers.iter().map(|&i| ex.load_layer(&sh, &c, i, false).unwrap().record).collect();
        let id = stack_identity_for_tests(&ex_dir).unwrap();
        assert!(records.iter().all(|r| r.block_digest != [0; 32]), "a loaded record without its block digest");
        match &base {
            None => base = Some((records, id)),
            Some((r0, id0)) => {
                assert!(*r0 == records, "the R13 export's records under recpar {recpar} are not the path before A20's");
                assert_eq!(*id0, id, "the R13 export's statement identity under recpar {recpar}");
            }
        }
    }
    crate::private_block::trained_statement::set_a20_record_for_test(None);
    let (r0, id0) = base.expect("two settings");
    lines.push(format!("the R13 export ({l} layers, through the loader): the same records under both settings (layer 0's block digest {}), the same statement identity {}", a20_hex8(&r0[0].block_digest), a20_hex8(&id0)));
    std::fs::remove_dir_all(&root).unwrap();
    for line in lines {
        eprintln!("A20-RECORDS {line}");
    }
}

/// [A20] one byte of a layer's `wq.bin` flipped: that layer's load is refused (its
/// SHA-256 check) by name
fn a20_corrupt_layer(ex_dir: &std::path::Path, k: usize) {
    let p = ex_dir.join(format!("layer_{k:02}")).join("wq.bin");
    let mut b = std::fs::read(&p).unwrap();
    b[0] ^= 1;
    std::fs::write(&p, b).unwrap();
}

/// [A20] the load and record settings the sealing-pass tests run, `(loads, record
/// forms on)`, the path before A20 first
const A20_SEAL_SETTINGS: [(usize, bool); 7] = [(0, false), (0, true), (1, false), (1, true), (2, true), (3, true), (8, true)];

/// **[A20] the sealing pass under every load and record setting, and its refusals** (in the suite)
#[test]
fn a20_the_sealing_pass_is_the_same_under_every_load_setting_and_refuses_with_the_earliest_layer() {
    use crate::private_block::trained_block::{a20_export_seal_summary_for_tests, set_a20_loads_for_test};
    use crate::private_block::trained_statement::set_a20_record_for_test;
    let _k = a20_knobs();
    let root = scratch("a20-seal");
    let good = root.join("export");
    let l = write_r13_multi_layer_export(&good, 4, true, None);
    assert!(l >= 4, "the R13 export holds {l} layers; the refusal cases need 4");
    let set = |loads: usize, on: bool| {
        set_a20_loads_for_test(Some(loads));
        set_a20_record_for_test(Some(on));
    };
    let mut lines = Vec::new();
    for budget in [u64::MAX, 0] {
        let mut base: Option<String> = None;
        for (loads, on) in A20_SEAL_SETTINGS {
            set(loads, on);
            let (s, ahead) = a20_export_seal_summary_for_tests(&good, "public", budget).unwrap();
            assert_eq!(ahead, loads, "loads ahead");
            match &base {
                None => base = Some(s),
                Some(b) => assert_eq!(*b, s, "the sealing pass at loads {loads}, record forms {on}, budget {budget} is not the path before A20's"),
            }
        }
        lines.push(format!("budget {budget}: the same sealing pass at every setting {A20_SEAL_SETTINGS:?}: {}", base.expect("seven settings").chars().take(400).collect::<String>()));
    }
    // the refusals
    let parity = root.join("parity");
    write_r13_multi_layer_export(&parity, l, false, Some(1));
    let load2 = root.join("load2");
    write_r13_multi_layer_export(&load2, l, false, None);
    a20_corrupt_layer(&load2, 2);
    let load13 = root.join("load13");
    write_r13_multi_layer_export(&load13, l, false, None);
    a20_corrupt_layer(&load13, 1);
    a20_corrupt_layer(&load13, 3);
    let both = root.join("both");
    write_r13_multi_layer_export(&both, l, false, Some(1));
    a20_corrupt_layer(&both, 2);
    a20_corrupt_layer(&both, 3);
    let mut parity_refusal = String::new();
    for (what, dir, layer) in [("a parity failure at layer 1", &parity, 1usize), ("a load failure at layer 2", &load2, 2), ("load failures at layers 1 and 3", &load13, 1), ("a parity failure at layer 1 and load failures at layers 2 and 3", &both, 1)] {
        let mut base: Option<String> = None;
        for (loads, on) in A20_SEAL_SETTINGS {
            set(loads, on);
            let e = a20_export_seal_summary_for_tests(dir, "public", u64::MAX).expect_err("an inadmissible chain was sealed");
            match &base {
                None => base = Some(e),
                Some(b) => assert_eq!(*b, e, "{what}: the refusal at loads {loads}, record forms {on} is not the path before A20's"),
            }
        }
        let e = base.expect("seven settings");
        assert!(e.contains(&format!("layer {layer}")), "{what}: the refusal is not layer {layer}'s: {e}");
        if dir == &parity {
            assert!(e.contains("before the run header; ruling H-1"), "{what}: {e}");
            parity_refusal = e.clone();
        }
        if dir == &both {
            assert_eq!(e, parity_refusal, "{what}: the refusal is not the layer-1 parity failure's (a later layer's load refusal came first)");
        }
        lines.push(format!("{what}: the same refusal at every setting: {e}"));
    }
    set_a20_loads_for_test(None);
    set_a20_record_for_test(None);
    std::fs::remove_dir_all(&root).unwrap();
    for line in lines {
        eprintln!("A20-SEAL {line}");
    }
}

/// [A20] the writer counts the receipt-write tests run (0: the loop before A20)
const A20_WRITERS: [usize; 8] = [0, 1, 2, 3, 4, 7, 8, 64];

/// **[A20] the receipt write at every writer count** (in the suite): the same files,
/// bytes, list and refusals
#[test]
fn a20_the_receipt_write_is_the_same_files_bytes_list_and_refusals_at_every_writer_count() {
    use std::os::unix::fs::PermissionsExt;
    let _k = a20_knobs();
    let l = 5;
    let mk = |n: usize, seed: u8| (0..n).map(|i| (i as u8).wrapping_mul(31).wrapping_add(seed)).collect::<Vec<u8>>();
    let rc = ForkReceipt { head: mk(200, 1), forks: (0..l).map(|k| mk(300_000 + 1000 * k, 10 + k as u8)).collect(), tail: mk(50_000, 99) };
    let frames: Vec<&Vec<u8>> = rc.frames().collect();
    let want: Vec<(u64, String)> = frames.iter().map(|b| (b.len() as u64, super::super::run_sink::digest_hex(b))).collect();
    let names = d55_file_names(l);
    let mut sorted = names.clone();
    sorted.sort();
    let root = scratch("a20-write");
    let dir = root.join("run");
    let mut refusals: Option<[String; 3]> = None;
    for w in A20_WRITERS {
        set_a20_writers_for_test(Some(w));
        std::fs::create_dir(&dir).unwrap();
        let got = write_fork_receipt(&dir, &rc).unwrap_or_else(|e| panic!("writers {w}: {e}"));
        assert_eq!(got, want, "writers {w}: the frame list");
        assert_eq!(super::super::run_sink::dir_entry_names(&dir).unwrap(), sorted, "writers {w}: the directory");
        for (n, b) in names.iter().zip(&frames) {
            assert!(std::fs::read(dir.join(n)).unwrap() == **b, "writers {w}: {n} is not its frame's bytes");
        }
        std::fs::remove_dir_all(&dir).unwrap();
        // the refusals: no directory, a directory not empty, a directory not writable
        let absent = write_fork_receipt(&dir, &rc).expect_err("no directory");
        std::fs::create_dir(&dir).unwrap();
        std::fs::write(dir.join("other"), b"x").unwrap();
        let full = write_fork_receipt(&dir, &rc).expect_err("a directory not empty");
        std::fs::remove_file(dir.join("other")).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        let locked = write_fork_receipt(&dir, &rc).expect_err("a directory not writable");
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert!(super::super::run_sink::dir_entry_names(&dir).unwrap().is_empty(), "writers {w}: a refused write left an entry");
        std::fs::remove_dir_all(&dir).unwrap();
        assert!(locked.contains(&format!("{D55_HEAD_FILE}.partial")) && locked.contains("cannot be created"), "writers {w}: the refusal is not the head frame's: {locked}");
        let r = [absent, full, locked];
        match &refusals {
            None => refusals = Some(r),
            Some(r0) => assert_eq!(*r0, r, "writers {w}: the refusals are not the loop before A20's"),
        }
    }
    set_a20_writers_for_test(None);
    std::fs::remove_dir_all(&root).ok();
    let r = refusals.expect("eight writer counts");
    eprintln!("A20-WRITE the same {} frames, bytes and list at writer counts {A20_WRITERS:?}; the same three refusals: {} | {} | {}", l + 2, r[0], r[1], r[2]);
}

/// [A20] A19's production check (`a19_check_production`, the arms `(window, fork
/// workers, blocks shared)`) under each A20 arm, and beside it the statement identity
/// production writes and the refusal of a chain whose layer 1 fails parity and whose
/// layers 2 and 3 fail their loads: the same under every arm
fn a20_check_production(tag: &str, arms: &[&str], a19_arms: &[(usize, usize, bool)]) -> Vec<String> {
    use crate::private_block::trained_block::{stack_prove_inner_for_tests, trained_stack_prove_command, D55_TEST_RECEIPT_FLAG};
    let _k = a20_knobs();
    let s = |v: &[&str]| -> Vec<String> { v.iter().map(|x| x.to_string()).collect() };
    let root = scratch(&format!("a20-prod-{tag}"));
    let ex_dir = root.join("export");
    let l = write_r13_multi_layer_export(&ex_dir, 4, true, None);
    let bad = root.join("export-bad");
    write_r13_multi_layer_export(&bad, l, false, Some(1));
    a20_corrupt_layer(&bad, 2);
    a20_corrupt_layer(&bad, 3);
    let (exd, bd) = (ex_dir.display().to_string(), bad.display().to_string());
    let mut lines = Vec::new();
    let (mut ids, mut refusals, mut a19_refusals) = (Vec::new(), Vec::new(), Vec::new());
    for (i, arm) in arms.iter().enumerate() {
        a20_apply(&a20_arm(arm));
        let settings = a20_settings();
        // A19's whole production check, under this arm
        for line in a19_check_production(&format!("{tag}-a20-{i}"), a19_arms) {
            if let Some(e) = line.split("0 alive: ").nth(1) {
                a19_refusals.push(e.to_string());
            }
            lines.push(format!("[{arm}] {line}"));
        }
        // the statement identity production writes
        let out = root.join(format!("run-{i}"));
        let rc = trained_stack_prove_command(&s(&["--export", &exd, "--seq", "public", "--out", &out.display().to_string(), "--d55-workers", "2", D55_TEST_RECEIPT_FLAG]));
        assert_eq!(rc, 0, "[{arm}]: stack-prove --d55-workers failed");
        let stmt = std::fs::read_to_string(root.join(format!("run-{i}.unverified-statement")).join("statement.json")).unwrap();
        ids.push(stmt.split("\"trained_statement_identity\": \"").nth(1).unwrap().split('"').next().unwrap().to_string());
        // the refused chain: layer 1's parity, with layers 2 and 3's loads failing too
        let bout = root.join(format!("run-bad-{i}"));
        let e = stack_prove_inner_for_tests(&s(&["--export", &bd, "--seq", "public", "--out", &bout.display().to_string(), "--d55-workers", "2", D55_TEST_RECEIPT_FLAG])).expect_err("A CHAIN WHOSE LAYER-1 PARITY FAILS WAS PROVED");
        assert!(e.contains("layer 1") && e.contains("before the run header; ruling H-1"), "[{arm}]: not layer 1's parity refusal: {e}");
        assert!(!bout.exists() && !root.join(format!("run-bad-{i}.unverified-statement")).exists(), "[{arm}]: a refused chain left a run directory or a statement");
        refusals.push(e);
        lines.push(format!("[{arm}] ({settings}): statement identity {}", ids[i]));
        a20_apply(&A20Arm::default());
    }
    assert!(ids.iter().all(|x| *x == ids[0]), "the statement identity moved between arms: {ids:?}");
    assert!(refusals.iter().all(|x| *x == refusals[0]), "the refusal moved between arms: {refusals:?}");
    assert!(!a19_refusals.is_empty() && a19_refusals.iter().all(|x| *x == a19_refusals[0]), "A19's refused chain's refusal moved between arms: {a19_refusals:?}");
    lines.push(format!("every arm {arms:?}: the same statement identity {}; a chain whose layer 1 fails parity and layers 2-3 their loads: the same refusal (layer 1's parity): {}", ids[0], refusals[0]));
    std::fs::remove_dir_all(&root).unwrap();
    lines
}

/// **[A20] production's D55 path under the forms off and on, at the R13 rung, on the CPU** (in the suite)
#[test]
fn a20_production_d55_path_under_the_forms_off_and_on_at_the_r13_rung() {
    for line in a20_check_production("cpu", &["a20old", "recpar1+loads3+write8"], &[(0, 2, true), (2, 2, true)]) {
        eprintln!("A20-PROD {line}");
    }
}

/// **[A20] the same on the Metal device**: toggles `HL_GPU` in-process, so it is
/// ignored and run alone by name
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A20: toggles HL_GPU in-process; run alone by name on a Mac"]
fn a20_production_d55_path_under_the_forms_off_and_on_at_the_r13_rung_on_the_device() {
    std::env::set_var("HL_GPU", "1");
    let before = crate::gpu::metal_sumcheck_stats().1;
    let lines = a20_check_production("metal", &["a20old", "recpar1+loads1+write2", "default", "recpar1+loads3+write8"], &[(0, 3, true), (0, 3, false), (4, 6, true)]);
    let ran = crate::gpu::metal_sumcheck_stats().1 - before;
    std::env::remove_var("HL_GPU");
    for line in lines {
        eprintln!("A20-PROD (Metal) {line}");
    }
    assert!(ran > 0.0, "no sumcheck round ran on the device");
}

/// **[A20] the 8B synthetic block** (ignored: a few GB and a minute or two): the
/// record under every record setting; the sealing pass over A19's synthetic 8B stack
/// (`L` = `HL_A20_8B_L`, default 4; every load hashes its record, and the model refuses
/// records that are not the fixture's) under every load and record setting at two
/// budgets; and, on the device, production's `d55_seal_and_prove` under the forms off
/// and on with seeded generators: each receipt verifies from its run directory, its
/// head is the replayed commit phase's and every interior fork equals that fork proved
/// whole
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A20: the 8B synthetic block; heavy, guarded, alone, HL_PB_ORACLE=0"]
fn a20_the_8b_records_sealing_pass_and_production_path_under_every_setting() {
    use crate::private_block::trained_block::{a19_proved_hook_for_tests, a20_seal_summary_for_tests, d55_seal_and_prove, set_a20_loads_for_test, D55Run};
    use crate::private_block::trained_statement::set_a20_record_for_test;
    let _k = a20_knobs();
    let l: usize = env_or("HL_A20_8B_L", 4usize).max(3);
    let fix = std::sync::Arc::new(A18Fix::new(crate::private_block::shape::W16R2_8B_T128_H24, l));
    eprintln!("A20-8B {}", a20_one_record_under_every_setting("the 8B block", &fix.blk));
    let model = A19Synth { fix: fix.as_ref(), layers: (0..l as u32).collect(), ctx: [20; 32], hash_load: true, record0: LayerRecord::of_block(0, &fix.blk, vec![]) };
    for budget in [32u64 << 30, 0] {
        let mut base: Option<String> = None;
        for (loads, on) in A20_SEAL_SETTINGS {
            set_a20_loads_for_test(Some(loads));
            set_a20_record_for_test(Some(on));
            let (s, ahead) = a20_seal_summary_for_tests(&model, budget).unwrap_or_else(|e| panic!("loads {loads} forms {on}: {e}"));
            assert_eq!(ahead, loads);
            match &base {
                None => base = Some(s),
                Some(b) => assert_eq!(*b, s, "the 8B sealing pass at loads {loads}, record forms {on}, budget {budget} is not the path before A20's"),
            }
        }
        eprintln!("A20-8B budget {budget}: the same sealing pass at every setting {A20_SEAL_SETTINGS:?}: {}", base.expect("seven settings").chars().take(300).collect::<String>());
    }
    set_a20_loads_for_test(None);
    set_a20_record_for_test(None);
    // production's path on the device, the forms off and on
    std::env::set_var("HL_GPU", "1");
    let _seeded = SeededForks::on(A18_SEED, a18_seeded);
    let rep = RepeatBlock::new(&fix.blk, l);
    let root = scratch("a20-8b");
    for (i, arm) in ["a20old", "recpar1+loads3+write8", "default"].iter().enumerate() {
        a20_apply(&a20_arm(arm));
        let settings = a20_settings();
        let seen: std::rc::Rc<std::cell::RefCell<Option<usize>>> = Default::default();
        let (seen2, fix2) = (seen.clone(), fix.clone());
        a19_proved_hook_for_tests(Some(Box::new(move |fr: &ForkRun<'_>, blocks: &dyn ForkBlocks, rc: &ForkReceipt, _fs: &ForkStats| {
            *seen2.borrow_mut() = Some(a19_interior_forks_whole(fr, blocks, &fix2.planes, &|k| fix2.witness(k), rc));
        })));
        let out = root.join(format!("run-{i}"));
        let proved = d55_seal_and_prove(&model, D55OptIn::unreviewed_prototype(), &D55Run { workers: 3, out: &out, budget: 32 << 30, test_receipt: true, events: false, turn: None }).unwrap_or_else(|e| panic!("[{arm}]: production's D55 path: {e}"));
        a19_proved_hook_for_tests(None);
        a20_apply(&A20Arm::default());
        let compared = seen.borrow().expect("the proved hook ran");
        let fr = ForkRun::new(proved.statement(), D55OptIn::unreviewed_prototype()).unwrap();
        verify_run_with_forks_from_dir(&fr, &rep, &out, 3).unwrap_or_else(|e| panic!("[{arm}]: the receipt does not verify: {e}"));
        eprintln!("A20-8B [{arm}] ({settings}): production's d55_seal_and_prove at 8B L{l}: the receipt ({} B) verifies from its run directory; head = the replayed commit phase; {compared} interior forks = those forks proved whole", proved.times().receipt_bytes);
        drop(proved);
        std::fs::remove_dir_all(&out).unwrap();
    }
    std::env::remove_var("HL_GPU");
    std::fs::remove_dir_all(&root).ok();
}

/// [A20] some seconds as `median (min, max, reps)` in ms
fn a20_ms(v: &[f64]) -> String {
    let mut s = v.to_vec();
    s.sort_by(|a, b| a.total_cmp(b));
    format!("median {:.1} ms (min {:.1}, max {:.1}; {} reps)", 1e3 * s[s.len() / 2], 1e3 * s[0], 1e3 * s[s.len() - 1], s.len())
}

/// [A20] `f`'s seconds, `reps` times
fn a20_reps(reps: usize, mut f: impl FnMut()) -> Vec<f64> {
    (0..reps)
        .map(|_| {
            let t = Instant::now();
            f();
            t.elapsed().as_secs_f64()
        })
        .collect()
}

/// [A20] a padded word's bytes in place (the in-place form stage 1 profiled and stage 2
/// measured and removed)
fn a20_in_place(w: &[i8]) -> &[u8] {
    // SAFETY: `i8` and `u8` have the same size and alignment, every bit pattern is a
    // valid `u8`, and the slice borrows `w`
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast::<u8>(), w.len()) }
}

/// **[A20] STAGE 1: THE PROFILE of production's per-request host work** at the D55
/// harness's synthetic 8B block (`HL_D55_PROFILE`, default W16R2_8B_T128_H24): (1) each
/// part of a layer's load alone (the block copy, the nine `i8_bytes` copies, the large
/// words' SHA-256s from their copies and in place, the nine in parallel both ways, the
/// tables, the block digest, the whole record under each record setting) and the
/// witness build alone; (2) the build beside a load: the sealing pass's step before A20
/// (a `rayon::join`: the build's clock as `seal_chain` reads it, its own end inside the
/// pool, the load's clock) and the build beside 1, 2 and 3 loads on threads of their
/// own; (3) the receipt write at the `L`-block run's frame sizes (`HL_D55_L`, default
/// 32): `write_fork_receipt` at several writer counts, the old loop's steps one by one,
/// and the frame hashes alone.
#[test]
#[ignore = "A20 stage 1: the profile of the sealing pass's loads and the receipt write at 8B; heavy, guarded, alone"]
fn a20_profile_of_the_sealing_pass_loads_and_the_receipt_write() {
    use crate::private_block::trained_statement::set_a20_record_for_test;
    use sha2::Digest as _;
    use std::hint::black_box;
    // the profile drops every result, `Copy` digests too, through this generic sink
    fn drop<T>(x: T) {
        std::mem::drop(x)
    }
    let _k = a20_knobs();
    let name: String = env_or("HL_D55_PROFILE", "W16R2_8B_T128_H24".to_string());
    let spec = crate::private_block::shape::W16R2_PROFILES.iter().chain(crate::private_block::shape::W16_PROFILES.iter()).find(|s| s.name == name).expect("a W16 or W16R2 profile name");
    let reps: usize = env_or("HL_A20_REPS", 6usize).max(1);
    let l: usize = env_or("HL_D55_L", 32usize).max(2);
    let t0 = Instant::now();
    let fix = A18Fix::new(spec.profile, 2);
    let blk = &fix.blk;
    let ssh = a19_stage_shape(&fix);
    let pool = SealPool::get().unwrap();
    let x = fix.xs[0].clone();
    let (a, f) = (blk.attention(), blk.feed_forward());
    let words: [(&str, &Vec<i8>); 9] = [("wq", &a.wq), ("wk", &a.wk), ("wv", &a.wv), ("wo", &a.wo), ("gamma_a", &a.gamma_a), ("gamma_m", &f.gamma_m), ("wg_t", &f.wg_t), ("wu_t", &f.wu_t), ("wd_t", &f.wd_t)];
    let total: usize = words.iter().map(|(_, w)| w.len()).sum();
    let largest = words.iter().map(|(_, w)| w.len()).max().unwrap_or(0);
    let say = |what: &str, v: &[f64]| eprintln!("A20-PROFILE {name} | {what} | {}", a20_ms(v));
    eprintln!("A20-PROFILE {name}: the fixture in {:.1} s; the nine padded words {total} B (largest {largest} B); sealing pool {} threads, global pool {} threads; {reps} reps", t0.elapsed().as_secs_f64(), pool.threads(), rayon::current_num_threads());
    let copy = |w: &[i8]| w.iter().map(|x| *x as u8).collect::<Vec<u8>>();
    let sha = |b: &[u8]| -> [u8; 32] { sha2::Sha256::digest(b).into() };
    // (1) each part alone
    say("the block's copy (the synthetic load's clone)", &a20_reps(reps, || drop(black_box(blk.clone()))));
    say("the nine i8_bytes copies, one after another", &a20_reps(reps, || words.iter().for_each(|(_, w)| drop(black_box(copy(w))))));
    for (n, w) in words.iter().filter(|(_, w)| w.len() >= largest / 4) {
        say(&format!("SHA-256 of {n} ({} B) from its copy (the copy included)", w.len()), &a20_reps(reps, || drop(black_box(sha(&copy(w))))));
        say(&format!("SHA-256 of {n} ({} B) in place", w.len()), &a20_reps(reps, || drop(black_box(sha(a20_in_place(w))))));
    }
    say("the nine SHA-256s from copies, one after another", &a20_reps(reps, || words.iter().for_each(|(_, w)| drop(black_box(sha(&copy(w)))))));
    say("the nine SHA-256s in place, one after another", &a20_reps(reps, || words.iter().for_each(|(_, w)| drop(black_box(sha(a20_in_place(w)))))));
    {
        use rayon::prelude::*;
        say("the nine SHA-256s in parallel from copies (of_block before A20)", &a20_reps(reps, || drop(black_box(words.par_iter().map(|(_, w)| sha(&copy(w))).collect::<Vec<_>>()))));
        say("the nine SHA-256s in parallel in place (the in-place form, removed)", &a20_reps(reps, || drop(black_box(words.par_iter().map(|(_, w)| sha(a20_in_place(w))).collect::<Vec<_>>()))));
    }
    let tables = || {
        let i64b = |vs: &[&[i64]]| vs.iter().flat_map(|v| v.iter().flat_map(|x| x.to_le_bytes())).collect::<Vec<u8>>();
        let act: Vec<u8> = blk.accuracy().map(|d| d.raw_tables().iter().flatten().flat_map(|v| v.to_le_bytes()).collect()).unwrap_or_default();
        [sha(&i64b(&[&a.rope_cos, &a.rope_sin])), sha(&i64b(&[&a.exp])), sha(&act)]
    };
    say("the three table SHA-256s", &a20_reps(reps, || drop(black_box(tables()))));
    say("BlockPublic::digest (one BLAKE3 pass on one thread, its own copies included)", &a20_reps(reps, || drop(black_box(blk.digest()))));
    for recpar in A20_RECORD_SETTINGS {
        set_a20_record_for_test(Some(recpar));
        say(&format!("LayerRecord::of_block, recpar {recpar}"), &a20_reps(reps, || drop(black_box(LayerRecord::of_block(1, blk, vec![])))));
        say(&format!("the synthetic load (copy + record), recpar {recpar}"), &a20_reps(reps, || drop(black_box((blk.clone(), LayerRecord::of_block(1, blk, vec![]))))));
    }
    let build = || pool.run(|| witness::build_for_block(&ssh, blk, &x).unwrap());
    say("the witness build alone (the sealing pool)", &a20_reps(reps, || drop(black_box(build()))));
    // (2) the build beside the loads
    for recpar in A20_RECORD_SETTINGS {
        set_a20_record_for_test(Some(recpar));
        let (mut step, mut closure, mut own, mut load) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for _ in 0..reps {
            let t = Instant::now();
            let ((c, o), ls) = rayon::join(
                || {
                    let t1 = Instant::now();
                    let mut end = 0.0;
                    let w = pool.run(|| {
                        let w = witness::build_for_block(&ssh, blk, &x).unwrap();
                        end = t1.elapsed().as_secs_f64();
                        w
                    });
                    drop(black_box(w));
                    (t1.elapsed().as_secs_f64(), end)
                },
                || {
                    let t2 = Instant::now();
                    drop(black_box((blk.clone(), LayerRecord::of_block(1, blk, vec![]))));
                    t2.elapsed().as_secs_f64()
                },
            );
            step.push(t.elapsed().as_secs_f64());
            closure.push(c);
            own.push(o);
            load.push(ls);
        }
        say(&format!("the sealing pass's step before A20 (rayon::join of the build and the next load), recpar {recpar}: the step"), &step);
        say(&format!("  ... the build's clock as seal_chain reads it (pool.run returned), recpar {recpar}"), &closure);
        say(&format!("  ... the build's own end (inside the pool), recpar {recpar}"), &own);
        say(&format!("  ... the load's clock, recpar {recpar}"), &load);
        for n in [1usize, 2, 3] {
            let (mut wall, mut b, mut ld) = (Vec::new(), Vec::new(), Vec::new());
            for _ in 0..reps {
                let t = Instant::now();
                let (bs, loads) = std::thread::scope(|s| {
                    let hs: Vec<_> = (0..n)
                        .map(|_| {
                            s.spawn(|| {
                                let t2 = Instant::now();
                                drop(black_box((blk.clone(), LayerRecord::of_block(1, blk, vec![]))));
                                t2.elapsed().as_secs_f64()
                            })
                        })
                        .collect();
                    let t1 = Instant::now();
                    drop(black_box(build()));
                    let bs = t1.elapsed().as_secs_f64();
                    (bs, hs.into_iter().map(|h| h.join().unwrap()).collect::<Vec<f64>>())
                });
                wall.push(t.elapsed().as_secs_f64());
                b.push(bs);
                ld.push(loads.iter().sum::<f64>() / n as f64);
            }
            say(&format!("the build beside {n} load(s) on threads of their own (as HL_A20_LOADS={n}), recpar {recpar}: the wall"), &wall);
            say(&format!("  ... the build, beside {n} load(s), recpar {recpar}"), &b);
            say(&format!("  ... each load, {n} at once beside the build, recpar {recpar}"), &ld);
        }
    }
    set_a20_record_for_test(None);
    // (3) the receipt write at the L-block run's frame sizes
    let (st, _) = fix.statement(1);
    let fork = fw::fork_len(&st.stage_layout(0).unwrap());
    let rows = st.boundary_spec(0).unwrap().commitment_rows();
    let (head, tail) = (fw::head_len(l), fw::tail_len(&fix.sh, l, rows, BOUNDARY_SITES));
    let rc = ForkReceipt { head: vec![1u8; head], forks: (0..l).map(|k| vec![(k as u8).wrapping_mul(37).wrapping_add(3); fork]).collect(), tail: vec![2u8; tail] };
    eprintln!("A20-PROFILE {name}: the receipt of an {l}-block run: head {head} B, {l} forks of {fork} B, tail {tail} B = {} B", rc.bytes());
    let root = scratch("a20-profile");
    let mut call = 0usize;
    for w in [0usize, 2, 4, 8, 16, l + 2] {
        set_a20_writers_for_test(Some(w));
        let first = call + 1;
        let v = a20_reps(reps, || {
            call += 1;
            let d = root.join(format!("run-{call}"));
            std::fs::create_dir(&d).unwrap();
            black_box(write_fork_receipt(&d, &rc).unwrap());
        });
        say(&format!("write_fork_receipt, {w} writers (0: the loop before A20)"), &v);
        for c in first..=call {
            std::fs::remove_dir_all(root.join(format!("run-{c}"))).unwrap();
        }
    }
    set_a20_writers_for_test(None);
    {
        use std::io::Write;
        let mut steps: [Vec<f64>; 5] = Default::default();
        for _ in 0..reps {
            call += 1;
            let d = root.join(format!("run-{call}"));
            std::fs::create_dir(&d).unwrap();
            let mut s = [0.0f64; 5];
            for (n, bytes) in d55_file_names(l).iter().zip(rc.frames()) {
                let (fp, tp) = (d.join(n), d.join(format!("{n}.partial")));
                let t = Instant::now();
                let mut fh = std::fs::File::create(&tp).unwrap();
                s[0] += t.elapsed().as_secs_f64();
                let t = Instant::now();
                fh.write_all(bytes).unwrap();
                s[1] += t.elapsed().as_secs_f64();
                let t = Instant::now();
                fh.sync_all().unwrap();
                s[2] += t.elapsed().as_secs_f64();
                drop(fh);
                let t = Instant::now();
                std::fs::rename(&tp, &fp).unwrap();
                s[3] += t.elapsed().as_secs_f64();
                let t = Instant::now();
                black_box(super::super::run_sink::digest_hex(bytes));
                s[4] += t.elapsed().as_secs_f64();
            }
            std::fs::remove_dir_all(&d).unwrap();
            for (v, x) in steps.iter_mut().zip(s) {
                v.push(x);
            }
        }
        for (what, v) in ["create", "write_all", "sync_all (F_FULLFSYNC on macOS)", "rename", "SHA-256 (digest_hex)"].iter().zip(&steps) {
            say(&format!("the loop before A20, its {} frames' {what}, summed", l + 2), v);
        }
    }
    {
        use rayon::prelude::*;
        let frames: Vec<&Vec<u8>> = rc.frames().collect();
        say("the frames' SHA-256s, one after another", &a20_reps(reps, || frames.iter().for_each(|b| drop(black_box(super::super::run_sink::digest_hex(b))))));
        say("the frames' SHA-256s in parallel (the global pool)", &a20_reps(reps, || drop(black_box(frames.par_iter().map(|b| super::super::run_sink::digest_hex(b)).collect::<Vec<_>>()))));
    }
    std::fs::remove_dir_all(&root).ok();
    eprintln!("A20-PROFILE {name}: total {:.1} s", t0.elapsed().as_secs_f64());
}

// ---- end of [A20] ----

// ---- [A21] production's hashing on this Mac: SHA-256 on the Arm SHA-2 instructions, the block digest by BLAKE3's tree ----
//
// (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A21;
// `results/zk60_effplan_20261105/a21/README.md`.) Two byte-preserving forms, each
// restored by its switch at 0: `HL_A21_SHA` (production's SHA-256s on the Arm SHA-2
// instructions, `run_sink::a21_sha`) and `HL_A21_B3PAR` (`BlockPublic::digest` hashed as
// BLAKE3's own tree, its subtrees in rayon tasks, `private_block.rs`). The tests:
// * **SHA-256** (suite): the NIST vectors, every length 0..=1100 at eight offsets
//   (unaligned sub-slices), random lengths to 16 MB at random offsets: the instructions
//   alone, the wrapper under both settings and `digest_hex`, against `sha2`;
// * **the block digest** (suite): the W16R2 rung block, a legacy block, every layer of
//   the R13 export through the loader and random blocks (random lengths, with and
//   without accuracy data), at six leaf sizes and under both settings, against the one
//   pass and against `blake3::hash` of the input written out here independently;
// * **the records and the statement identity** (suite) under every A21 and record
//   setting; **the sealing pass** and its refusals (suite) under every A21 setting at
//   two load settings and two budgets; **production's D55 path** at the R13 rung (suite
//   on the CPU, ignored on Metal): A19's whole check, the statement identity
//   (`10a8fd14…`, pinned) and the refused chain under each arm;
// * **the 8B block** (ignored): its nine words on the instructions, its digest by the
//   tree, its record under every setting, the sealing pass over A19's synthetic 8B stack
//   and production's path on Metal under the forms off and on;
// * the profile, the verifier's A/B (both ignored) and the A/B words of
//   `a19_production_d55_ab`: `a21old` (both forms off), `sha0/1`, `b3par0/1`.

use crate::private_block::run_sink::a21_sha;

/// [A21] one arm's forms (`None`: as the environment says)
#[derive(Clone, Copy, Debug, Default)]
struct A21Arm {
    sha: Option<bool>,
    b3par: Option<bool>,
}

/// [A21] one `+`-joined word of an arm, if it is A21's
fn a21_word(a: &mut A21Arm, w: &str) -> bool {
    match w {
        "a21old" => *a = A21Arm { sha: Some(false), b3par: Some(false) },
        "sha0" => a.sha = Some(false),
        "sha1" => a.sha = Some(true),
        "b3par0" => a.b3par = Some(false),
        "b3par1" => a.b3par = Some(true),
        _ => return false,
    }
    true
}

/// [A21] an arm in force for the whole process (`A21Arm::default()`: the environment's)
fn a21_apply(a: &A21Arm) {
    a21_sha::set_for_test(a.sha);
    crate::private_block::set_a21_b3par_for_test(a.b3par);
}

/// [A21] the A21 forms in force, as one line
fn a21_settings() -> String {
    format!("sha {} (instructions {}) b3par {}", a21_sha::on(), a21_sha::hardware(), crate::private_block::a21_b3par())
}

/// [A21] an arm of A20's and A21's words (`default`: the environment's)
fn a21_arm(label: &str) -> (A20Arm, A21Arm) {
    let (mut a, mut b) = (A20Arm::default(), A21Arm::default());
    for w in label.split('+') {
        assert!(w == "default" || a20_word(&mut a, w) || a21_word(&mut b, w), "an unknown A20 / A21 word {w:?} in {label:?}");
    }
    (a, b)
}

/// [A21] `(sha, b3par)`, the path before A21 first
const A21_SETTINGS: [(bool, bool); 4] = [(false, false), (true, false), (false, true), (true, true)];

/// [A21] the leaf sizes the block-digest tests walk the tree at (1 KiB = one chunk: the
/// deepest tree)
const A21_LEAVES: [u64; 6] = [1 << 10, 1 << 11, 1 << 12, 1 << 15, 1 << 20, 1 << 22];

/// [A21] the production statement identity of the R13 export the suite writes (A20's
/// stage 9, every arm, CPU and Metal)
const A21_R13_IDENTITY: &str = "10a8fd14f6e75d8c70866fd315f9e8a0834de167a023b5deec4a8010e51c0960";

/// [A21] a small deterministic generator (xorshift64)
struct A21Rng(u64);

impl A21Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 {
        if n == 0 {
            0
        } else {
            self.next() % n
        }
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

/// [A21] `sha2`'s SHA-256
fn a21_sha2(b: &[u8]) -> [u8; 32] {
    use sha2::Digest as _;
    sha2::Sha256::digest(b).into()
}

/// [A21] one SHA-256 case: the instructions alone (where the CPU has them), the
/// wrapper under both settings and `digest_hex` under both, each `sha2`'s
fn a21_sha_case(what: &str, b: &[u8]) {
    use crate::private_block::trained_block::hex;
    let want = a21_sha2(b);
    if let Some(d) = a21_sha::instructions(b) {
        assert_eq!(d, want, "{what} ({} B): the instructions' SHA-256 is not sha2's", b.len());
    }
    for on in [false, true] {
        a21_sha::set_for_test(Some(on));
        assert_eq!(a21_sha::sha256(b), want, "{what} ({} B): the wrapper's SHA-256 at sha {on}", b.len());
        assert_eq!(crate::private_block::run_sink::digest_hex(b), hex(&want), "{what} ({} B): digest_hex at sha {on}", b.len());
    }
    a21_sha::set_for_test(None);
}

/// **[A21] SHA-256 on the instructions is `sha2`'s** (in the suite)
#[test]
fn a21_sha256_is_sha2s_on_the_nist_vectors_every_length_to_1100_random_lengths_to_16_mb_and_unaligned_slices() {
    use crate::private_block::trained_block::hex;
    let _k = a20_knobs();
    // on an Apple-silicon Mac the instructions are always there: the path is exercised
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    assert!(a21_sha::instructions(b"").is_some(), "this Mac reports no Arm SHA-2 instructions");
    // FIPS 180-4's examples (NIST): the one- and two-block messages, the 896-bit
    // message and one million `a`
    let nist: [(Vec<u8>, &str); 5] = [
        (b"".to_vec(), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (b"abc".to_vec(), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".to_vec(), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
        (b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".to_vec(), "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
        (vec![b'a'; 1_000_000], "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"),
    ];
    for (m, want) in &nist {
        assert_eq!(hex(&a21_sha2(m)), *want, "sha2 disagrees with NIST on a {}-byte vector", m.len());
        for on in [false, true] {
            a21_sha::set_for_test(Some(on));
            assert_eq!(hex(&a21_sha::sha256(m)), *want, "the {}-byte NIST vector at sha {on}", m.len());
        }
        a21_sha_case("a NIST vector", m);
    }
    // every length 0..=1100 at eight offsets of one buffer (unaligned sub-slices; every
    // padding case: 0..=55 one padded block, 56..=63 two, every multiple of 64)
    let mut r = A21Rng(0x9e37_79b9_7f4a_7c15);
    let buf = r.bytes((16 << 20) + 128);
    for n in 0..=1100usize {
        for o in 0..8usize {
            a21_sha_case(&format!("length {n} at offset {o}"), &buf[o..o + n]);
        }
    }
    // random lengths up to 16 MB at random offsets, and 16 MB itself
    let mut lens = vec![16usize << 20, (16 << 20) - 1, (1 << 20) + 55, (1 << 20) + 56];
    for _ in 0..12 {
        lens.push(r.below(16 << 20) as usize);
    }
    for n in lens {
        let o = r.below(64) as usize;
        a21_sha_case(&format!("length {n} at offset {o}"), &buf[o..o + n]);
    }
    eprintln!("A21-SHA the same SHA-256 as sha2 (instructions {}): the five NIST vectors, every length 0..=1100 at offsets 0..=7, 16 lengths to 16 MB at random offsets", a21_sha::instructions(b"").is_some());
}

/// [A21] the block digest's input written out here, independently of the code's
/// (`BlockPublic::digest`'s one pass, field by field)
fn a21_independent_input(blk: &BlockPublic) -> Vec<u8> {
    let (a, f) = (blk.attention(), blk.feed_forward());
    let mut v = b"hashline/private-block-public/1".to_vec();
    for w in [&a.wq, &a.wk, &a.wv, &a.wo, &a.gamma_a] {
        v.extend_from_slice(&(w.len() as u64).to_le_bytes());
        v.extend(w.iter().map(|x| *x as u8));
    }
    for t in [&a.rope_cos, &a.rope_sin, &a.exp] {
        v.extend_from_slice(&(t.len() as u64).to_le_bytes());
        t.iter().for_each(|x| v.extend_from_slice(&x.to_le_bytes()));
    }
    for w in [&f.gamma_m, &f.wg_t, &f.wu_t, &f.wd_t] {
        v.extend_from_slice(&(w.len() as u64).to_le_bytes());
        v.extend(w.iter().map(|x| *x as u8));
    }
    v.extend_from_slice(&(f.act.len() as u64).to_le_bytes());
    f.act.iter().for_each(|x| v.extend_from_slice(&x.to_le_bytes()));
    if let Some(acc) = blk.accuracy() {
        let e = acc.encode();
        v.extend_from_slice(b"R13-accuracy");
        v.extend_from_slice(&(e.len() as u64).to_le_bytes());
        v.extend_from_slice(&e);
    }
    v
}

/// [A21] one block's digest every way: the one pass, `digest()` under both settings and
/// the tree at every leaf size, each `blake3::hash` of the independent input
fn a21_digest_case(what: &str, blk: &BlockPublic) -> Digest {
    let input = a21_independent_input(blk);
    let want = *blake3::hash(&input).as_bytes();
    for on in [false, true] {
        crate::private_block::set_a21_b3par_for_test(Some(on));
        assert_eq!(blk.digest(), want, "{what} ({} B): digest() at b3par {on}", input.len());
    }
    crate::private_block::set_a21_b3par_for_test(None);
    for leaf in A21_LEAVES {
        assert_eq!(blk.a21_digest_tree(leaf), want, "{what} ({} B): the tree at leaf {leaf}", input.len());
    }
    want
}

/// [A21] a block with random words and tables of random lengths (some empty), with the
/// accuracy data given or none: lengths a shape would refuse, which the digest hashes
/// all the same
fn a21_random_block(base: &BlockPublic, r: &mut A21Rng, max_word: u64, accuracy: Option<AccuracyPublic>) -> BlockPublic {
    let mut b = base.clone();
    let word = |r: &mut A21Rng| -> Vec<i8> {
        let n = if r.below(8) == 0 { 0 } else { r.below(max_word) as usize };
        r.bytes(n).into_iter().map(|x| x as i8).collect()
    };
    b.attention.wq = word(r);
    b.attention.wk = word(r);
    b.attention.wv = word(r);
    b.attention.wo = word(r);
    b.attention.gamma_a = word(r);
    b.feed_forward.gamma_m = word(r);
    b.feed_forward.wg_t = word(r);
    b.feed_forward.wu_t = word(r);
    b.feed_forward.wd_t = word(r);
    let table = |r: &mut A21Rng| -> Vec<i64> {
        let n = r.below(300);
        (0..n).map(|_| r.next() as i64).collect()
    };
    b.attention.rope_cos = table(r);
    b.attention.rope_sin = table(r);
    b.attention.exp = table(r);
    for v in b.feed_forward.act.iter_mut() {
        *v = r.next() as i16;
    }
    b.accuracy = accuracy;
    b
}

/// **[A21] the block digest by BLAKE3's tree is the one pass's** (in the suite)
#[test]
fn a21_block_digests_are_the_same_by_blake3s_tree_and_by_the_one_pass() {
    use crate::private_block::trained_block::hex;
    let _k = a20_knobs();
    let mut lines = Vec::new();
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 1);
    lines.push(format!("the W16R2 rung block: {}", a20_hex8(&a21_digest_case("the W16R2 rung block", &fix.blk))));
    let (legacy, _) = BlockPublic::synthetic_fixture();
    lines.push(format!("the legacy synthetic block: {}", a20_hex8(&a21_digest_case("the legacy synthetic block", &legacy))));
    // every layer of the R13 export through the loader (accuracy data attached)
    let root = scratch("a21-digests");
    let ex_dir = root.join("export");
    let l = write_r13_multi_layer_export(&ex_dir, 4, true, None);
    let ex = TrainedExport::load(&ex_dir).unwrap();
    let c = ex.run_constants(&ex.layers).unwrap();
    let sh = ex.shape_for(&c).unwrap();
    let mut r13 = Vec::new();
    for &i in &ex.layers {
        let blk = ex.load_layer(&sh, &c, i, false).unwrap().blk;
        r13.push(hex(&a21_digest_case(&format!("R13 export layer {i}"), &blk))[..16].to_string());
    }
    assert_eq!(r13[0], "98d82e8afe0b787c", "the R13 export's layer-0 block digest (A20's stage 1) moved");
    let acc = ex.load_layer(&sh, &c, ex.layers[0], false).unwrap().blk.accuracy().cloned();
    assert!(acc.is_some(), "the R13 export's block carries no accuracy data");
    lines.push(format!("the R13 export ({l} layers, through the loader): {r13:?}"));
    // random blocks: small ones (deep trees at the small leaves) and a few of megabytes
    let mut r = A21Rng(0x2026_1106_a21b_3a3b);
    let mut sizes = Vec::new();
    for k in 0..48 {
        let (max_word, with_acc) = if k < 40 { (3000, k % 2 == 0) } else { (900_000, k % 2 == 1) };
        let b = a21_random_block(&legacy, &mut r, max_word, if with_acc { acc.clone() } else { None });
        a21_digest_case(&format!("random block {k}"), &b);
        sizes.push(a21_independent_input(&b).len());
    }
    sizes.sort();
    lines.push(format!("48 random blocks of {} to {} B (median {}), with and without accuracy data", sizes[0], sizes[sizes.len() - 1], sizes[sizes.len() / 2]));
    std::fs::remove_dir_all(&root).unwrap();
    for line in lines {
        eprintln!("A21-DIGEST the same digest by the one pass, by digest() at b3par 0 and 1 and by the tree at leaves {A21_LEAVES:?}, = blake3::hash of the input written out independently: {line}");
    }
}

/// [A21] `LayerRecord::of_block` of `blk` under every A21 setting and both record
/// settings: one record, its block digest `blake3::hash` of the independent input,
/// each word SHA-256 `sha2`'s of that word's bytes
fn a21_one_record_under_every_setting(what: &str, blk: &BlockPublic) -> String {
    use crate::private_block::trained_statement::set_a20_record_for_test;
    let (a, f) = (blk.attention(), blk.feed_forward());
    let words: [&Vec<i8>; 9] = [&a.wq, &a.wk, &a.wv, &a.wo, &a.gamma_a, &f.gamma_m, &f.wg_t, &f.wu_t, &f.wd_t];
    let want_digest = *blake3::hash(&a21_independent_input(blk)).as_bytes();
    let want_words: Vec<[u8; 32]> = words.iter().map(|w| a21_sha2(&w.iter().map(|x| *x as u8).collect::<Vec<u8>>())).collect();
    let mut first: Option<LayerRecord> = None;
    for (sha, b3par) in A21_SETTINGS {
        for recpar in A20_RECORD_SETTINGS {
            a21_apply(&A21Arm { sha: Some(sha), b3par: Some(b3par) });
            set_a20_record_for_test(Some(recpar));
            let rec = LayerRecord::of_block(7, blk, vec![("b".into(), [2; 32]), ("a".into(), [1; 32])]);
            assert_eq!(rec.block_digest, want_digest, "{what}, sha {sha} b3par {b3par} recpar {recpar}: the record's block digest");
            for (k, w) in want_words.iter().enumerate() {
                assert_eq!(rec.word_sha256[k], *w, "{what}, sha {sha} b3par {b3par} recpar {recpar}: word {k}'s SHA-256");
            }
            match &first {
                None => first = Some(rec),
                Some(f0) => assert!(*f0 == rec, "{what}: the record at sha {sha} b3par {b3par} recpar {recpar} is not the path before A21's"),
            }
        }
    }
    a21_apply(&A21Arm::default());
    set_a20_record_for_test(None);
    let rec = first.expect("eight settings");
    format!("{what}: one record under all eight settings (block digest {}, word 0 {}, word 6 {}, tables {} {} {})", a20_hex8(&rec.block_digest), a20_hex8(&rec.word_sha256[0]), a20_hex8(&rec.word_sha256[6]), a20_hex8(&rec.table_sha256[0]), a20_hex8(&rec.table_sha256[1]), a20_hex8(&rec.table_sha256[2]))
}

/// **[A21] the records and the statement identity under every A21 setting** (in the suite)
#[test]
fn a21_layer_records_and_the_statement_identity_are_the_same_under_every_setting() {
    use crate::private_block::trained_block::{hex, stack_identity_for_tests};
    let _k = a20_knobs();
    let mut lines = Vec::new();
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 1);
    lines.push(a21_one_record_under_every_setting("the W16R2 rung block", &fix.blk));
    let (legacy, _) = BlockPublic::synthetic_fixture();
    lines.push(a21_one_record_under_every_setting("the legacy synthetic block", &legacy));
    // every layer of the R13 export through the loader (its array SHA-256s, its records)
    // and the digest pass's identity
    let root = scratch("a21-records");
    let ex_dir = root.join("export");
    let l = write_r13_multi_layer_export(&ex_dir, 4, true, None);
    let ex = TrainedExport::load(&ex_dir).unwrap();
    let c = ex.run_constants(&ex.layers).unwrap();
    let sh = ex.shape_for(&c).unwrap();
    let mut base: Option<(Vec<LayerRecord>, Digest)> = None;
    for (sha, b3par) in A21_SETTINGS {
        a21_apply(&A21Arm { sha: Some(sha), b3par: Some(b3par) });
        let records: Vec<LayerRecord> = ex.layers.iter().map(|&i| ex.load_layer(&sh, &c, i, false).unwrap().record).collect();
        let id = stack_identity_for_tests(&ex_dir).unwrap();
        assert_eq!(hex(&id), A21_R13_IDENTITY, "the R13 export's statement identity at sha {sha} b3par {b3par}");
        match &base {
            None => base = Some((records, id)),
            Some((r0, _)) => assert!(*r0 == records, "the R13 export's records at sha {sha} b3par {b3par} are not the path before A21's"),
        }
    }
    a21_apply(&A21Arm::default());
    let (r0, id0) = base.expect("four settings");
    lines.push(format!("the R13 export ({l} layers, through the loader): the same records under all four A21 settings (layer 0's block digest {}), the statement identity {} (pinned)", a20_hex8(&r0[0].block_digest), hex(&id0)));
    std::fs::remove_dir_all(&root).unwrap();
    for line in lines {
        eprintln!("A21-RECORDS {line}");
    }
}

/// **[A21] the sealing pass and its refusals under every A21 setting** (in the suite):
/// at loads 0 and 4 (A20's), both budgets; the refusals of a parity failure at layer 1,
/// a SHA-256 mismatch at layer 2 (whose string carries the file's SHA-256) and both
#[test]
fn a21_the_sealing_pass_and_its_refusals_are_the_same_under_every_setting() {
    use crate::private_block::trained_block::{a20_export_seal_summary_for_tests, set_a20_loads_for_test};
    let _k = a20_knobs();
    let root = scratch("a21-seal");
    let good = root.join("export");
    let l = write_r13_multi_layer_export(&good, 4, true, None);
    assert!(l >= 4, "the R13 export holds {l} layers; the refusal cases need 4");
    let mut lines = Vec::new();
    for budget in [u64::MAX, 0] {
        let mut base: Option<String> = None;
        for loads in [0usize, 4] {
            for (sha, b3par) in A21_SETTINGS {
                set_a20_loads_for_test(Some(loads));
                a21_apply(&A21Arm { sha: Some(sha), b3par: Some(b3par) });
                let (s, ahead) = a20_export_seal_summary_for_tests(&good, "public", budget).unwrap();
                assert_eq!(ahead, loads);
                assert!(s.contains(A21_R13_IDENTITY), "the sealing pass's identity at sha {sha} b3par {b3par} loads {loads}: {s}");
                match &base {
                    None => base = Some(s),
                    Some(b) => assert_eq!(*b, s, "the sealing pass at sha {sha} b3par {b3par} loads {loads} budget {budget} is not the path before A21's"),
                }
            }
        }
        lines.push(format!("budget {budget}: the same sealing pass under every A21 setting at loads 0 and 4: {}", base.expect("eight settings").chars().take(300).collect::<String>()));
    }
    let parity = root.join("parity");
    write_r13_multi_layer_export(&parity, l, false, Some(1));
    let load2 = root.join("load2");
    write_r13_multi_layer_export(&load2, l, false, None);
    a20_corrupt_layer(&load2, 2);
    let both = root.join("both");
    write_r13_multi_layer_export(&both, l, false, Some(1));
    a20_corrupt_layer(&both, 2);
    a20_corrupt_layer(&both, 3);
    for (what, dir, layer, needle) in [
        ("a parity failure at layer 1", &parity, 1usize, "before the run header; ruling H-1"),
        ("a SHA-256 mismatch at layer 2", &load2, 2, "SHA-256 mismatch"),
        ("a parity failure at layer 1 and SHA-256 mismatches at layers 2 and 3", &both, 1, "before the run header; ruling H-1"),
    ] {
        let mut base: Option<String> = None;
        for loads in [0usize, 4] {
            for (sha, b3par) in A21_SETTINGS {
                set_a20_loads_for_test(Some(loads));
                a21_apply(&A21Arm { sha: Some(sha), b3par: Some(b3par) });
                let e = a20_export_seal_summary_for_tests(dir, "public", u64::MAX).expect_err("an inadmissible chain was sealed");
                match &base {
                    None => base = Some(e),
                    Some(b) => assert_eq!(*b, e, "{what}: the refusal at sha {sha} b3par {b3par} loads {loads} is not the path before A21's"),
                }
            }
        }
        let e = base.expect("eight settings");
        assert!(e.contains(&format!("layer {layer}")) && e.contains(needle), "{what}: not layer {layer}'s refusal: {e}");
        lines.push(format!("{what}: the same refusal under every setting: {e}"));
    }
    set_a20_loads_for_test(None);
    a21_apply(&A21Arm::default());
    std::fs::remove_dir_all(&root).unwrap();
    for line in lines {
        eprintln!("A21-SEAL {line}");
    }
}

/// [A21] A19's production check (`a19_check_production`, the arms `(window, fork
/// workers, blocks shared)`: stack-prove, a fresh stack-verify, the replayed head, the
/// interior forks) under each arm of A20's and A21's words, and beside it the statement
/// identity production writes (pinned) and the refusal of a chain whose layer 1 fails
/// parity and whose layers 2 and 3 fail their SHA-256 checks: the same under every arm
fn a21_check_production(tag: &str, arms: &[&str], a19_arms: &[(usize, usize, bool)]) -> Vec<String> {
    use crate::private_block::trained_block::{stack_prove_inner_for_tests, trained_stack_prove_command, D55_TEST_RECEIPT_FLAG};
    let _k = a20_knobs();
    let s = |v: &[&str]| -> Vec<String> { v.iter().map(|x| x.to_string()).collect() };
    let root = scratch(&format!("a21-prod-{tag}"));
    let ex_dir = root.join("export");
    let l = write_r13_multi_layer_export(&ex_dir, 4, true, None);
    let bad = root.join("export-bad");
    write_r13_multi_layer_export(&bad, l, false, Some(1));
    a20_corrupt_layer(&bad, 2);
    a20_corrupt_layer(&bad, 3);
    let (exd, bd) = (ex_dir.display().to_string(), bad.display().to_string());
    let mut lines = Vec::new();
    let (mut ids, mut refusals, mut a19_refusals) = (Vec::new(), Vec::new(), Vec::new());
    for (i, arm) in arms.iter().enumerate() {
        let (a20, a21) = a21_arm(arm);
        a20_apply(&a20);
        a21_apply(&a21);
        let settings = format!("{}; {}", a20_settings(), a21_settings());
        for line in a19_check_production(&format!("{tag}-a21-{i}"), a19_arms) {
            if let Some(e) = line.split("0 alive: ").nth(1) {
                a19_refusals.push(e.to_string());
            }
            lines.push(format!("[{arm}] {line}"));
        }
        let out = root.join(format!("run-{i}"));
        let rc = trained_stack_prove_command(&s(&["--export", &exd, "--seq", "public", "--out", &out.display().to_string(), "--d55-workers", "2", D55_TEST_RECEIPT_FLAG]));
        assert_eq!(rc, 0, "[{arm}]: stack-prove --d55-workers failed");
        let stmt = std::fs::read_to_string(root.join(format!("run-{i}.unverified-statement")).join("statement.json")).unwrap();
        ids.push(stmt.split("\"trained_statement_identity\": \"").nth(1).unwrap().split('"').next().unwrap().to_string());
        let bout = root.join(format!("run-bad-{i}"));
        let e = stack_prove_inner_for_tests(&s(&["--export", &bd, "--seq", "public", "--out", &bout.display().to_string(), "--d55-workers", "2", D55_TEST_RECEIPT_FLAG])).expect_err("A CHAIN WHOSE LAYER-1 PARITY FAILS WAS PROVED");
        assert!(e.contains("layer 1") && e.contains("before the run header; ruling H-1"), "[{arm}]: not layer 1's parity refusal: {e}");
        assert!(!bout.exists() && !root.join(format!("run-bad-{i}.unverified-statement")).exists(), "[{arm}]: a refused chain left a run directory or a statement");
        refusals.push(e);
        lines.push(format!("[{arm}] ({settings}): statement identity {}", ids[i]));
        a20_apply(&A20Arm::default());
        a21_apply(&A21Arm::default());
    }
    assert!(ids.iter().all(|x| x == A21_R13_IDENTITY), "the statement identity is not the pinned one under every arm: {ids:?}");
    assert!(refusals.iter().all(|x| *x == refusals[0]), "the refusal moved between arms: {refusals:?}");
    assert!(!a19_refusals.is_empty() && a19_refusals.iter().all(|x| *x == a19_refusals[0]), "A19's refused chain's refusal moved between arms: {a19_refusals:?}");
    lines.push(format!("every arm {arms:?}: the statement identity {A21_R13_IDENTITY} (pinned); a chain whose layer 1 fails parity and layers 2-3 their SHA-256 checks: the same refusal (layer 1's parity): {}", refusals[0]));
    std::fs::remove_dir_all(&root).unwrap();
    lines
}

/// **[A21] production's D55 path under the forms off and on, at the R13 rung, on the CPU** (in the suite)
#[test]
fn a21_production_d55_path_under_the_forms_off_and_on_at_the_r13_rung() {
    for line in a21_check_production("cpu", &["a21old", "default"], &[(0, 2, true), (2, 2, true)]) {
        eprintln!("A21-PROD {line}");
    }
}

/// **[A21] the same on the Metal device**, more arms: toggles `HL_GPU` in-process, so it
/// is ignored and run alone by name
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A21: toggles HL_GPU in-process; run alone by name on a Mac"]
fn a21_production_d55_path_under_the_forms_off_and_on_at_the_r13_rung_on_the_device() {
    std::env::set_var("HL_GPU", "1");
    let before = crate::gpu::metal_sumcheck_stats().1;
    let lines = a21_check_production("metal", &["a20old+a21old", "a21old", "sha1+b3par0", "sha0+b3par1", "default"], &[(0, 3, true), (0, 3, false), (4, 6, true)]);
    let ran = crate::gpu::metal_sumcheck_stats().1 - before;
    std::env::remove_var("HL_GPU");
    for line in lines {
        eprintln!("A21-PROD (Metal) {line}");
    }
    assert!(ran > 0.0, "no sumcheck round ran on the device");
}

/// **[A21] the 8B synthetic block** (ignored: a few GB and a minute or two): its nine
/// words on the instructions against `sha2`, its digest by the tree at every leaf size,
/// its record under every setting; the sealing pass over A19's synthetic 8B stack
/// (`HL_A20_8B_L`, default 4) under every A21 setting at loads 0 and 4 and two budgets;
/// and, on the device, production's `d55_seal_and_prove` under the forms off and on with
/// seeded generators: each receipt verifies from its run directory under the same arm
/// (over a `Vec` of the blocks, so the verifier recomputes every block digest), its head
/// is the replayed commit phase's, every interior fork equals that fork proved whole,
/// and every arm's receipt is the same length and the same frames
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A21: the 8B synthetic block; heavy, guarded, alone, HL_PB_ORACLE=0"]
fn a21_the_8b_words_digest_record_sealing_pass_and_production_path_under_every_setting() {
    use crate::private_block::trained_block::{a19_proved_hook_for_tests, a20_seal_summary_for_tests, d55_seal_and_prove, set_a20_loads_for_test, D55Run};
    let _k = a20_knobs();
    let l: usize = env_or("HL_A20_8B_L", 4usize).max(3);
    let fix = std::sync::Arc::new(A18Fix::new(crate::private_block::shape::W16R2_8B_T128_H24, l));
    {
        let (a, f) = (fix.blk.attention(), fix.blk.feed_forward());
        for (n, w) in [("wq", &a.wq), ("wk", &a.wk), ("wv", &a.wv), ("wo", &a.wo), ("gamma_a", &a.gamma_a), ("gamma_m", &f.gamma_m), ("wg_t", &f.wg_t), ("wu_t", &f.wu_t), ("wd_t", &f.wd_t)] {
            let bytes: Vec<u8> = w.iter().map(|x| *x as u8).collect();
            a21_sha_case(&format!("the 8B word {n}"), &bytes);
            a21_sha_case(&format!("the 8B word {n} from its second byte"), &bytes[1.min(bytes.len())..]);
        }
    }
    eprintln!("A21-8B the nine 8B words (and each from its second byte): the same SHA-256 on the instructions, through the wrapper at sha 0 and 1 and through digest_hex, as sha2's");
    let d = a21_digest_case("the 8B block", &fix.blk);
    eprintln!("A21-8B the 8B block's digest {}: the same by the one pass, digest() at b3par 0 and 1 and the tree at leaves {A21_LEAVES:?}, = blake3::hash of the input written out independently", a20_hex8(&d));
    eprintln!("A21-8B {}", a21_one_record_under_every_setting("the 8B block", &fix.blk));
    let model = A19Synth { fix: fix.as_ref(), layers: (0..l as u32).collect(), ctx: [21; 32], hash_load: true, record0: LayerRecord::of_block(0, &fix.blk, vec![]) };
    for budget in [32u64 << 30, 0] {
        let mut base: Option<String> = None;
        for loads in [0usize, 4] {
            for (sha, b3par) in A21_SETTINGS {
                set_a20_loads_for_test(Some(loads));
                a21_apply(&A21Arm { sha: Some(sha), b3par: Some(b3par) });
                let (s, _) = a20_seal_summary_for_tests(&model, budget).unwrap_or_else(|e| panic!("sha {sha} b3par {b3par} loads {loads}: {e}"));
                match &base {
                    None => base = Some(s),
                    Some(b) => assert_eq!(*b, s, "the 8B sealing pass at sha {sha} b3par {b3par} loads {loads} budget {budget} is not the path before A21's"),
                }
            }
        }
        eprintln!("A21-8B budget {budget}: the same sealing pass under every A21 setting at loads 0 and 4: {}", base.expect("eight settings").chars().take(300).collect::<String>());
    }
    set_a20_loads_for_test(None);
    a21_apply(&A21Arm::default());
    // production's path on the device, the forms off and on
    std::env::set_var("HL_GPU", "1");
    let _seeded = SeededForks::on(A18_SEED, a18_seeded);
    let blocks: Vec<BlockPublic> = (0..l).map(|_| fix.blk.clone()).collect();
    let root = scratch("a21-8b");
    let mut frames: Vec<Vec<(u64, String)>> = Vec::new();
    for (i, arm) in ["a21old", "sha1+b3par0", "sha0+b3par1", "default"].iter().enumerate() {
        let (a20, a21) = a21_arm(arm);
        a20_apply(&a20);
        a21_apply(&a21);
        let settings = a21_settings();
        let seen: std::rc::Rc<std::cell::RefCell<Option<usize>>> = Default::default();
        let (seen2, fix2) = (seen.clone(), fix.clone());
        a19_proved_hook_for_tests(Some(Box::new(move |fr: &ForkRun<'_>, blocks: &dyn ForkBlocks, rc: &ForkReceipt, _fs: &ForkStats| {
            *seen2.borrow_mut() = Some(a19_interior_forks_whole(fr, blocks, &fix2.planes, &|k| fix2.witness(k), rc));
        })));
        let out = root.join(format!("run-{i}"));
        let proved = d55_seal_and_prove(&model, D55OptIn::unreviewed_prototype(), &D55Run { workers: 3, out: &out, budget: 32 << 30, test_receipt: true, events: false, turn: None }).unwrap_or_else(|e| panic!("[{arm}]: production's D55 path: {e}"));
        a19_proved_hook_for_tests(None);
        let compared = seen.borrow().expect("the proved hook ran");
        let fr = ForkRun::new(proved.statement(), D55OptIn::unreviewed_prototype()).unwrap();
        let verified = verify_run_with_forks_from_dir(&fr, &blocks, &out, 3).unwrap_or_else(|e| panic!("[{arm}]: the receipt does not verify: {e}"));
        a20_apply(&A20Arm::default());
        a21_apply(&A21Arm::default());
        let bytes = proved.times().receipt_bytes;
        eprintln!("A21-8B [{arm}] ({settings}): production's d55_seal_and_prove at 8B L{l}: the receipt ({bytes} B, {} frames) verifies from its run directory; head = the replayed commit phase; {compared} interior forks = those forks proved whole", verified.len());
        frames.push(verified);
        drop(proved);
        std::fs::remove_dir_all(&out).unwrap();
    }
    std::env::remove_var("HL_GPU");
    std::fs::remove_dir_all(&root).ok();
    // every arm's receipt has the same frames' lengths (the endpoint commitments are drawn
    // afresh in each call, `prepare_endpoints`, so the bytes are not one arm's; each arm's
    // receipt is checked above by its own verifier, head replay and interior forks)
    let lens = |v: &Vec<(u64, String)>| v.iter().map(|(n, _)| *n).collect::<Vec<u64>>();
    assert!(frames.iter().all(|v| lens(v) == lens(&frames[0])), "the receipt's frame lengths moved between arms");
    eprintln!("A21-8B every arm: the same {} frame lengths, {} B in all", frames[0].len(), frames[0].iter().map(|(n, _)| *n).sum::<u64>());
}

/// **[A21] THE PROFILE of production's hashing** at the D55 harness's synthetic 8B block
/// (`HL_D55_PROFILE`, default W16R2_8B_T128_H24): one word's SHA-256 (GB/s) by `sha2` and
/// on the instructions; the nine word SHA-256s in parallel; the block digest by the one
/// pass and by the tree at several leaf sizes; the layer record and the synthetic load
/// under every A21 setting (and A20's record form off); the preflight's CS-6 re-hash of
/// `HL_D55_L` blocks (default 32); the receipt's frames hashed one after another (the
/// verifier's `read_fork_receipt`), in parallel, and the receipt write at 16 writers,
/// under both SHA settings; and the witness build alone, for scale.
#[test]
#[ignore = "A21: the profile of production's hashing at 8B; heavy, guarded, alone"]
fn a21_profile_of_production_hashing() {
    use crate::private_block::trained_statement::set_a20_record_for_test;
    use rayon::prelude::*;
    use std::hint::black_box;
    fn drop<T>(x: T) {
        std::mem::drop(x)
    }
    let _k = a20_knobs();
    let name: String = env_or("HL_D55_PROFILE", "W16R2_8B_T128_H24".to_string());
    let spec = crate::private_block::shape::W16R2_PROFILES.iter().chain(crate::private_block::shape::W16_PROFILES.iter()).find(|s| s.name == name).expect("a W16 or W16R2 profile name");
    let reps: usize = env_or("HL_A20_REPS", 6usize).max(1);
    let l: usize = env_or("HL_D55_L", 32usize).max(2);
    let t0 = Instant::now();
    let fix = A18Fix::new(spec.profile, 2);
    let blk = &fix.blk;
    let say = |what: &str, v: &[f64]| eprintln!("A21-PROFILE {name} | {what} | {}", a20_ms(v));
    let med = |v: &[f64]| {
        let mut s = v.to_vec();
        s.sort_by(|a, b| a.total_cmp(b));
        s[s.len() / 2]
    };
    let (a, f) = (blk.attention(), blk.feed_forward());
    let words: [(&str, &Vec<i8>); 9] = [("wq", &a.wq), ("wk", &a.wk), ("wv", &a.wv), ("wo", &a.wo), ("gamma_a", &a.gamma_a), ("gamma_m", &f.gamma_m), ("wg_t", &f.wg_t), ("wu_t", &f.wu_t), ("wd_t", &f.wd_t)];
    eprintln!("A21-PROFILE {name}: the fixture in {:.1} s; instructions {}; global pool {} threads; {reps} reps", t0.elapsed().as_secs_f64(), a21_sha::instructions(b"").is_some(), rayon::current_num_threads());
    // (1) one word's SHA-256
    let wg: Vec<u8> = f.wg_t.iter().map(|x| *x as u8).collect();
    let mut r = A21Rng(0xa21_0001);
    let rand16 = r.bytes(16 << 20);
    for (what, b) in [("wg_t (the largest word)", &wg[..]), ("16 MB of random bytes", &rand16[..]), ("1 MB of random bytes", &rand16[..1 << 20])] {
        let soft = a20_reps(reps, || drop(black_box(a21_sha2(black_box(b)))));
        let hw = a20_reps(reps, || drop(black_box(a21_sha::instructions(black_box(b)))));
        say(&format!("SHA-256 of {what}, {} B, sha2: {:.2} GB/s", b.len(), b.len() as f64 / med(&soft) / 1e9), &soft);
        say(&format!("SHA-256 of {what}, {} B, the instructions: {:.2} GB/s", b.len(), b.len() as f64 / med(&hw) / 1e9), &hw);
    }
    // (2) the nine word SHA-256s in parallel from their copies (the record's form)
    for sha in [false, true] {
        a21_sha::set_for_test(Some(sha));
        say(&format!("the nine word SHA-256s in parallel from copies, sha {sha}"), &a20_reps(reps, || drop(black_box(words.par_iter().map(|(_, w)| a21_sha::sha256(&w.iter().map(|x| *x as u8).collect::<Vec<u8>>())).collect::<Vec<_>>()))));
    }
    a21_sha::set_for_test(None);
    // (3) the block digest
    crate::private_block::set_a21_b3par_for_test(Some(false));
    say("BlockPublic::digest, the one pass (b3par 0)", &a20_reps(reps, || drop(black_box(blk.digest()))));
    crate::private_block::set_a21_b3par_for_test(None);
    for leaf in [1u64 << 15, 1 << 17, 1 << 20, 1 << 22] {
        say(&format!("BlockPublic::digest by the tree, leaf {leaf} B"), &a20_reps(reps, || drop(black_box(blk.a21_digest_tree(leaf)))));
    }
    // (4) the record and the synthetic load under every setting
    let mut settings: Vec<(bool, bool, bool)> = vec![(false, false, false)];
    settings.extend(A21_SETTINGS.iter().map(|&(s, b)| (s, b, true)));
    for (sha, b3par, recpar) in settings {
        a21_apply(&A21Arm { sha: Some(sha), b3par: Some(b3par) });
        set_a20_record_for_test(Some(recpar));
        say(&format!("LayerRecord::of_block, sha {sha} b3par {b3par} recpar {recpar}"), &a20_reps(reps, || drop(black_box(LayerRecord::of_block(1, blk, vec![])))));
        say(&format!("the synthetic load (copy + record), sha {sha} b3par {b3par} recpar {recpar}"), &a20_reps(reps, || drop(black_box((blk.clone(), LayerRecord::of_block(1, blk, vec![]))))));
    }
    a21_apply(&A21Arm::default());
    set_a20_record_for_test(None);
    // (5) the preflight's CS-6 re-hash: every block's digest, one rayon task a block
    {
        let blocks: Vec<BlockPublic> = (0..l).map(|_| blk.clone()).collect();
        for b3par in [false, true] {
            crate::private_block::set_a21_b3par_for_test(Some(b3par));
            say(&format!("the preflight's re-hash of {l} block digests (one task a block), b3par {b3par}"), &a20_reps(reps, || drop(black_box((0..l).into_par_iter().map(|k| blocks[k].digest()).collect::<Vec<_>>()))));
        }
        crate::private_block::set_a21_b3par_for_test(None);
    }
    // (6) the receipt's frames at the L-block run's sizes
    let (st, _) = fix.statement(1);
    let fork = fw::fork_len(&st.stage_layout(0).unwrap());
    let rows = st.boundary_spec(0).unwrap().commitment_rows();
    let (head, tail) = (fw::head_len(l), fw::tail_len(&fix.sh, l, rows, BOUNDARY_SITES));
    let rc = ForkReceipt { head: r.bytes(head), forks: (0..l).map(|_| r.bytes(fork)).collect(), tail: r.bytes(tail) };
    let frames: Vec<&Vec<u8>> = rc.frames().collect();
    eprintln!("A21-PROFILE {name}: the receipt of an {l}-block run: head {head} B, {l} forks of {fork} B, tail {tail} B = {} B", rc.bytes());
    let root = scratch("a21-profile");
    let mut call = 0usize;
    for sha in [false, true] {
        a21_sha::set_for_test(Some(sha));
        say(&format!("the frames' SHA-256s one after another (the verifier's read_fork_receipt), sha {sha}"), &a20_reps(reps, || frames.iter().for_each(|b| drop(black_box(crate::private_block::run_sink::digest_hex(b))))));
        say(&format!("the frames' SHA-256s in parallel (the global pool), sha {sha}"), &a20_reps(reps, || drop(black_box(frames.par_iter().map(|b| crate::private_block::run_sink::digest_hex(b)).collect::<Vec<_>>()))));
        set_a20_writers_for_test(Some(16));
        let first = call + 1;
        let v = a20_reps(reps, || {
            call += 1;
            let d = root.join(format!("run-{call}"));
            std::fs::create_dir(&d).unwrap();
            black_box(write_fork_receipt(&d, &rc).unwrap());
        });
        say(&format!("write_fork_receipt, 16 writers, sha {sha}"), &v);
        for c in first..=call {
            std::fs::remove_dir_all(root.join(format!("run-{c}"))).unwrap();
        }
        set_a20_writers_for_test(None);
    }
    a21_sha::set_for_test(None);
    std::fs::remove_dir_all(&root).ok();
    // (7) the witness build alone, for scale
    let ssh = a19_stage_shape(&fix);
    let pool = SealPool::get().unwrap();
    let x = fix.xs[0].clone();
    say("the witness build alone (the sealing pool)", &a20_reps(reps, || drop(black_box(pool.run(|| witness::build_for_block(&ssh, blk, &x).unwrap())))));
    eprintln!("A21-PROFILE {name}: total {:.1} s", t0.elapsed().as_secs_f64());
}

/// **[A21] THE VERIFIER'S A/B** (ignored): one receipt of the D55 harness's synthetic
/// stack (`HL_D55_PROFILE`, `HL_D55_L`, default 32 blocks) proved once through
/// production's `d55_seal_and_prove` (the defaults), then verified from its run
/// directory as `stack-verify --d55-workers 6` verifies one (`verify_run_with_forks_from_dir`
/// over a `Vec` of the blocks, so its preflight recomputes every block digest), under
/// each arm of `HL_A21_VERIFY_AB` (A20 / A21 words, default `a21old,default`),
/// `HL_A21_VERIFY_PASSES` passes (default 4), the order reversed in odd passes. Before
/// each verification, `read_fork_receipt` alone (the frames read and SHA-256'd).
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A21: the verifier's A/B at 8B, 32 blocks; heavy, guarded, alone, HL_GPU=1 HL_PB_ORACLE=0"]
fn a21_verifier_ab() {
    use crate::private_block::trained_block::{d55_seal_and_prove, D55Run};
    let _k = a20_knobs();
    let name: String = env_or("HL_D55_PROFILE", "W16R2_8B_T128_H24".to_string());
    let spec = crate::private_block::shape::W16R2_PROFILES.iter().chain(crate::private_block::shape::W16_PROFILES.iter()).find(|s| s.name == name).expect("a W16 or W16R2 profile name");
    let l: usize = env_or("HL_D55_L", 32usize);
    let passes: usize = env_or("HL_A21_VERIFY_PASSES", 4usize).max(1);
    let arms: Vec<String> = std::env::var("HL_A21_VERIFY_AB").unwrap_or_else(|_| "a21old,default".into()).split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect();
    for a in &arms {
        let _ = a21_arm(a);
    }
    let t0 = Instant::now();
    let fix = A18Fix::new(spec.profile, l);
    let model = A19Synth { fix: &fix, layers: (0..l as u32).collect(), ctx: [21; 32], hash_load: true, record0: LayerRecord::of_block(0, &fix.blk, vec![]) };
    let root = scratch("a21-verify-ab");
    let out = root.join("run");
    let proved = d55_seal_and_prove(&model, D55OptIn::unreviewed_prototype(), &D55Run { workers: 6, out: &out, budget: 32 << 30, test_receipt: true, events: false, turn: None }).unwrap_or_else(|e| panic!("production's D55 path: {e}"));
    let fr = ForkRun::new(proved.statement(), D55OptIn::unreviewed_prototype()).unwrap();
    let blocks: Vec<BlockPublic> = (0..l).map(|_| fix.blk.clone()).collect();
    eprintln!("A21-VERIFY {name} L{l}: the receipt ({} B) proved, {:.1} s from the start; {passes} passes of {arms:?}", proved.times().receipt_bytes, t0.elapsed().as_secs_f64());
    let mut want: Option<Vec<(u64, String)>> = None;
    for p in 0..passes {
        let order: Vec<usize> = if p % 2 == 1 { (0..arms.len()).rev().collect() } else { (0..arms.len()).collect() };
        for ai in order {
            let arm = &arms[ai];
            let (a20, a21) = a21_arm(arm);
            a20_apply(&a20);
            a21_apply(&a21);
            let settings = a21_settings();
            let t = Instant::now();
            let (_, seen_read) = read_fork_receipt(&fr, &out).unwrap();
            let read_s = t.elapsed().as_secs_f64();
            let t = Instant::now();
            let seen = verify_run_with_forks_from_dir(&fr, &blocks, &out, 6).unwrap_or_else(|e| panic!("[{arm}]: the receipt does not verify: {e}"));
            let verify_s = t.elapsed().as_secs_f64();
            a20_apply(&A20Arm::default());
            a21_apply(&A21Arm::default());
            assert_eq!(seen, seen_read);
            match &want {
                None => want = Some(seen),
                Some(w) => assert_eq!(*w, seen, "[{arm}]: the verified frames' lengths and SHA-256s moved"),
            }
            eprintln!("A21-VERIFY {name} L{l} [{arm}] pass {p}: verify {verify_s:.3} s (verify_run_with_forks_from_dir, 6 workers, every block digest recomputed); read_fork_receipt alone {read_s:.3} s; {settings}");
        }
    }
    drop(proved);
    std::fs::remove_dir_all(&root).ok();
}

// ---- end of [A21] ----

// ---- [A22] `stack-serve`, production's resident-model stream form ----

mod a22 {
    //! **[A22] `stack-serve`, production's resident-model stream form: its tests.** TEST
    //! CODE ONLY (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A22, ruling
    //! D70; `results/zk60_effplan_20261105/a22/README.md`). A module inside the D55
    //! fork-run tests, whose fixtures it uses (inline, so that no file is added under
    //! `src/private_block/` for s25's file census).
    //!
    //! * **the R13 rung through the export loader** (suite, CPU; ignored on Metal):
    //!   `stack-serve` in process over a 4-layer R13 export, a stream of requests mixing an
    //!   honest input twice, a refused input (layer 1's parity), an existing run directory,
    //!   an I/O failure after the run header, a bad line and a reused run directory. Every
    //!   proved receipt is verified by a fresh `stack-verify`; its statement identity, its
    //!   statement (but its endpoint policy) and its frame list are `stack-prove`'s; its
    //!   size is `stack-prove`'s; the two requests on the same input share no salt, mask or
    //!   frame byte; every refused or failed request leaves nothing and the stream carries
    //!   on; the server's sealing pass is `stack-prove`'s, every word of it. Then, with
    //!   seeded generators on the lanes, A19's checks: the head replays and every interior
    //!   fork equals that fork proved whole.
    //! * **the synthetic W16R2 rung** (suite, CPU; ignored on Metal): the resident synthetic
    //!   stack served with A13's window off and on, seeded: every receipt verifies from its
    //!   run directory, its head replays, its interior forks equal whole forks, a refused
    //!   request drops every part, and the turns keep their order.
    //! * **CS-6 with `HL_A22_DIGEST_AHEAD`** (suite): a digest kept with its block is the
    //!   one CS-6 compares, and a wrong one is refused by CS-6's own name.
    //! * **the 8B synthetic block** (ignored, Metal) and **THE A/B** (ignored, heavy):
    //!   production's server stream against the D55 harness's stream (H124d) on the
    //!   synthetic W16R2 8B T128 32-block stack.

    use super::*;
    use crate::private_block::shape::Shape;
    use crate::private_block::trained_block::{
        a19_proved_hook_for_tests, a20_export_seal_summary_for_tests, a22_lanes, a22_resident_export_seal_summary_for_tests, js, serve_stream, set_a22_digest_ahead_for_test, set_a22_lanes_for_test, stack_serve_for_tests, trained_stack_prove_command,
        trained_stack_verify_command, write_unverified_statement_files, A22LaneSetup, D55Proved, Resident, ServeCfg, ServeModel, ServeOutcome, TrainedLayer, D55_TEST_RECEIPT_FLAG, J,
    };
    use crate::private_block::ExpectedIo;
    use std::path::Path;
    use std::sync::{Arc, Mutex};

    /// [A22] the server's switches (and A19's / A20's) are the whole process's: the tests that
    /// SET them, or run a server, take A19's lock (one at a time)
    pub(super) fn a22_knobs() -> std::sync::MutexGuard<'static, ()> {
        a19_knobs()
    }

    /// **[A22] the D55 harness's synthetic stack as a SERVED model**: A19's synthetic load at
    /// startup (each layer a copy of the one block, its record hashed), and each request's
    /// private input the fixture's honest chain or (`"chain": "lie<k>"`) that chain with
    /// layer `k`'s reference output off by one word (the sealing pass's parity refusal)
    pub(super) struct A22Synth<'f> {
        fix: &'f A18Fix,
        layers: Vec<u32>,
        ctx: Digest,
    }

    impl<'f> A22Synth<'f> {
        pub(super) fn new(fix: &'f A18Fix, ctx: Digest) -> A22Synth<'f> {
            A22Synth { fix, layers: (0..fix.l as u32).collect(), ctx }
        }
    }

    impl ServeModel for A22Synth<'_> {
        type Input = Option<usize>;
        fn shape(&self) -> &Shape {
            &self.fix.sh
        }
        fn layers(&self) -> &[u32] {
            &self.layers
        }
        fn load_layer(&self, k: usize) -> Result<TrainedLayer, String> {
            let blk = self.fix.blk.clone();
            let record = LayerRecord::of_block(k as u32, &blk, vec![]);
            Ok(TrainedLayer { index: k as u32, manifest_sha256: [0; 32], blk, record, rope_note: String::new() })
        }
        fn seq(&self, lie: &Option<usize>, layer: u32) -> Result<(Vec<i16>, Vec<i16>), String> {
            let k = layer as usize;
            let mut out = self.fix.xs[k + 1].clone();
            if *lie == Some(k) {
                out[0] = out[0].wrapping_add(1);
            }
            Ok((self.fix.xs[k].clone(), out))
        }
        fn statement_of_records(&self, records: Vec<LayerRecord>) -> Result<TrainedModelStatement, String> {
            if records != self.fix.model.layers {
                return Err("A22 synthetic stack: the records are not the fixture's".into());
            }
            Ok(self.fix.model.clone())
        }
        fn run_shape(&self) -> Result<RunShape, String> {
            RunShape::new(self.fix.sh.clone(), self.fix.l, self.fix.run_profile)
        }
        fn context(&self) -> Result<Digest, String> {
            Ok(self.ctx)
        }
        fn variant(&self) -> &str {
            "a22-synthetic"
        }
        fn scope(&self) -> &'static str {
            "the D55 harness's synthetic stack (A22)"
        }
        fn opt_in(&self) -> D55OptIn {
            D55OptIn::unreviewed_prototype()
        }
        fn input_keys(&self) -> &'static [&'static str] {
            &["chain"]
        }
        fn input_of(&self, req: &J) -> Result<Option<usize>, String> {
            match req.get("chain").and_then(J::str).map_err(|e| format!("chain: {e}"))? {
                "honest" => Ok(None),
                s => s.strip_prefix("lie").and_then(|k| k.parse::<usize>().ok()).map(Some).ok_or_else(|| format!("chain: {s:?} is neither honest nor lie<k>")),
            }
        }
        fn write_statement(&self, p: &D55Proved, _out: &Path, unverified: &Path) -> Result<(), String> {
            write_unverified_statement_files(unverified, &p.expected_bytes(), &format!("{{\"a22_synthetic_statement_identity\": \"{}\"}}\n", p.identity_hex()), p.written())
        }
    }

    /// [A23] restores A23's switches to the environment's on drop (a test's end, or its panic)
    pub(super) struct A23Reset;

    impl Drop for A23Reset {
        fn drop(&mut self) {
            A23Set::default().apply();
        }
    }

    /// [A22] a server's settings for the tests
    pub(super) fn a22_cfg(workers: usize, budget: u64, setup: Option<A22LaneSetup>) -> ServeCfg {
        ServeCfg { workers, budget, test_receipt: true, lanes: a22_lanes(), lane_setup: setup }
    }

    /// [A22] `<out>.unverified-statement`
    pub(super) fn a22_unverified(out: &Path) -> std::path::PathBuf {
        out.with_file_name(format!("{}.unverified-statement", out.file_name().unwrap().to_string_lossy()))
    }

    /// [A22] a served synthetic request's receipt verified from its run directory as a
    /// verifier would: the statement rebuilt from the public model and the run's own endpoint
    /// policy (`<out>.unverified-statement/expected.bin`). Returns the frames' list.
    fn a22_verify_synth(fix: &A18Fix, ctx: Digest, out: &Path, workers: usize) -> Vec<(u64, String)> {
        let expected = ExpectedIo::from_bytes_at(&fix.sh, &std::fs::read(a22_unverified(out).join("expected.bin")).unwrap()).unwrap();
        let st = RunStatement::new_bound_from_digests(RunShape::new(fix.sh.clone(), fix.l, fix.run_profile).unwrap(), ctx, expected, vec![fix.blk.digest(); fix.l], &vec![(0, 0); fix.l], &fix.model).unwrap();
        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
        verify_run_with_forks_from_dir(&fr, &RepeatBlock::new(&fix.blk, fix.l), out, workers).unwrap_or_else(|e| panic!("{}: the served receipt does not verify: {e}", out.display()))
    }

    /// [A22] what one lane saw of one request: its index, the interior forks compared with
    /// whole forks (the head replayed first), the parts made, the parts alive after it, the
    /// forks parked or taken back whole, the generators and whether every fork was seeded
    #[derive(Clone, Debug, Default)]
    struct A22Seen {
        q: usize,
        compared: Option<usize>,
        made: usize,
        live: usize,
        parked: usize,
        generators: usize,
        seeded: bool,
    }

    /// [A22] a lane's per-request guard: the seeded generators and the part counter on the
    /// lane's thread while the request runs; on drop the proved hook is cleared and the
    /// counts are recorded
    struct A22Lane {
        q: usize,
        count: &'static A19Count,
        seen: Arc<Mutex<Vec<A22Seen>>>,
        proof: Arc<Mutex<Option<A22Seen>>>,
        _counting: A19Counting,
        _seeded: Option<SeededForks>,
    }

    impl Drop for A22Lane {
        fn drop(&mut self) {
            a19_proved_hook_for_tests(None);
            let mut s = self.proof.lock().unwrap().take().unwrap_or_default();
            s.q = self.q;
            s.made = self.count.made.load(Ordering::SeqCst);
            s.live = self.count.live.load(Ordering::SeqCst);
            self.seen.lock().unwrap().push(s);
        }
    }

    /// what a lane setup's proved hook does with a request's proof (its fork run, blocks,
    /// receipt): the number of interior forks it compared
    type A22Check = Arc<dyn Fn(&ForkRun<'_>, &dyn ForkBlocks, &ForkReceipt) -> usize + Send + Sync>;

    /// [A22] an I/O failure a lane setup injects into one request, after its proof (past its
    /// run header): its run directory made unwritable (the receipt write fails), or its
    /// statement directory taken by someone else (the statement files fail)
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum A22Fail {
        Write,
        Statement,
    }

    /// **[A22] the byte tests' lane setup**: on each request's lane, A13's seeded generators
    /// (when `seeded`), A19's part counter, and a proved hook that runs `check` on the proof
    /// (or, for a request named in `fail`, injects that failure after the run header); each
    /// request's counts go to `seen`
    fn a22_setup(seeded: bool, check: Option<A22Check>, fail: Vec<(usize, A22Fail)>, seen: Arc<Mutex<Vec<A22Seen>>>) -> A22LaneSetup {
        Arc::new(move |q: usize, out: &Path| -> Box<dyn std::any::Any> {
            let count: &'static A19Count = Box::leak(Box::default());
            let proof: Arc<Mutex<Option<A22Seen>>> = Arc::new(Mutex::new(None));
            let (p2, check, out) = (proof.clone(), check.clone(), out.to_path_buf());
            let fail = fail.iter().find(|(f, _)| *f == q).map(|(_, x)| *x);
            a19_proved_hook_for_tests(Some(Box::new(move |fr: &ForkRun<'_>, blocks: &dyn ForkBlocks, rc: &ForkReceipt, fs: &ForkStats| {
                match fail {
                    Some(A22Fail::Write) => {
                        use std::os::unix::fs::PermissionsExt;
                        std::fs::set_permissions(&out, std::fs::Permissions::from_mode(0o555)).unwrap();
                    }
                    Some(A22Fail::Statement) => {
                        let u = a22_unverified(&out);
                        std::fs::create_dir(&u).unwrap();
                        std::fs::write(u.join("someone-else.txt"), b"not the server's").unwrap();
                    }
                    None => {}
                }
                let compared = if fail.is_some() { None } else { check.as_ref().map(|c| c(fr, blocks, rc)) };
                *p2.lock().unwrap() = Some(A22Seen { compared, parked: fs.ahead_parked + fs.ahead_taken_back, generators: fs.generators, seeded: fs.fork_hooks.iter().all(|h| h.seeded == Some(A18_SEED)), ..A22Seen::default() });
            })));
            Box::new(A22Lane { q, count, seen: seen.clone(), proof, _counting: A19Counting::on(count), _seeded: seeded.then(|| SeededForks::on(A18_SEED, a18_seeded)) })
        })
    }

    /// [A22] the field `key`'s string value in a JSON line
    fn a22_field(line: &str, key: &str) -> Option<String> {
        let j = crate::private_block::trained_block::parse_json(line.as_bytes()).ok()?;
        j.opt(key).and_then(|v| v.str().ok()).map(str::to_string)
    }

    /// [A22] the turns' order and bound in a stream's outcomes: every request that entered the
    /// sealing turn entered it in request order, every request that entered the prover entered
    /// it in request order, and (at `lanes` lanes) no more than `lanes` requests were between
    /// their sealing turn and their result at once
    fn a22_turns_hold(outs: &[ServeOutcome], lanes: usize) -> String {
        let entered: Vec<(usize, f64)> = outs.iter().filter(|o| o.at[1].is_finite()).map(|o| (o.q, o.at[1])).collect();
        assert!(entered.windows(2).all(|w| w[0].1 <= w[1].1), "the sealing turn was not taken in request order: {entered:?}");
        let proving: Vec<(usize, f64, f64)> = outs.iter().filter(|o| o.at[3].is_finite()).map(|o| (o.q, o.at[3], o.at[4])).collect();
        assert!(proving.windows(2).all(|w| w[0].2 <= w[1].1), "two requests held the prover at once, or out of order: {proving:?}");
        for o in outs.iter().filter(|o| o.at[1].is_finite()) {
            let t = o.at[1];
            let inside = outs.iter().filter(|p| p.at[1].is_finite() && p.at[1] <= t && t < p.at[5]).count();
            assert!(inside <= lanes, "{inside} requests were between their sealing turn and their result at {t:.3} s ({lanes} lanes)");
        }
        format!("{} requests entered the sealing turn and {} the prover, each in request order; at most {lanes} held at once", entered.len(), proving.len())
    }

    // ------------------------------------------------------------------ the R13 rung through the export loader

    /// **[A22] `stack-serve` on a 4-layer R13 export** (see the module comment): the stream,
    /// its refusals, the bytes against `stack-prove`, fresh randomness, and A19's checks with
    /// seeded generators. `workers`: the D55 fork workers.
    fn a22_check_export(tag: &str, workers: usize) -> Vec<String> {
        a22_check_export_at(tag, workers, A23Set::default())
    }

    /// [A23] the switches A23 adds, as one test sets them (`None`: as the environment says)
    #[derive(Clone, Copy, Debug, Default)]
    pub(super) struct A23Set {
        pub(super) share: Option<bool>,
        pub(super) checked: Option<bool>,
    }

    impl A23Set {
        pub(super) fn apply(self) {
            crate::private_block::trained_block::set_a23_share_for_test(self.share);
            crate::private_block::trained_block::set_a23_checked_for_test(self.checked);
        }
        /// whether a request's fork run takes every shared block's startup pass: the
        /// switches IN FORCE (after [`A23Set::apply`]; `None` is the environment's or the
        /// default, which D74 made on for `HL_A23_CHECKED`)
        fn all_checked(self) -> bool {
            let _ = self;
            crate::private_block::trained_block::a23_share() && crate::private_block::trained_block::a23_checked()
        }
    }

    /// [`a22_check_export`] with A23's switches `a23` in force (set under the knobs' lock)
    pub(super) fn a22_check_export_at(tag: &str, workers: usize, a23: A23Set) -> Vec<String> {
        let _k = a22_knobs();
        a23.apply();
        let _reset = A23Reset;
        let s = |v: &[&str]| -> Vec<String> { v.iter().map(|x| x.to_string()).collect() };
        let root = scratch(&format!("a22-export-{tag}"));
        let ex_dir = root.join("export");
        let l = write_r13_multi_layer_export(&ex_dir, 4, true, None);
        assert!(l >= 3, "the R13 export holds {l} layers; the interior-fork comparison needs 3 or more");
        let bad = root.join("export-bad");
        write_r13_multi_layer_export(&bad, l, false, Some(1));
        let vc = crate::private_block::trained_block_tests::verifier_copy(&ex_dir);
        let (exd, vcd, ns) = (ex_dir.display().to_string(), vc.display().to_string(), workers.to_string());
        let mut lines = Vec::new();
        // ---- stack-prove once, the reference
        let sp = root.join("stack-prove-run");
        assert_eq!(trained_stack_prove_command(&s(&["--export", &exd, "--seq", "public", "--out", &sp.display().to_string(), "--d55-workers", &ns, D55_TEST_RECEIPT_FLAG])), 0, "stack-prove --d55-workers failed");
        let sp_stmt = std::fs::read_to_string(a22_unverified(&sp).join("statement.json")).unwrap();
        let sp_segs = std::fs::read_to_string(a22_unverified(&sp).join("segments.json")).unwrap();
        let id = sp_stmt.split("\"trained_statement_identity\": \"").nth(1).unwrap().split('"').next().unwrap().to_string();
        let sp_bytes: u64 = std::fs::read_dir(&sp).unwrap().map(|e| e.unwrap()).filter(|e| e.file_name().to_string_lossy().starts_with("d55-")).map(|e| e.metadata().unwrap().len()).sum();
        // ---- the sealing pass, every word: stack-prove's model against the server's resident one
        for budget in [u64::MAX, 0] {
            for dig in [false, true] {
                set_a22_digest_ahead_for_test(Some(dig));
                let (a, _) = a20_export_seal_summary_for_tests(&ex_dir, "public", budget).unwrap();
                let (b, _) = a22_resident_export_seal_summary_for_tests(&ex_dir, "public", budget).unwrap();
                set_a22_digest_ahead_for_test(None);
                assert_eq!(a, b, "budget {budget}, digests ahead {dig}: the server's sealing pass is not stack-prove's");
            }
        }
        lines.push("the server's sealing pass (resident model, the request's sequence) = stack-prove's, every record, digest, sealed plane, endpoint and kept witness, at budgets everything and nothing, digests ahead off and on".to_string());
        // ---- the stream
        let occupied = root.join("occupied");
        std::fs::create_dir(&occupied).unwrap();
        std::fs::write(occupied.join("sentinel.txt"), b"not the server's").unwrap();
        let run = |i: usize| root.join(format!("run-{i}"));
        let req = |out: &Path, input: &str| format!("{{\"out\":{},{input}}}", js(&out.display().to_string()));
        let bad_seq = format!("\"seq_dir\":{}", js(&bad.join("seq_public").display().to_string()));
        let requests = vec![
            format!("{{\"id\":\"zero\",\"out\":{},\"seq\":\"public\"}}", js(&run(0).display().to_string())),
            req(&run(1), &bad_seq),
            req(&occupied, "\"seq\":\"public\""),
            String::new(),
            req(&run(3), "\"seq\":\"public\""),
            req(&run(4), "\"seq\":\"public\""),
            "this is not a request".to_string(),
            req(&run(0), "\"seq\":\"public\""),
            req(&run(7), "\"seq\":\"public\""),
            req(&run(8), "\"seq\":\"public\""),
            req(&run(9), "\"seq\":\"public\""),
        ];
        let seen: Arc<Mutex<Vec<A22Seen>>> = Default::default();
        // request 4 (the fifth non-blank line): its run directory unwritable after the proof;
        // request 8: its statement directory taken by someone else after the proof
        let fails = vec![(4, A22Fail::Write), (8, A22Fail::Statement)];
        let (emitted, outs) = stack_serve_for_tests(&s(&["--export", &exd, "--d55-workers", &ns, D55_TEST_RECEIPT_FLAG]), requests, Some(a22_setup(false, None, fails, seen.clone()))).unwrap_or_else(|e| panic!("the server did not start: {e}"));
        assert_eq!(outs.len(), 10, "one outcome per non-blank request line");
        let want = ["proved", "refused", "refused", "proved", "refused", "bad-request", "refused", "proved", "refused", "proved"];
        for (o, w) in outs.iter().zip(want) {
            assert_eq!(o.status, w, "request {}: {:?}", o.q, o.detail);
        }
        assert!(emitted[0].contains("\"event\":\"serve-start\"") && emitted[0].contains(&id), "the start line: {}", emitted[0]);
        assert!(emitted.last().unwrap().contains("\"event\":\"serve-end\",\"requests\":10,\"proved\":4,\"refused\":5,\"bad_requests\":1"), "the end line: {}", emitted.last().unwrap());
        assert_eq!(emitted.len(), 12, "the start line, one line per request, the end line");
        for l in &emitted {
            crate::private_block::trained_block::parse_json(l.as_bytes()).unwrap_or_else(|e| panic!("an emitted line is not JSON ({e}): {l}"));
        }
        for (k, o) in outs.iter().enumerate() {
            assert_eq!(o.q, k);
            assert_eq!(emitted[k + 1], o.line, "the result lines are not in request order");
        }
        // the refusals: the constant line, the detail private, nothing created
        let detail = |q: usize| outs[q].detail.clone().unwrap_or_default();
        assert!(detail(1).contains("layer 1") && detail(1).contains("before the run header; ruling H-1"), "request 1: not layer 1's parity refusal: {}", detail(1));
        assert!(detail(2).contains("exists; the run directory must be new"), "request 2: {}", detail(2));
        assert!(detail(4).starts_with("prove_run:") && detail(4).contains("(the incomplete run directory was removed)"), "request 4: not a failure after the header that removed its run: {}", detail(4));
        assert!(detail(6).contains("earlier request of this stream"), "request 6: {}", detail(6));
        assert!(detail(8).contains("(the incomplete run directory was removed)"), "request 8: not a statement failure that removed its run: {}", detail(8));
        for q in [1usize, 2, 4, 6, 8] {
            assert_eq!(outs[q].line, format!("{{\"event\":\"served\",\"request\":{q},\"id\":null,\"status\":\"refused\",\"command\":\"stack-serve\",\"error\":\"refused\",\"detail\":\"owner-private\"}}"), "request {q}: the refusal line is not the constant one");
            assert!(!outs[q].line.contains(&detail(q)));
        }
        assert!(outs[5].line.contains("\"status\":\"bad-request\""));
        for p in [run(1), run(4)] {
            assert!(!p.exists() && !a22_unverified(&p).exists(), "{}: a refused or failed request left a run directory or a statement", p.display());
        }
        assert_eq!(crate::private_block::run_sink::dir_entry_names(&occupied).unwrap(), vec!["sentinel.txt".to_string()], "the existing directory was touched");
        assert!(seen.lock().unwrap().iter().all(|s| s.live == 0), "a request left a part alive");
        assert_eq!(std::fs::read(occupied.join("sentinel.txt")).unwrap(), b"not the server's");
        assert!(!run(8).exists(), "request 8: its run directory was left after its statement failed");
        assert_eq!(crate::private_block::run_sink::dir_entry_names(&a22_unverified(&run(8))).unwrap(), vec!["someone-else.txt".to_string()], "request 8: the statement directory someone else made was touched");
        lines.push(format!("a stream of 11 lines (10 requests): proved, refused (layer 1's parity, before the run header), refused (an existing run directory, untouched), proved, refused (the receipt write failed after the run header; its run directory removed), bad-request, refused (a run directory an earlier request named), proved, refused (its statement directory taken after its proof; its run directory removed, the other directory untouched), proved; the results in request order; {}", a22_turns_hold(&outs, a22_lanes())));
        // the proved requests: stack-verify, the bytes against stack-prove, fresh randomness
        let mut frames: Vec<Vec<Vec<u8>>> = Vec::new();
        let mut policies: Vec<Vec<u8>> = Vec::new();
        for q in [0usize, 3, 7, 9] {
            let out = outs[q].out.clone().unwrap();
            let line = &outs[q].line;
            assert_eq!(a22_field(line, "statement_identity").as_deref(), Some(id.as_str()), "request {q}: the statement identity is not stack-prove's");
            assert!(out.join(D55_TEST_RECEIPT_MARKER_FILE).exists(), "request {q}: no not-for-publication marker");
            let stmt = std::fs::read_to_string(a22_unverified(&out).join("statement.json")).unwrap();
            let segs = std::fs::read_to_string(a22_unverified(&out).join("segments.json")).unwrap();
            let no_policy = |t: &str| t.lines().filter(|l| !l.contains("\"expected_io\"")).collect::<Vec<_>>().join("\n");
            assert_eq!(no_policy(&stmt), no_policy(&sp_stmt), "request {q}: the statement (but its endpoint policy) is not stack-prove's");
            assert_ne!(stmt, sp_stmt, "request {q}: the endpoint policy is stack-prove's own (the randomness was reused)");
            let shape = |t: &str| t.lines().map(|l| l.split("\"sha256\"").next().unwrap().to_string()).collect::<Vec<_>>();
            assert_eq!(shape(&segs), shape(&sp_segs), "request {q}: the frames' names and lengths are not stack-prove's");
            let p = outs[q].proved.as_ref().unwrap();
            assert_eq!(p.receipt_bytes, sp_bytes, "request {q}: the receipt's size is not stack-prove's");
            // [A23] with the blocks shared and the startup checks taken, every block's CS-1 /
            // CS-4 record is its startup pass; otherwise none is
            assert_eq!(p.times.startup_checked, if a23.all_checked() { l } else { 0 }, "request {q}: the startup passes taken ({a23:?})");
            assert_eq!(trained_stack_verify_command(&s(&["--export", &vcd, "--artifact", &out.display().to_string(), "--expect-statement", &id, "--d55-workers", &ns])), 0, "request {q}: the fresh stack-verify refused the served receipt");
            let fr_files: Vec<Vec<u8>> = d55_file_names(l).iter().map(|n| std::fs::read(out.join(n)).unwrap()).collect();
            frames.push(fr_files);
            policies.push(std::fs::read(out.join("statement").join("expected.bin")).unwrap());
        }
        // requests 0, 3, 7 and 9 are the same input: no endpoint commitment, boundary root, fork or tail byte-string in common
        for a in 0..policies.len() {
            for b in a + 1..policies.len() {
                assert_ne!(policies[a], policies[b], "two requests on the same input share their endpoint commitments");
                for (k, (x, y)) in frames[a].iter().zip(&frames[b]).enumerate() {
                    assert_ne!(x, y, "two requests on the same input share frame {k}");
                }
            }
        }
        lines.push(format!("4 proved requests on the same input ({a23:?}): each verified by a fresh stack-verify; statement identity {} = stack-prove's; statement.json = stack-prove's but its expected_io; segments.json's names and lengths = stack-prove's; receipt {sp_bytes} B = stack-prove's; marker present; startup passes taken {}; no two share their endpoint commitments, head (boundary roots), any fork frame or the tail", &id[..16], if a23.all_checked() { l } else { 0 }));
        // ---- A19's checks with seeded generators on the lanes: the head replays, interior forks = whole forks
        let exd2 = ex_dir.clone();
        let check: A22Check = Arc::new(move |fr: &ForkRun<'_>, blocks: &dyn ForkBlocks, rc: &ForkReceipt| {
            let ex = TrainedExport::load(&exd2).unwrap();
            let sh = &fr.st.rs.sh;
            let (mut x, _) = ex.load_seq(sh, "public", 0).unwrap();
            let (mut ws, mut planes) = (Vec::new(), Vec::new());
            for k in 0..fr.st.rs.l {
                let w = witness::build_for_block(&fr.st.stage_shape(k).unwrap(), blocks.get(k).unwrap(), &x).unwrap();
                let out = w.output().unwrap();
                x = unpad(sh, &out);
                if k + 1 < fr.st.rs.l {
                    planes.push(out);
                }
                ws.push(w);
            }
            a19_interior_forks_whole(fr, blocks, &planes, &|k| ws[k].clone(), rc)
        });
        for (window, dig) in [(0usize, false), (2, false), (0, true), (l, true)] {
            set_ahead_for_test(Some(window), Some(2), Some(2));
            set_a22_digest_ahead_for_test(Some(dig));
            let seen: Arc<Mutex<Vec<A22Seen>>> = Default::default();
            let outs_dir = root.join(format!("seeded-w{window}-d{}", u8::from(dig)));
            std::fs::create_dir(&outs_dir).unwrap();
            let reqs: Vec<String> = (0..3).map(|i| if i == 1 { req(&outs_dir.join("run-1"), &bad_seq) } else { req(&outs_dir.join(format!("run-{i}")), "\"seq\":\"public\"") }).collect();
            let (_, outs) = stack_serve_for_tests(&s(&["--export", &exd, "--d55-workers", &ns, D55_TEST_RECEIPT_FLAG]), reqs, Some(a22_setup(true, Some(check.clone()), Vec::new(), seen.clone()))).unwrap();
            set_ahead_for_test(None, None, None);
            set_a22_digest_ahead_for_test(None);
            assert_eq!(outs.iter().map(|o| o.status).collect::<Vec<_>>(), ["proved", "refused", "proved"], "window {window}, digests ahead {dig}");
            let mut seen = seen.lock().unwrap().clone();
            seen.sort_by_key(|s| s.q);
            for s in &seen {
                assert_eq!(s.live, 0, "window {window}: request {} left a part alive", s.q);
                if s.q == 1 {
                    assert!(s.compared.is_none(), "the refused request reached its proof");
                } else {
                    assert_eq!(s.compared, Some(l - 2), "window {window}: request {}'s interior forks", s.q);
                    assert!(s.seeded && s.generators == l + 1, "window {window}: request {}'s forks did not hold the seeded switch", s.q);
                    assert_eq!(s.parked, window.min(l), "window {window}: request {}'s forks parked", s.q);
                }
            }
            for q in [0usize, 2] {
                assert_eq!(trained_stack_verify_command(&s(&["--export", &vcd, "--artifact", &outs[q].out.clone().unwrap().display().to_string(), "--expect-statement", &id, "--d55-workers", &ns])), 0, "seeded window {window}: request {q} does not verify");
            }
            lines.push(format!("seeded lanes, window {window}, digests ahead {dig}: proved, refused (parts made {}, alive 0), proved; each verified by a fresh stack-verify; head = the replayed commit phase; {} interior forks = those forks proved whole, per request; forks parked = the window's", seen[1].made, l - 2));
        }
        std::fs::remove_dir_all(&root).unwrap();
        lines
    }

    /// **[A22] `stack-serve` on the R13 rung through the export loader, on the CPU** (in the suite)
    #[test]
    fn a22_the_server_proves_the_r13_export_as_stack_prove_does_and_carries_on_after_every_refusal() {
        for line in a22_check_export("cpu", 2) {
            eprintln!("A22-EXPORT {line}");
        }
    }

    /// **[A22] the same on the Metal device**: toggles `HL_GPU` in-process, so it is ignored
    /// and run alone by name
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    #[ignore = "A22: toggles HL_GPU in-process; run alone by name on a Mac"]
    fn a22_the_server_proves_the_r13_export_as_stack_prove_does_and_carries_on_after_every_refusal_on_the_device() {
        std::env::set_var("HL_GPU", "1");
        let before = crate::gpu::metal_sumcheck_stats().1;
        let lines = a22_check_export("metal", 3);
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        std::env::remove_var("HL_GPU");
        for line in lines {
            eprintln!("A22-EXPORT (Metal) {line}");
        }
        assert!(ran > 0.0, "no sumcheck round ran on the device");
    }

    // ------------------------------------------------------------------ the synthetic stack

    /// **[A22] the resident synthetic stack served** at each `(window, lanes, digests ahead)`,
    /// seeded: honest, lie at layer 1, honest, honest; each receipt verifies from its run
    /// directory, its head replays and its interior forks equal whole forks; the refused
    /// request drops every part; the turns keep their order.
    fn a22_check_synth(fixa: &Arc<A18Fix>, workers: usize, arms: &[(usize, usize, bool)]) -> Vec<String> {
        a22_check_synth_at(fixa, workers, u64::MAX, A23Set::default(), arms)
    }

    /// [`a22_check_synth`] at the witness budget `budget` (0: every witness rebuilt in the
    /// fork run, beside the next request's sealing pass) with A23's switches `a23` in force
    pub(super) fn a22_check_synth_at(fixa: &Arc<A18Fix>, workers: usize, budget: u64, a23: A23Set, arms: &[(usize, usize, bool)]) -> Vec<String> {
        let _k = a22_knobs();
        a23.apply();
        let _reset = A23Reset;
        let fix: &A18Fix = fixa;
        let l = fix.l;
        let ctx: Digest = [122; 32];
        let model = A22Synth::new(fix, ctx);
        let res = Resident::start(&model).unwrap();
        assert_eq!(res.identity(), fix.model.identity(), "the resident model's statement is not the fixture's");
        let root = scratch("a22-synth");
        let check: A22Check = {
            let f = fixa.clone();
            Arc::new(move |fr: &ForkRun<'_>, blocks: &dyn ForkBlocks, rc: &ForkReceipt| a19_interior_forks_whole(fr, blocks, &f.planes, &|k| f.witness(k), rc))
        };
        let mut lines = Vec::new();
        for (i, &(window, lanes, dig)) in arms.iter().enumerate() {
            set_ahead_for_test(Some(window), Some(2), Some(2));
            set_a22_lanes_for_test(Some(lanes));
            set_a22_digest_ahead_for_test(Some(dig));
            let seen: Arc<Mutex<Vec<A22Seen>>> = Default::default();
            let dir = root.join(format!("arm-{i}"));
            std::fs::create_dir(&dir).unwrap();
            let chains = ["honest", "lie1", "honest", "honest"];
            let reqs: Vec<String> = chains.iter().enumerate().map(|(q, c)| format!("{{\"out\":{},\"chain\":\"{c}\"}}", js(&dir.join(format!("run-{q}")).display().to_string()))).collect();
            let cfg = a22_cfg(workers, budget, Some(a22_setup(true, Some(check.clone()), Vec::new(), seen.clone())));
            let outs = serve_stream(&res, &cfg, reqs.into_iter(), &mut |_| {});
            set_ahead_for_test(None, None, None);
            set_a22_lanes_for_test(None);
            set_a22_digest_ahead_for_test(None);
            assert_eq!(outs.iter().map(|o| o.status).collect::<Vec<_>>(), ["proved", "refused", "proved", "proved"], "window {window} lanes {lanes}: {:?}", outs.iter().map(|o| o.detail.clone()).collect::<Vec<_>>());
            assert!(outs[1].detail.as_deref().unwrap_or("").contains("before the run header; ruling H-1"), "the lie's refusal: {:?}", outs[1].detail);
            assert!(!dir.join("run-1").exists() && !a22_unverified(&dir.join("run-1")).exists(), "the refused request left a run directory or a statement");
            let mut seen = seen.lock().unwrap().clone();
            seen.sort_by_key(|s| s.q);
            // [A23] at budget 0 nothing is kept or parked: every witness is rebuilt in the fork run
            let parked = if budget == 0 { 0 } else { window.min(l) };
            for s in &seen {
                assert_eq!(s.live, 0, "window {window} lanes {lanes}: request {} left a part alive", s.q);
                if s.q != 1 {
                    assert_eq!(s.compared, Some(l.saturating_sub(2)), "window {window} lanes {lanes}: request {}'s interior forks", s.q);
                    assert!(s.seeded && s.generators == l + 1);
                    assert_eq!(s.parked, parked, "window {window} lanes {lanes}: request {}'s forks parked", s.q);
                }
            }
            let mut rebuilt = 0usize;
            for q in [0usize, 2, 3] {
                let seen_frames = a22_verify_synth(fix, ctx, outs[q].out.as_ref().unwrap(), 2);
                let p = outs[q].proved.as_ref().unwrap();
                assert_eq!(seen_frames.len(), l + 2);
                assert_eq!(seen_frames.iter().map(|(n, _)| *n).sum::<u64>(), p.receipt_bytes, "request {q}: the receipt's size");
                assert_eq!(p.times.startup_checked, if a23.all_checked() { l } else { 0 }, "request {q}: the startup passes taken ({a23:?})");
                if budget == 0 {
                    assert_eq!(p.times.rebuilt, l, "request {q}: at budget 0 every witness is rebuilt");
                }
                rebuilt += p.times.rebuilt;
            }
            lines.push(format!("window {window}, lanes {lanes}, digests ahead {dig}, budget {budget}, {a23:?}: honest, lie1 (refused before the run header, {} parts made, 0 alive, nothing created), honest, honest: each receipt verified from its run directory ({} B); head = the replayed commit phase; {} interior forks = those forks proved whole; {} witnesses rebuilt in the fork runs; startup passes taken {} a request; {}", seen[1].made, outs[0].proved.as_ref().unwrap().receipt_bytes, l.saturating_sub(2), rebuilt, if a23.all_checked() { l } else { 0 }, a22_turns_hold(&outs, lanes)));
        }
        std::fs::remove_dir_all(&root).unwrap();
        lines
    }

    /// **[A22] the resident synthetic W16R2 rung served, on the CPU** (in the suite)
    #[test]
    fn a22_the_resident_synthetic_rung_stream_replays_with_the_window_off_and_on() {
        let fix = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4));
        for line in a22_check_synth(&fix, 2, &[(0, 2, false), (2, 2, false), (4, 2, true), (0, 1, false), (1, 3, true)]) {
            eprintln!("A22-SYNTH {line}");
        }
    }

    /// **[A22] the same on the Metal device** (ignored; run alone by name)
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    #[ignore = "A22: toggles HL_GPU in-process; run alone by name on a Mac"]
    fn a22_the_resident_synthetic_rung_stream_replays_with_the_window_off_and_on_on_the_device() {
        let fix = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4));
        std::env::set_var("HL_GPU", "1");
        let before = crate::gpu::metal_sumcheck_stats().1;
        let lines = a22_check_synth(&fix, 3, &[(0, 2, false), (2, 2, false), (4, 2, true), (0, 1, true)]);
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        std::env::remove_var("HL_GPU");
        for line in lines {
            eprintln!("A22-SYNTH (Metal) {line}");
        }
        assert!(ran > 0.0, "no sumcheck round ran on the device");
    }

    // ------------------------------------------------------------------ [A35] the commit phase ahead

    /// **[A35] the commit phase made before the prover turn gives the same words**: the
    /// resident synthetic stack served, seeded, at each `(window, lanes)`, with
    /// `HL_A35_BOUNDS_AHEAD` off and then on (honest, lie at layer 1, honest, honest). In both:
    /// every receipt verifies from its run directory, its head is the replayed commit phase
    /// (byte for byte), its interior forks equal those forks proved whole (byte for byte), the
    /// refused request leaves nothing, the turns keep their order. Across the two: every
    /// request's boundary roots (the commit phase's committed words) are byte-identical and
    /// every receipt has the same size. The placement is checked from the clocks: off, the
    /// commit phase is inside the prover turn and nothing waits inside the call; on, it is
    /// between the sealing side and the prover turn. A request's endpoint commitments are the
    /// operating system's and have no seeded form, so two requests' whole receipts differ;
    /// every word the seeded generators fix is compared.
    fn a35_check_synth(fixa: &Arc<A18Fix>, workers: usize, arms: &[(usize, usize)]) -> Vec<String> {
        use crate::private_block::trained_block::set_a35_bounds_ahead_for_test;
        let _k = a22_knobs();
        let fix: &A18Fix = fixa;
        let l = fix.l;
        let ctx: Digest = [135; 32];
        let model = A22Synth::new(fix, ctx);
        let res = Resident::start(&model).unwrap();
        let root = scratch("a35-synth");
        let heads: Arc<Mutex<Vec<Vec<Digest>>>> = Default::default();
        let check: A22Check = {
            let (f, heads) = (fixa.clone(), heads.clone());
            Arc::new(move |fr: &ForkRun<'_>, blocks: &dyn ForkBlocks, rc: &ForkReceipt| {
                let binding = fr.transcript().unwrap().state();
                let (roots, _) = fw::decode_head(&rc.head, &binding, fr.st.rs.l).unwrap();
                heads.lock().unwrap().push(roots);
                a19_interior_forks_whole(fr, blocks, &f.planes, &|k| f.witness(k), rc)
            })
        };
        let mut lines = Vec::new();
        for (i, &(window, lanes)) in arms.iter().enumerate() {
            let mut bytes: Vec<Vec<u64>> = Vec::new();
            for ba in [false, true] {
                set_ahead_for_test(Some(window), Some(2), Some(2));
                set_a22_lanes_for_test(Some(lanes));
                set_a35_bounds_ahead_for_test(Some(ba));
                let seen: Arc<Mutex<Vec<A22Seen>>> = Default::default();
                let dir = root.join(format!("arm-{i}-ba{}", u8::from(ba)));
                std::fs::create_dir(&dir).unwrap();
                let chains = ["honest", "lie1", "honest", "honest"];
                let reqs: Vec<String> = chains.iter().enumerate().map(|(q, c)| format!("{{\"out\":{},\"chain\":\"{c}\"}}", js(&dir.join(format!("run-{q}")).display().to_string()))).collect();
                let cfg = a22_cfg(workers, u64::MAX, Some(a22_setup(true, Some(check.clone()), Vec::new(), seen.clone())));
                let outs = serve_stream(&res, &cfg, reqs.into_iter(), &mut |_| {});
                set_ahead_for_test(None, None, None);
                set_a22_lanes_for_test(None);
                set_a35_bounds_ahead_for_test(None);
                let what = format!("window {window} lanes {lanes} bounds ahead {ba}");
                assert_eq!(outs.iter().map(|o| o.status).collect::<Vec<_>>(), ["proved", "refused", "proved", "proved"], "{what}: {:?}", outs.iter().map(|o| o.detail.clone()).collect::<Vec<_>>());
                assert!(outs[1].detail.as_deref().unwrap_or("").contains("before the run header; ruling H-1"), "{what}: the lie's refusal: {:?}", outs[1].detail);
                assert!(!dir.join("run-1").exists() && !a22_unverified(&dir.join("run-1")).exists(), "{what}: the refused request left a run directory or a statement");
                let mut seen = seen.lock().unwrap().clone();
                seen.sort_by_key(|s| s.q);
                for s in seen.iter().filter(|s| s.q != 1) {
                    assert_eq!(s.live, 0, "{what}: request {} left a part alive", s.q);
                    assert_eq!(s.compared, Some(l.saturating_sub(2)), "{what}: request {}'s interior forks", s.q);
                    assert!(s.seeded && s.generators == l + 1, "{what}: request {}: seeded {} generators {}", s.q, s.seeded, s.generators);
                }
                let mut sizes = Vec::new();
                for q in [0usize, 2, 3] {
                    let frames = a22_verify_synth(fix, ctx, outs[q].out.as_ref().unwrap(), 2);
                    let p = outs[q].proved.as_ref().unwrap();
                    assert_eq!(frames.iter().map(|(n, _)| *n).sum::<u64>(), p.receipt_bytes, "{what}: request {q}: the receipt's size");
                    sizes.push(p.receipt_bytes);
                    let (fs, at) = (&p.times.fork, &outs[q].at);
                    assert!(fs.commit_s > 0.0 && fs.total_s.is_finite() && fs.total_s > 0.0, "{what}: request {q}: the call's clocks {fs:?}");
                    if ba {
                        assert!(at[3] - at[2] >= fs.commit_s, "{what}: request {q} entered the prover before its commit phase ended: {at:?}, commit {}", fs.commit_s);
                    } else {
                        assert_eq!(fs.turn_wait_s, 0.0, "{what}: request {q} waited inside the call");
                        assert!(at[4] - at[3] >= fs.commit_s, "{what}: request {q}'s commit phase was not inside its prover turn: {at:?}, commit {}", fs.commit_s);
                    }
                }
                bytes.push(sizes);
                lines.push(format!("{what}: honest, lie1 (refused before the run header), honest, honest: each receipt verified from its run directory ({} B); head = the replayed commit phase; {} interior forks = those forks proved whole; {}", outs[0].proved.as_ref().unwrap().receipt_bytes, l.saturating_sub(2), a22_turns_hold(&outs, lanes)));
                std::fs::remove_dir_all(&dir).unwrap();
            }
            assert_eq!(bytes[0], bytes[1], "window {window} lanes {lanes}: the receipts' sizes moved with the switch");
        }
        let heads = heads.lock().unwrap();
        assert_eq!(heads.len(), 6 * arms.len(), "a proved request was not checked");
        assert!(heads.iter().all(|r| r.len() == l - 1 && *r == heads[0]), "the boundary roots moved with the switch (or between requests)");
        lines.push(format!("the boundary roots of all {} proved requests, switch off and on, are byte-identical ({} roots each)", heads.len(), l - 1));
        std::fs::remove_dir_all(&root).unwrap();
        lines
    }

    /// **[A35] the commit phase ahead of the prover turn, on the CPU** (in the suite)
    #[test]
    fn a35_the_commit_phase_before_the_prover_turn_gives_the_same_words() {
        let fix = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4));
        for line in a35_check_synth(&fix, 2, &[(0, 2), (2, 2), (0, 1)]) {
            eprintln!("A35-SYNTH {line}");
        }
    }

    /// **[D101-T2] Part A (release before Phase 3 join) and Part B (shared W-slot fork pool)**
    /// exercised on a 2-lane stream with seeded generators: byte-identical head roots,
    /// interior forks, receipt sizes, and refusal parity across OFF (0, 0), Part A (1, 0),
    /// and Part A+B (1, 3), plus Part A turn-release timing and Part B slot-cap invariants.
    #[test]
    #[ignore = "D101-T2: toggles process-global D101 switches; run alone with --exact --ignored --test-threads=1"]
    fn d101_fork_turn_part_a_and_b_stream_parity() {
        use crate::private_block::trained_block::set_a35_bounds_ahead_for_test;
        let _k = a22_knobs();
        let fixa = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4));
        let fix: &A18Fix = &fixa;
        let l = fix.l;
        let ctx: Digest = [141; 32];
        let model = A22Synth::new(fix, ctx);
        let res = Resident::start(&model).unwrap();
        let root = scratch("d101-t2-stream");
        let heads: Arc<Mutex<Vec<Vec<Digest>>>> = Default::default();
        let check: A22Check = {
            let (f, heads) = (fixa.clone(), heads.clone());
            Arc::new(move |fr: &ForkRun<'_>, blocks: &dyn ForkBlocks, rc: &ForkReceipt| {
                let binding = fr.transcript().unwrap().state();
                let (roots, _) = fw::decode_head(&rc.head, &binding, fr.st.rs.l).unwrap();
                heads.lock().unwrap().push(roots);
                a19_interior_forks_whole(fr, blocks, &f.planes, &|k| f.witness(k), rc)
            })
        };

        let arms: &[(&str, bool, usize)] = &[
            ("off", false, 0),
            ("part_a", true, 0),
            ("part_a_b_w3", true, 3),
        ];
        let mut arm_sizes: Vec<Vec<u64>> = Vec::new();
        for &(label, rel, slots) in arms {
            set_ahead_for_test(Some(0), Some(2), Some(2));
            set_a22_lanes_for_test(Some(2));
            set_a35_bounds_ahead_for_test(Some(true));
            set_d101_release_before_join_for_test(Some(rel));
            set_d101_fork_slots_for_test(Some(slots));
            set_d101_fork_slot_threads_for_test(Some(2));
            reset_d101_fork_slot_stats_for_test();

            let seen: Arc<Mutex<Vec<A22Seen>>> = Default::default();
            let dir = root.join(label);
            std::fs::create_dir(&dir).unwrap();
            let chains = ["honest", "lie1", "honest", "honest"];
            let reqs: Vec<String> = chains
                .iter()
                .enumerate()
                .map(|(q, c)| format!("{{\"out\":{},\"chain\":\"{c}\"}}", js(&dir.join(format!("run-{q}")).display().to_string())))
                .collect();
            let cfg = a22_cfg(2, u64::MAX, Some(a22_setup(true, Some(check.clone()), Vec::new(), seen.clone())));
            let outs = serve_stream(&res, &cfg, reqs.into_iter(), &mut |_| {});

            let slot_stats = d101_fork_slot_stats();
            set_ahead_for_test(None, None, None);
            set_a22_lanes_for_test(None);
            set_a35_bounds_ahead_for_test(None);
            set_d101_release_before_join_for_test(None);
            set_d101_fork_slots_for_test(None);
            set_d101_fork_slot_threads_for_test(None);

            assert_eq!(
                outs.iter().map(|o| o.status).collect::<Vec<_>>(),
                ["proved", "refused", "proved", "proved"],
                "{label}: {:?}",
                outs.iter().map(|o| o.detail.clone()).collect::<Vec<_>>()
            );
            assert!(
                outs[1].detail.as_deref().unwrap_or("").contains("before the run header; ruling H-1"),
                "{label}: lie1 refusal: {:?}",
                outs[1].detail
            );
            assert!(
                !dir.join("run-1").exists() && !a22_unverified(&dir.join("run-1")).exists(),
                "{label}: refused request left a directory"
            );

            let mut seen = seen.lock().unwrap().clone();
            seen.sort_by_key(|s| s.q);
            for s in seen.iter().filter(|s| s.q != 1) {
                assert_eq!(s.live, 0, "{label}: request {} left a part alive", s.q);
                assert_eq!(s.compared, Some(l.saturating_sub(2)), "{label}: request {}'s interior forks", s.q);
                assert!(s.seeded && s.generators == l + 1, "{label}: request {} seeded/generators", s.q);
            }

            let mut sizes = Vec::new();
            for q in [0usize, 2, 3] {
                let frames = a22_verify_synth(fix, ctx, outs[q].out.as_ref().unwrap(), 2);
                let p = outs[q].proved.as_ref().unwrap();
                assert_eq!(frames.iter().map(|(n, _)| *n).sum::<u64>(), p.receipt_bytes, "{label}: request {q} size");
                sizes.push(p.receipt_bytes);
                let (fs, at) = (&p.times.fork, &outs[q].at);
                assert!(at[3].is_finite() && at[4].is_finite(), "{label}: request {q} turn stamps missing: {at:?}");
                if rel {
                    assert!(
                        at[5] - at[4] >= fs.join_s,
                        "{label}: request {q} did not release prover turn before Phase 3 join (at={at:?}, join_s={})",
                        fs.join_s
                    );
                }
            }

            if slots == 0 {
                // Exclusive prover turn (width 1) still holds strictly in OFF and Part A.
                let _ = a22_turns_hold(&outs, 2);
            } else {
                // Sealing turn stays strictly ordered; Part B routes all 3*l blocks through W slots.
                let entered: Vec<(usize, f64)> = outs.iter().filter(|o| o.at[1].is_finite()).map(|o| (o.q, o.at[1])).collect();
                assert!(entered.windows(2).all(|w| w[0].1 <= w[1].1), "{label}: sealing turn out of order: {entered:?}");
                assert_eq!(slot_stats.acquisitions, (3 * l) as u64, "{label}: expected 3*{l} slot acquisitions, got {slot_stats:?}");
                assert!(slot_stats.peak_active >= 1 && slot_stats.peak_active <= slots, "{label}: peak_active violated cap: {slot_stats:?}");
            }
            arm_sizes.push(sizes);
            std::fs::remove_dir_all(&dir).unwrap();
        }

        assert_eq!(arm_sizes[0], arm_sizes[1], "Part A moved receipt sizes");
        assert_eq!(arm_sizes[0], arm_sizes[2], "Part A+B moved receipt sizes");
        let heads = heads.lock().unwrap();
        assert_eq!(heads.len(), 3 * arms.len(), "every proved request must be checked");
        assert!(heads.iter().all(|r| r.len() == l - 1 && *r == heads[0]), "boundary roots drifted across D101 Target 2 modes");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// **[A35] the same on the Metal device** (ignored; run alone by name)
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    #[ignore = "A35: toggles HL_GPU in-process; run alone by name on a Mac"]
    fn a35_the_commit_phase_before_the_prover_turn_gives_the_same_words_on_the_device() {
        let fix = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4));
        std::env::set_var("HL_GPU", "1");
        let before = crate::gpu::metal_sumcheck_stats().1;
        let lines = a35_check_synth(&fix, 3, &[(0, 2), (2, 2)]);
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        std::env::remove_var("HL_GPU");
        for line in lines {
            eprintln!("A35-SYNTH (Metal) {line}");
        }
        assert!(ran > 0.0, "no sumcheck round ran on the device");
    }

    /// **[A22] the 8B synthetic block served on the device** (ignored: a few GB): the resident
    /// 8B stack (`L` = `HL_A22_8B_L`, default 4) at window 0 and the digests ahead off and on
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    #[ignore = "A22: the 8B synthetic block; heavy, guarded, alone, HL_PB_ORACLE=0"]
    fn a22_the_resident_8b_stream_replays() {
        let l: usize = env_or("HL_A22_8B_L", 4usize).max(3);
        let fix = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_8B_T128_H24, l));
        std::env::set_var("HL_GPU", "1");
        let lines = a22_check_synth(&fix, 3, &[(0, 2, false), (0, 2, true)]);
        std::env::remove_var("HL_GPU");
        for line in lines {
            eprintln!("A22-8B {line}");
        }
    }

    // ------------------------------------------------------------------ CS-6 with the digests ahead

    /// **[A22] CS-6 takes a digest kept with its block, and refuses a wrong one by name**
    /// (in the suite): at the W16R2 rung, the fork run over `SealedBlocks` whose blocks were
    /// put with their own digests proves and verifies; with one block's kept digest wrong,
    /// the prover's preflight refuses by CS-6's name before anything is absorbed
    #[test]
    fn a22_cs6_takes_the_digest_kept_with_its_block_and_refuses_a_wrong_one() {
        let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 3);
        let l = fix.l;
        let put = |wrong: Option<usize>| {
            let b = SealedBlocks::new(l);
            for k in 0..l {
                let blk = fix.blk.clone();
                let d = if wrong == Some(k) { [9u8; 32] } else { blk.digest() };
                b.put_digested(k, blk, d).unwrap();
            }
            b
        };
        let blocks = put(None);
        assert_eq!(blocks.digest_of(1).unwrap(), fix.blk.digest());
        let (st, owners) = fix.statement(201);
        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
        let (rc, _) = prove_run_with_forks(&fr, &blocks, &mut fix.whole(), owners, 2).expect("the fork run over digested blocks proves");
        verify_run_with_forks(&fr, &RepeatBlock::new(&fix.blk, l), &rc, 2).expect("and verifies");
        let wrong = put(Some(1));
        let (st, owners) = fix.statement(202);
        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
        let e = prove_run_with_forks(&fr, &wrong, &mut fix.whole(), owners, 2).err().expect("A WRONG KEPT DIGEST PASSED CS-6");
        assert!(e.contains("CS-6") || e.contains("statement"), "not CS-6's refusal: {e}");
        let plain = SealedBlocks::new(l);
        for k in 0..l {
            plain.put(k, fix.blk.clone()).unwrap();
        }
        assert_eq!(plain.digest_of(2).unwrap(), fix.blk.digest(), "a block put without its digest is hashed");
        eprintln!("A22-CS6 a fork run over blocks kept with their own digests proves and verifies; a wrong kept digest is refused by the preflight: {e}");
    }

    // ------------------------------------------------------------------ THE A/B

    /// [A22] one arm of the A/B: `serve<R>` (production's server stream of R requests) or
    /// `harness<R>` (the D55 harness's stream, H124d), and its modifiers: A18's window words
    /// (`noahead`, `ahead<W>`, ...), `dig0` / `dig1` (the digests ahead), `lanes<k>`
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[derive(Clone, Debug)]
    struct A22Arm {
        harness: bool,
        r: usize,
        a18: A18Arm,
        dig: Option<bool>,
        lanes: Option<usize>,
        /// [A23] `share0` / `share1` (the shared resident blocks), `chk0` / `chk1` (the
        /// startup checks), `seal<t>` (the sealing pool's threads; `seal0` the global pool)
        a23: A23Set,
        seal: Option<usize>,
        /// [A35] `ba0` / `ba1`: the commit phase before the prover turn (`HL_A35_BOUNDS_AHEAD`);
        /// default ON since 2026-11-20, accepted on second reads by Sol (18:32Z) and Antigravity
        /// (22:16Z): an arm with no `ba` word runs with it on, `ba0` (or `HL_A35_BOUNDS_AHEAD=0`) turns it off
        ba: Option<bool>,
        /// [OPT-NEXT-1] `frs0` / `frs1`: fused DIF-INTT -> DIT-FWD coset RS encoder (`HL_METAL_FUSED_RS`, default off)
        frs: Option<bool>,
        /// [Opt 1] `sf0` / `sf1`: the 1-CB row-sparse GPU opening fold (`HL_METAL_SPARSE_FOLD`);
        /// default OFF: `sf1` turns it on, `sf0` forces it off
        sf: Option<bool>,
        /// [K9] `sc0` / `sc1`: fast sumcheck dependent chain (`HL_METAL_SC_CHAIN_FAST`);
        /// default OFF: `sc1` turns it on, `sc0` forces it off
        sc: Option<bool>,
        /// [HOST-FAST] `hf0` / `hf1`: opt-in same-words host-gap path (`HL_HOST_FAST`);
        /// default OFF: `hf1` turns it on, `hf0` forces it off
        hf: Option<bool>,
        /// [HOST-FAST-W2] `hw0` / `hw1`: Wave 2 opt-in same-words host-gap path (`HL_HOST_FAST_W2`);
        /// default OFF: `hw1` turns it on, `hw0` forces it off
        hw: Option<bool>,
        /// [HOST-FAST-W2] `ad0` / `ad1`: optional async `munmap` dropper (`HL_HOST_FAST_ASYNC_DROP`);
        /// default OFF even when `HL_HOST_FAST_W2=1` (`ad1` forces it on, `ad0` forces it off;
        /// see `zk::host_fast_async_drop_on` for the 2-payload memory-budget note)
        ad: Option<bool>,
        /// [A7] `q0` / `q1`: Metal command queue mode (`HL_METAL_QUEUES`): `q0` shared, `q1` per-thread
        q: Option<bool>,
        /// [OPT-NEXT-2b] `of0` / `of1`: composite `HL_METAL_OPEN_FAST` (both unread-table skip and host tiled gather, default off)
        of: Option<bool>,
        /// [OPT-NEXT-2b half 1] `st0` / `st1`: host-only unread-table skip (`HL_METAL_OPEN_SKIP_TABLES`, default off)
        st: Option<bool>,
        /// [OPT-NEXT-2b half 2] `hg0` / `hg1`: row-outer tiled host gather (`HL_METAL_OPEN_HOST_GATHER`, default off)
        hg: Option<bool>,
        /// [Opt 1, reg8] `r80` / `r81`: sorted G_CHUNK=8 register-only (0 B TG mem) sparse GPU
        /// opening fold (`HL_METAL_SPARSE_FOLD_REG8`); default OFF: `r81` turns it on, `r80` forces it off
        sparse_fold_reg8: Option<bool>,
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    fn a22_arm(label: &str) -> A22Arm {
        let mut words = label.split('+');
        let first = words.next().unwrap_or_default();
        let (harness, r) = if let Some(r) = first.strip_prefix("serve") {
            (false, r.parse::<usize>().unwrap_or_else(|_| panic!("HL_A22_AB: {first:?}")))
        } else if let Some(r) = first.strip_prefix("harness") {
            (true, r.parse::<usize>().unwrap_or_else(|_| panic!("HL_A22_AB: {first:?}")))
        } else {
            panic!("HL_A22_AB: an arm starts with serve<R> or harness<R>, not {first:?}")
        };
        let mut a = A22Arm {
            harness,
            r: r.max(1),
            a18: A18Arm::default(),
            dig: None,
            lanes: None,
            a23: A23Set::default(),
            seal: None,
            ba: None,
            frs: None,
            sf: None,
            sc: None,
            hf: None,
            hw: None,
            ad: None,
            q: None,
            of: None,
            st: None,
            hg: None,
            sparse_fold_reg8: None,
        };
        for w in words {
            match w {
                "ba0" => a.ba = Some(false),
                "ba1" => a.ba = Some(true),
                "frs0" => a.frs = Some(false),
                "frs1" => a.frs = Some(true),
                "sf0" => a.sf = Some(false),
                "sf1" => a.sf = Some(true),
                "sc0" => a.sc = Some(false),
                "sc1" => a.sc = Some(true),
                "hf0" => a.hf = Some(false),
                "hf1" => a.hf = Some(true),
                "hw0" => a.hw = Some(false),
                "hw1" => a.hw = Some(true),
                "ad0" => a.ad = Some(false),
                "ad1" => a.ad = Some(true),
                "q0" => a.q = Some(false),
                "q1" => a.q = Some(true),
                "of0" => a.of = Some(false),
                "of1" => a.of = Some(true),
                "st0" => a.st = Some(false),
                "st1" => a.st = Some(true),
                "hg0" => a.hg = Some(false),
                "hg1" => a.hg = Some(true),
                "r80" => a.sparse_fold_reg8 = Some(false),
                "r81" => a.sparse_fold_reg8 = Some(true),
                "dig0" => a.dig = Some(false),
                "dig1" => a.dig = Some(true),
                "share0" => a.a23.share = Some(false),
                "share1" => a.a23.share = Some(true),
                "chk0" => a.a23.checked = Some(false),
                "chk1" => a.a23.checked = Some(true),
                _ if w.starts_with("seal") => a.seal = Some(w["seal".len()..].parse().unwrap_or_else(|_| panic!("HL_A22_AB: {w:?}"))),
                _ if w.starts_with("lanes") => a.lanes = Some(w["lanes".len()..].parse().unwrap_or_else(|_| panic!("HL_A22_AB: {w:?}"))),
                _ => assert!(a18_word(&mut a.a18, w), "HL_A22_AB: an unknown word {w:?} in {label:?}"),
            }
        }
        a
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    fn a22_arm_parses_frs0_and_frs1() {
        assert_eq!(a22_arm("serve4").frs, None);
        assert_eq!(a22_arm("serve4").sf, None);
        assert_eq!(a22_arm("serve4").of, None);
        assert_eq!(a22_arm("serve4+frs0").frs, Some(false));
        assert_eq!(a22_arm("serve4+frs1").frs, Some(true));
        assert_eq!(a22_arm("serve4+sf0").sf, Some(false));
        assert_eq!(a22_arm("serve4+sf1").sf, Some(true));
        assert_eq!(a22_arm("serve4").sc, None);
        assert_eq!(a22_arm("serve4+sc0").sc, Some(false));
        assert_eq!(a22_arm("serve4+sc1").sc, Some(true));
        assert_eq!(a22_arm("serve4").hf, None);
        assert_eq!(a22_arm("serve4+hf0").hf, Some(false));
        assert_eq!(a22_arm("serve4+hf1").hf, Some(true));
        assert_eq!(a22_arm("serve4").hw, None);
        assert_eq!(a22_arm("serve4+hw0").hw, Some(false));
        assert_eq!(a22_arm("serve4+hw1").hw, Some(true));
        assert_eq!(a22_arm("serve4").ad, None);
        assert_eq!(a22_arm("serve4+ad0").ad, Some(false));
        assert_eq!(a22_arm("serve4+ad1").ad, Some(true));
        assert_eq!(a22_arm("serve4").q, None);
        assert_eq!(a22_arm("serve4+q0").q, Some(false));
        assert_eq!(a22_arm("serve4+q1").q, Some(true));
        assert_eq!(a22_arm("serve4+of0").of, Some(false));
        assert_eq!(a22_arm("serve4+of1").of, Some(true));
        assert_eq!(a22_arm("serve4+st0").st, Some(false));
        assert_eq!(a22_arm("serve4+st1").st, Some(true));
        assert_eq!(a22_arm("serve4+hg0").hg, Some(false));
        assert_eq!(a22_arm("serve4+hg1").hg, Some(true));
        let split_st = a22_arm("serve4+frs1+sf1+st1+hg0");
        assert_eq!(split_st.st, Some(true));
        assert_eq!(split_st.hg, Some(false));
        assert_eq!(split_st.of, None);
        let combined = a22_arm("harness4+ba1+frs1+sf1+sc1+hf1+hw1+ad0+q1");
        assert!(combined.harness);
        assert_eq!(combined.r, 4);
        assert_eq!(combined.ba, Some(true));
        assert_eq!(combined.frs, Some(true));
        assert_eq!(combined.sf, Some(true));
        assert_eq!(combined.sc, Some(true));
        assert_eq!(combined.hf, Some(true));
        assert_eq!(combined.hw, Some(true));
        assert_eq!(combined.ad, Some(false));
        assert_eq!(combined.q, Some(true));
        assert_eq!(combined.of, None);
        let combined_of = a22_arm("harness4+ba1+frs1+sf1+of1");
        assert!(combined_of.harness);
        assert_eq!(combined_of.r, 4);
        assert_eq!(combined_of.ba, Some(true));
        assert_eq!(combined_of.frs, Some(true));
        assert_eq!(combined_of.sf, Some(true));
        assert_eq!(combined_of.of, Some(true));
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    fn a22_arm_parses_r80_and_r81() {
        assert_eq!(a22_arm("serve4").sparse_fold_reg8, None);
        assert_eq!(a22_arm("serve4+r80").sparse_fold_reg8, Some(false));
        assert_eq!(a22_arm("serve4+r81").sparse_fold_reg8, Some(true));
        let off = a22_arm("serve4+ba1+frs1+sf1+r80");
        assert!(!off.harness);
        assert_eq!(off.r, 4);
        assert_eq!(off.ba, Some(true));
        assert_eq!(off.frs, Some(true));
        assert_eq!(off.sf, Some(true));
        assert_eq!(off.sparse_fold_reg8, Some(false));
        let on = a22_arm("harness4+ba1+frs1+sf1+r81");
        assert!(on.harness);
        assert_eq!(on.r, 4);
        assert_eq!(on.ba, Some(true));
        assert_eq!(on.frs, Some(true));
        assert_eq!(on.sf, Some(true));
        assert_eq!(on.sparse_fold_reg8, Some(true));
        let both = a22_arm("serve8+lanes2+ba1+frs1+sf1+of1+r81");
        assert_eq!(both.of, Some(true));
        assert_eq!(both.sparse_fold_reg8, Some(true));
        assert_eq!(both.sf, Some(true));
    }

    /// [A22] one stream's clocks: each request's completion and latency (from its arrival
    /// and from its sealing turn), the footprint and the process's CPU over it
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    struct A22Stream {
        done: Vec<f64>,
        lat_arrival: Vec<f64>,
        lat_sealing: Vec<f64>,
        mem: (f64, f64, f64),
        usage: Usage,
    }

    /// **[A22] THE A/B: production's server stream against the D55 harness's stream**, in
    /// process, on the D55 harness's synthetic stack (`HL_D55_PROFILE`, default
    /// W16R2_8B_T128_H24; `HL_D55_L` layers, default 32) at `HL_D55_WORKERS` fork workers
    /// (default 6) and the witness budget `HL_A19_BUDGET_GIB` (default 32): the resident model
    /// started ONCE (its startup timed), one cold request, then `HL_A22_AB_PASSES` passes
    /// (default 4) of the arms `HL_A22_AB` (default `serve1,serve4,serve8,harness4`), reversed
    /// in odd passes with `HL_D55_AB_ALTERNATE=1`. Each arm's first pass verifies every
    /// receipt (after the clock). Lines: `A22-AB STREAM` (one stream), `A22-AB REQ` (one
    /// served request's parts) and `A22-AB SUMMARY`.
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    #[ignore = "A22: the stream A/B at W16R2 8B T128, 32 blocks; heavy, guarded, alone, HL_GPU=1 HL_PB_ORACLE=0"]
    fn a22_stream_ab() {
        use crate::private_block::trained_block::a22_digest_ahead;
        let name: String = env_or("HL_D55_PROFILE", "W16R2_8B_T128_H24".to_string());
        let spec = crate::private_block::shape::W16R2_PROFILES.iter().chain(crate::private_block::shape::W16_PROFILES.iter()).find(|s| s.name == name).expect("a W16 or W16R2 profile name");
        let l: usize = env_or("HL_D55_L", 32usize);
        let n: usize = env_or("HL_D55_WORKERS", 6usize);
        let passes: usize = env_or("HL_A22_AB_PASSES", 4usize).max(1);
        let alternate: bool = env_or("HL_D55_AB_ALTERNATE", 0usize) == 1;
        let budget = (env_or("HL_A19_BUDGET_GIB", 32.0f64) * (1u64 << 30) as f64) as u64;
        let labels: Vec<String> = std::env::var("HL_A22_AB").unwrap_or_else(|_| "serve1,serve4,serve8,harness4".into()).split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect();
        let arms: Vec<A22Arm> = labels.iter().map(|s| a22_arm(s)).collect();
        let t0 = Instant::now();
        let fix = A18Fix::new(spec.profile, l);
        let sh = fix.sh.clone();
        let tok = sh.tokens as f64;
        eprintln!("A22-AB {name} L{l} T{}: the fixture (one synthetic block, the honest chain) in {:.1} s", sh.tokens, t0.elapsed().as_secs_f64());
        let ctx: Digest = [22; 32];
        let model = A22Synth::new(&fix, ctx);
        let (f_before, t) = (a18_footprint_gib(), Instant::now());
        let res = Resident::start(&model).expect("the resident model starts");
        let startup = t.elapsed().as_secs_f64();
        eprintln!("A22-AB STARTUP {name} L{l}: the resident model (every layer loaded once with its record hashed, the statement) in {startup:.3} s; footprint {f_before:.1} -> {:.1} GiB; VmHWM {:.0} MiB", a18_footprint_gib(), crate::private_block::run::peak_rss_mib());
        let rep = RepeatBlock::new(&fix.blk, l);
        let root = scratch("a22-ab");
        let mut call = 0usize;
        let line = |out: &Path| format!("{{\"out\":{},\"chain\":\"honest\"}}", js(&out.display().to_string()));
        // production's server stream of `r` requests
        let mut serve = |label: &str, r: usize, p: Option<usize>, verify: bool| -> A22Stream {
            call += 1;
            let dir = root.join(format!("stream-{call}"));
            std::fs::create_dir(&dir).unwrap();
            let lines: Vec<String> = (0..r).map(|i| line(&dir.join(format!("run-{i}")))).collect();
            let cfg = a22_cfg(n, budget, None);
            let mem = A18Mem::start();
            let u0 = usage_now();
            let outs = serve_stream(&res, &cfg, lines.into_iter(), &mut |_| {});
            let usage = usage_now().since(u0);
            let mem = mem.stop();
            for o in &outs {
                assert_eq!(o.status, "proved", "[{label}] request {}: {:?}", o.q, o.detail);
            }
            let tag = p.map_or("cold".to_string(), |p| format!("pass {p}"));
            for o in &outs {
                let pr = o.proved.as_ref().unwrap();
                let (tm, fs) = (&pr.times, &pr.times.fork);
                eprintln!(
                    "A22-AB REQ {name} L{l} N{n} [{label}] {tag} request {}: arrived {:.3}, sealing turn {:.3}, sealing side done {:.3} (sealing pass {:.3} s), prover {:.3}-{:.3} (waited {:.3} s; prove call {:.3} s: preflight {:.3}, commit {:.3}, forks {:.3}, join {:.3}), receipt write {:.3} s ({} writers), result {:.3}; {} B; {} witnesses kept; loads waited {:.3} s ({} ahead); {} startup passes; load {:.3} s; prover turn waited inside the call {:.3} s",
                    o.q,
                    o.at[0],
                    o.at[1],
                    o.at[2],
                    tm.seal_s,
                    o.at[3],
                    o.at[4],
                    (o.at[3] - o.at[2]).max(0.0),
                    fs.total_s,
                    fs.preflight_s,
                    fs.commit_s,
                    fs.forks_s,
                    fs.join_s,
                    tm.write_s,
                    tm.writers,
                    o.at[5],
                    pr.receipt_bytes,
                    tm.kept,
                    tm.seal_load_wait_s,
                    tm.seal_loads_ahead,
                    tm.startup_checked,
                    tm.seal_load_s,
                    fs.turn_wait_s
                );
            }
            if verify {
                for o in &outs {
                    let seen = a22_verify_synth(&fix, ctx, o.out.as_ref().unwrap(), 6);
                    assert_eq!(seen.iter().map(|(b, _)| *b).sum::<u64>(), o.proved.as_ref().unwrap().receipt_bytes);
                }
                eprintln!("A22-AB {name} L{l} [{label}] {tag}: all {r} receipts verified from their run directories, {} B each", outs[0].proved.as_ref().unwrap().receipt_bytes);
            }
            std::fs::remove_dir_all(&dir).unwrap();
            A22Stream { done: outs.iter().map(|o| o.at[5]).collect(), lat_arrival: outs.iter().map(|o| o.at[5] - o.at[0]).collect(), lat_sealing: outs.iter().map(|o| o.at[5] - o.at[1]).collect(), mem, usage }
        };
        // the D55 harness's stream (H124d, as `d55_ab_one_request_serial_against_forks`'s `piped`
        // at its defaults: a sealing thread, each request's statement made on it, a sync_channel(1))
        let mut hctx = 40u8;
        let mut harness = |label: &str, r: usize, verify: bool| -> A22Stream {
            let data = fix.blk.accuracy().expect("an accuracy block");
            let build = |x: &[i16]| witness::build_accuracy(&sh, fix.blk.attention(), fix.blk.feed_forward(), data, x);
            let ctx0 = hctx;
            hctx = hctx.wrapping_add(r as u8);
            let mem = A18Mem::start();
            let u0 = usage_now();
            let t = Instant::now();
            let (tx, rx) = std::sync::mpsc::sync_channel::<(usize, (RunStatement, Endpoints), Vec<Option<Witness>>, Vec<Vec<i16>>, f64)>(1);
            let (mut done, mut lat, mut rcs) = (Vec::new(), Vec::new(), Vec::new());
            std::thread::scope(|sc| {
                let (fix, build, sh) = (&fix, &build, &sh);
                sc.spawn(move || {
                    for q in 0..r {
                        let t_in = t.elapsed().as_secs_f64();
                        let sealer = A15Sealer::now();
                        let made = fix.statement(ctx0.wrapping_add(q as u8));
                        let (mut ws, mut pls) = (Vec::with_capacity(l), Vec::with_capacity(l));
                        let mut x = fix.xs[0].clone();
                        for k in 0..l {
                            let w = sealer.run(|| build(&x)).expect("the chain was admissible");
                            let out = w.output().unwrap();
                            x = unpad(sh, &out);
                            if k + 1 < l {
                                pls.push(out);
                            }
                            ws.push(Some(w));
                        }
                        if tx.send((q, made, ws, pls, t_in)).is_err() {
                            break;
                        }
                    }
                });
                for _ in 0..r {
                    let (_q, (st, owners), ws, pls, t_in) = rx.recv().expect("a sealed request");
                    let rc = {
                        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
                        prove_run_with_forks(&fr, &rep, &mut Chain { witnesses: ws, planes: pls, tamper: None }, owners, n).expect("the D55 fork run proves (the harness's stream)").0
                    };
                    let now = t.elapsed().as_secs_f64();
                    done.push(now);
                    lat.push(now - t_in);
                    rcs.push((st, rc));
                }
            });
            let usage = usage_now().since(u0);
            let mem = mem.stop();
            if verify {
                for (st, rc) in &rcs {
                    let fr = ForkRun::new(st, D55OptIn::unreviewed_prototype()).unwrap();
                    verify_run_with_forks(&fr, &rep, rc, 6).expect("a harness stream's receipt verifies");
                }
                eprintln!("A22-AB {name} L{l} [{label}]: all {r} harness receipts verified, {} B each", rcs[0].1.bytes());
            }
            A22Stream { done, lat_arrival: lat.clone(), lat_sealing: lat, mem, usage }
        };
        let _hf_lock = crate::zk::host_fast_test_lock();
        let own_q = crate::gpu::metal_set_queues_for_test(false);
        crate::gpu::metal_set_queues_for_test(own_q);
        let apply = |a: &A22Arm| {
            a18_apply(&a.a18);
            set_a22_digest_ahead_for_test(a.dig);
            set_a22_lanes_for_test(a.lanes);
            a.a23.apply();
            crate::private_block::trained_block::set_seal_pool_for_test(a.seal);
            crate::private_block::trained_block::set_a35_bounds_ahead_for_test(a.ba);
            crate::gpu::set_fused_rs_for_test(a.frs);
            crate::gpu::metal_set_sparse_fold_for_test(a.sf);
            crate::gpu::metal_set_sc_chain_fast_for_test(a.sc);
            crate::zk::set_host_fast_for_test(a.hf);
            crate::zk::set_host_fast_w2_for_test(a.hw);
            crate::zk::set_host_fast_async_drop_for_test(a.ad);
            crate::gpu::metal_set_queues_for_test(a.q.unwrap_or(own_q));
            crate::gpu::set_open_fast_for_test(a.of);
            crate::gpu::set_open_skip_tables_for_test(a.st);
            crate::gpu::set_open_host_gather_for_test(a.hg);
            crate::gpu::metal_set_sparse_fold_reg8_for_test(a.sparse_fold_reg8);
        };
        let reset = || {
            a18_apply(&A18Arm::default());
            set_a22_digest_ahead_for_test(None);
            set_a22_lanes_for_test(None);
            A23Set::default().apply();
            crate::private_block::trained_block::set_seal_pool_for_test(None);
            crate::private_block::trained_block::set_a35_bounds_ahead_for_test(None);
            crate::gpu::set_fused_rs_for_test(None);
            crate::gpu::metal_set_sparse_fold_for_test(None);
            crate::gpu::metal_set_sc_chain_fast_for_test(None);
            crate::zk::set_host_fast_for_test(None);
            crate::zk::set_host_fast_w2_for_test(None);
            crate::zk::set_host_fast_async_drop_for_test(None);
            crate::gpu::metal_set_queues_for_test(own_q);
            crate::gpu::set_open_fast_for_test(None);
            crate::gpu::set_open_skip_tables_for_test(None);
            crate::gpu::set_open_host_gather_for_test(None);
            crate::gpu::metal_set_sparse_fold_reg8_for_test(None);
        };
        // one cold request through the server (kernel compiles), verified
        let cold = serve("serve1 (cold)", 1, None, true);
        eprintln!("A22-AB {name} L{l} N{n}: the cold request {:.3} s", cold.done[0]);
        let mut table: Vec<Vec<A22Stream>> = (0..arms.len()).map(|_| Vec::new()).collect();
        for p in 0..passes {
            let order: Vec<usize> = if alternate && p % 2 == 1 { (0..arms.len()).rev().collect() } else { (0..arms.len()).collect() };
            for ai in order {
                let (a, label) = (&arms[ai], &labels[ai]);
                apply(a);
                let settings = format!(
                    "window {}, digests ahead {}, lanes {}, shared blocks {}, startup checks {}, seal pool {}, bounds ahead {}, fused rs {}, sparse fold {}, sc chain fast {}, host fast {}, host fast w2 {}, async drop {}, queues {}, skip tables {}, host gather {}, sparse fold reg8 {}",
                    run::fork::ahead_window(),
                    a22_digest_ahead(),
                    a22_lanes(),
                    crate::private_block::trained_block::a23_share(),
                    crate::private_block::trained_block::a23_checked(),
                    crate::private_block::trained_block::seal_pool_threads(),
                    crate::private_block::trained_block::a35_bounds_ahead(),
                    crate::gpu::fused_rs_for_test(),
                    crate::gpu::metal_sparse_fold_for_test(),
                    crate::gpu::metal_sc_chain_fast_for_test(),
                    crate::zk::host_fast_for_test(),
                    crate::zk::host_fast_w2_for_test(),
                    crate::zk::host_fast_async_drop_for_test(),
                    crate::gpu::metal_queues_for_test(),
                    crate::gpu::open_skip_tables_for_test(),
                    crate::gpu::open_host_gather_for_test(),
                    crate::gpu::metal_sparse_fold_reg8_for_test()
                );
                let s = if a.harness { harness(label, a.r, p == 0) } else { serve(label, a.r, Some(p), p == 0) };
                reset();
                let r = a.r;
                let steady = if r > 1 { (r - 1) as f64 * tok / (s.done[r - 1] - s.done[0]) } else { f64::NAN };
                let amortized = r as f64 * tok / s.done[r - 1];
                let f = |v: &[f64]| v.iter().map(|x| format!("{x:.2}")).collect::<Vec<_>>().join(", ");
                eprintln!(
                    "A22-AB STREAM {name} L{l} N{n} [{label}] pass {p}: {r} requests in {:.3} s ({settings}); steady {steady:.2} tok/s; amortized {amortized:.2} tok/s; completions {}; latency from arrival {}; from the sealing turn {}; footprint start {:.1} GiB, peak {:.1} GiB, end {:.1} GiB; user {:.1} s + sys {:.1} s",
                    s.done[r - 1],
                    f(&s.done),
                    f(&s.lat_arrival),
                    f(&s.lat_sealing),
                    s.mem.0,
                    s.mem.1,
                    s.mem.2,
                    s.usage.user,
                    s.usage.sys
                );
                table[ai].push(s);
            }
        }
        for (ai, v) in table.iter().enumerate() {
            let r = arms[ai].r;
            let k = v.len() as f64;
            let steady: Vec<f64> = v.iter().map(|s| if r > 1 { (r - 1) as f64 * tok / (s.done[r - 1] - s.done[0]) } else { f64::NAN }).collect();
            let amort: Vec<f64> = v.iter().map(|s| r as f64 * tok / s.done[r - 1]).collect();
            let lat: Vec<f64> = v.iter().map(|s| s.lat_arrival.iter().sum::<f64>() / r as f64).collect();
            let peak = v.iter().map(|s| s.mem.1).fold(0.0f64, f64::max);
            eprintln!(
                "A22-AB SUMMARY {name} L{l} N{n} | [{}] | {} passes | steady mean {:.2} tok/s (best {:.2}) | amortized mean {:.2} tok/s (best {:.2}) | mean latency {:.3} s (first request {:.3} s, best {:.3}) | peak footprint {peak:.1} GiB",
                labels[ai],
                v.len(),
                steady.iter().sum::<f64>() / k,
                steady.iter().cloned().fold(f64::NAN, f64::max),
                amort.iter().sum::<f64>() / k,
                amort.iter().cloned().fold(0.0f64, f64::max),
                lat.iter().sum::<f64>() / k,
                v.iter().map(|s| s.lat_arrival[0]).sum::<f64>() / k,
                v.iter().map(|s| s.lat_arrival[0]).fold(f64::INFINITY, f64::min)
            );
        }
        std::fs::remove_dir_all(&root).ok();
        eprintln!("A22-AB {name} L{l}: total {:.1} s (startup {startup:.3} s)", t0.elapsed().as_secs_f64());
    }
}

// ---- end of [A22] ----

mod a23 {
    //! **[A23] `stack-serve`'s resident blocks shared across requests: its tests.** TEST
    //! CODE ONLY (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A23, rulings
    //! D70 and D72; `results/zk60_effplan_20261105/a23/README.md`). Inline beside A22's
    //! module, whose server fixtures it drives (no file is added for s25's file census).
    //!
    //! * **CS-6 and CS-1 / CS-4 on shared kept blocks** (suite): a kept block's digest is
    //!   D2 of that object and its startup passes are the checks' own results; a fork run
    //!   over shared kept blocks proves and verifies with the startup checks off and on (every
    //!   block's record a startup pass when on, none when off, none for an owned block, none
    //!   on the verifier's side); a wrong kept digest is refused by CS-6's name (D72 (iv)).
    //! * **the R13 export through the server** (suite, CPU; ignored on Metal): A22's whole
    //!   export check (the sealing pass word for word against `stack-prove`'s, the stream of
    //!   refusals and failures, 4 receipts verified by a fresh `stack-verify` with
    //!   `stack-prove`'s identity, statement and size, fresh randomness, seeded replays at
    //!   windows 0 and 2 and L) with the blocks shared, the startup checks off and on, and
    //!   with the blocks copied.
    //! * **the resident synthetic W16R2 rung** (suite, CPU; ignored on Metal) and **the 8B
    //!   block** (ignored, Metal): A22's stream check with the blocks shared, at the default
    //!   budget and at budget 0 (every witness rebuilt in the fork run from the shared block
    //!   while the next request's sealing pass reads the same objects).
    //! * **a wrong kept digest in a running server** (suite): the request is refused by
    //!   CS-6's name, its run directory removed, and the stream carries on; with the blocks
    //!   copied, the same server proves (CS-6 hashes the copy); a resident record changed
    //!   after the startup is refused before the run header.

    use super::a22::{a22_cfg, a22_check_export_at, a22_check_synth_at, a22_knobs, a22_unverified, A22Synth, A23Reset, A23Set};
    use super::*;
    use crate::private_block::trained_block::{js, serve_stream, Resident};
    use std::path::Path;
    use std::sync::Arc;

    const SHARED: A23Set = A23Set { share: Some(true), checked: Some(false) };
    const CHECKED: A23Set = A23Set { share: Some(true), checked: Some(true) };
    const COPIED: A23Set = A23Set { share: Some(false), checked: Some(false) };

    // ------------------------------------------------------------------ CS-6 and CS-1 / CS-4 on kept blocks

    /// **[A23] a kept block's digest and startup passes; the fork run over shared kept
    /// blocks; a wrong kept digest refused by CS-6's name** (in the suite, W16R2 rung)
    #[test]
    fn a23_cs6_and_cs1_cs4_take_a_shared_blocks_startup_record_and_a_wrong_digest_is_refused() {
        let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 3);
        let l = fix.l;
        // a shape the block fails CS-1 / CS-4 at: another folded gate denominator
        let g = fix.sh.accuracy_gate_shift;
        let other = [g + 1, g.saturating_sub(1)].into_iter().filter(|&h| h != g).find_map(|h| fix.sh.clone().with_accuracy_gate_shift(h).ok()).expect("a shape at another gate denominator");
        assert!(fix.blk.check_for_shape(&other).is_err(), "the control shape passes CS-1 / CS-4");
        let kept = KeptBlock::new(fix.blk.clone(), &[fix.sh.clone(), other.clone()]);
        assert_eq!(kept.digest(), fix.blk.digest(), "the kept digest is not D2 of the block");
        assert!(kept.passed_at(&fix.sh), "the startup pass at the run's shape is missing");
        assert!(!kept.passed_at(&other), "a failed startup check was recorded as a pass");
        let mut lines = Vec::new();
        for (i, checked) in [false, true].into_iter().enumerate() {
            let b = SealedBlocks::new(l).with_startup_checks(checked);
            for k in 0..l {
                b.put(k, LayerBlock::Shared(Arc::clone(&kept))).unwrap();
            }
            assert_eq!(b.digest_of(1).unwrap(), fix.blk.digest(), "a shared block's CS-6 digest is not its kept digest");
            let (st, owners) = fix.statement(231 + i as u8);
            let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
            let (rc, _) = prove_run_with_forks(&fr, &b, &mut fix.whole(), owners, 2).expect("the fork run over shared kept blocks proves");
            assert_eq!(b.startup_checked_hits(), if checked { l } else { 0 }, "startup checks {checked}: the preflight's records");
            verify_run_with_forks(&fr, &RepeatBlock::new(&fix.blk, l), &rc, 2).expect("and verifies");
            // the verifier's preflight never takes a startup pass, even from a source that offers one
            verify_run_with_forks(&fr, &b, &rc, 2).expect("and verifies over the kept blocks too");
            assert_eq!(b.startup_checked_hits(), if checked { l } else { 0 }, "the verifier's preflight took a startup pass");
            lines.push(format!("startup checks {checked}: a fork run over {l} shared kept blocks proves and verifies; {} CS-1 / CS-4 records were startup passes; the verifier took none", b.startup_checked_hits()));
        }
        // an owned block never offers a startup pass
        let owned = SealedBlocks::new(l).with_startup_checks(true);
        for k in 0..l {
            owned.put(k, fix.blk.clone()).unwrap();
        }
        let (st, owners) = fix.statement(233);
        let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
        prove_run_with_forks(&fr, &owned, &mut fix.whole(), owners, 2).expect("the fork run over owned blocks proves");
        assert_eq!(owned.startup_checked_hits(), 0, "an owned block's record was a startup pass");
        // D72 (iv): a wrong kept digest is refused by CS-6's name, before anything is absorbed
        let wrong = KeptBlock::with_digest_for_test(fix.blk.clone(), [9u8; 32]);
        for checked in [false, true] {
            let b = SealedBlocks::new(l).with_startup_checks(checked);
            for k in 0..l {
                b.put(k, LayerBlock::Shared(Arc::clone(if k == 1 { &wrong } else { &kept }))).unwrap();
            }
            let (st, owners) = fix.statement(234 + checked as u8);
            let fr = ForkRun::new(&st, D55OptIn::unreviewed_prototype()).unwrap();
            let e = prove_run_with_forks(&fr, &b, &mut fix.whole(), owners, 2).err().expect("A WRONG KEPT DIGEST PASSED CS-6");
            assert!(e.contains("ruling CS-6") && e.contains("block 1") && e.contains("before anything is absorbed"), "not CS-6's refusal of block 1 by name: {e}");
            lines.push(format!("startup checks {checked}: a wrong kept digest at block 1 is refused: {e}"));
        }
        for line in lines {
            eprintln!("A23-KEPT {line}");
        }
    }

    // ------------------------------------------------------------------ the R13 export through the server

    fn a23_export(tag: &str, workers: usize) -> Vec<String> {
        let mut lines = Vec::new();
        for (name, set) in [("shared", SHARED), ("shared+checked", CHECKED), ("copied", COPIED)] {
            for line in a22_check_export_at(&format!("a23-{tag}-{}", name.replace('+', "-")), workers, set) {
                lines.push(format!("[{name}] {line}"));
            }
        }
        lines
    }

    /// **[A23] `stack-serve` on the R13 rung, the blocks shared (startup checks off and on)
    /// and copied, on the CPU** (in the suite)
    #[test]
    fn a23_the_server_with_shared_blocks_proves_the_r13_export_as_stack_prove_does() {
        for line in a23_export("cpu", 2) {
            eprintln!("A23-EXPORT {line}");
        }
    }

    /// **[A23] the same on the Metal device** (ignored; run alone by name)
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    #[ignore = "A23: toggles HL_GPU in-process; run alone by name on a Mac"]
    fn a23_the_server_with_shared_blocks_proves_the_r13_export_as_stack_prove_does_on_the_device() {
        std::env::set_var("HL_GPU", "1");
        let before = crate::gpu::metal_sumcheck_stats().1;
        let lines = a23_export("metal", 3);
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        std::env::remove_var("HL_GPU");
        for line in lines {
            eprintln!("A23-EXPORT (Metal) {line}");
        }
        assert!(ran > 0.0, "no sumcheck round ran on the device");
    }

    // ------------------------------------------------------------------ the resident synthetic stack

    fn a23_synth(fix: &Arc<A18Fix>, workers: usize, arms: &[(usize, usize, bool)]) -> Vec<String> {
        let mut lines = Vec::new();
        for (name, set) in [("shared", SHARED), ("shared+checked", CHECKED)] {
            lines.extend(a22_check_synth_at(fix, workers, u64::MAX, set, arms).into_iter().map(|x| format!("[{name}] {x}")));
        }
        // budget 0: every witness rebuilt in the fork run from the shared block, beside the
        // next request's sealing pass reading the same objects (and, for scale, copied)
        for (name, set) in [("shared+checked, budget 0", CHECKED), ("copied, budget 0", COPIED)] {
            lines.extend(a22_check_synth_at(fix, workers, 0, set, &[(0, 2, false), (0, 1, false)]).into_iter().map(|x| format!("[{name}] {x}")));
        }
        lines
    }

    /// **[A23] the resident synthetic W16R2 rung served with the blocks shared, on the CPU**
    /// (in the suite)
    #[test]
    fn a23_the_resident_synthetic_rung_stream_with_shared_blocks_replays() {
        let fix = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4));
        for line in a23_synth(&fix, 2, &[(0, 2, false), (2, 2, false), (4, 2, true), (1, 3, false)]) {
            eprintln!("A23-SYNTH {line}");
        }
    }

    /// **[A23] the same on the Metal device** (ignored; run alone by name)
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    #[ignore = "A23: toggles HL_GPU in-process; run alone by name on a Mac"]
    fn a23_the_resident_synthetic_rung_stream_with_shared_blocks_replays_on_the_device() {
        let fix = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 4));
        std::env::set_var("HL_GPU", "1");
        let before = crate::gpu::metal_sumcheck_stats().1;
        let lines = a23_synth(&fix, 3, &[(0, 2, false), (2, 2, false), (4, 2, true)]);
        let ran = crate::gpu::metal_sumcheck_stats().1 - before;
        std::env::remove_var("HL_GPU");
        for line in lines {
            eprintln!("A23-SYNTH (Metal) {line}");
        }
        assert!(ran > 0.0, "no sumcheck round ran on the device");
    }

    /// **[A23] the 8B synthetic block served with the blocks shared, on the device**
    /// (ignored: a few GB): `L` = `HL_A22_8B_L` (default 4), window 0, the startup checks off
    /// and on, and at budget 0
    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    #[ignore = "A23: the 8B synthetic block; heavy, guarded, alone, HL_PB_ORACLE=0"]
    fn a23_the_resident_8b_stream_with_shared_blocks_replays() {
        let l: usize = env_or("HL_A22_8B_L", 4usize).max(3);
        let fix = Arc::new(A18Fix::new(crate::private_block::shape::W16R2_8B_T128_H24, l));
        std::env::set_var("HL_GPU", "1");
        let mut lines = Vec::new();
        for (name, set, budget) in [("shared", SHARED, u64::MAX), ("shared+checked", CHECKED, u64::MAX), ("shared+checked, budget 0", CHECKED, 0)] {
            lines.extend(a22_check_synth_at(&fix, 3, budget, set, &[(0, 2, false)]).into_iter().map(|x| format!("[{name}] {x}")));
        }
        std::env::remove_var("HL_GPU");
        for line in lines {
            eprintln!("A23-8B {line}");
        }
    }

    // ------------------------------------------------------------------ a wrong kept digest in a running server

    /// **[A23] D72 (iv) in a running server** (in the suite, W16R2 rung): resident layer 1's
    /// kept digest made wrong after the startup. With the blocks shared each request is
    /// refused by CS-6's name, its run directory removed, and the stream carries on; with the
    /// blocks copied the same server proves (CS-6 hashes each copy). A resident record changed
    /// after the startup is refused before the run header, creating nothing.
    #[test]
    fn a23_a_wrong_kept_digest_in_a_running_server_is_refused_by_cs6_and_the_stream_carries_on() {
        let _k = a22_knobs();
        let _reset = A23Reset;
        let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 3);
        let ctx: Digest = [123; 32];
        let model = A22Synth::new(&fix, ctx);
        let mut res = Resident::start(&model).unwrap();
        res.set_kept_digest_for_test(1, [7u8; 32]);
        let root = scratch("a23-wrong-kept");
        let req = |dir: &Path, q: usize| format!("{{\"out\":{},\"chain\":\"honest\"}}", js(&dir.join(format!("run-{q}")).display().to_string()));
        let mut lines = Vec::new();
        for (name, set, want) in [("shared", SHARED, "refused"), ("shared+checked", CHECKED, "refused"), ("copied", COPIED, "proved")] {
            set.apply();
            let dir = root.join(name.replace('+', "-"));
            std::fs::create_dir(&dir).unwrap();
            let outs = serve_stream(&res, &a22_cfg(2, u64::MAX, None), (0..3).map(|q| req(&dir, q)), &mut |_| {});
            assert_eq!(outs.iter().map(|o| o.status).collect::<Vec<_>>(), [want; 3], "[{name}] {:?}", outs.iter().map(|o| o.detail.clone()).collect::<Vec<_>>());
            for o in &outs {
                let run = dir.join(format!("run-{}", o.q));
                if want == "refused" {
                    let d = o.detail.clone().unwrap_or_default();
                    assert!(d.contains("ruling CS-6") && d.contains("block 1") && d.contains("(the incomplete run directory was removed)"), "[{name}] request {}: not CS-6's refusal of block 1 with its run removed: {d}", o.q);
                    assert!(!run.exists() && !a22_unverified(&run).exists(), "[{name}] request {}: a refused request left its run directory or a statement", o.q);
                } else {
                    assert!(run.exists() && a22_unverified(&run).exists());
                }
            }
            lines.push(format!("[{name}] a stream of 3 over a resident model whose layer-1 kept digest is wrong: {}; {}", outs.iter().map(|o| o.status).collect::<Vec<_>>().join(", "), outs[0].detail.clone().unwrap_or_else(|| "proved".into())));
        }
        // a resident record changed after the startup: the request's statement is not the
        // startup's, refused before the run header (nothing created), with the blocks shared
        res.set_kept_digest_for_test(1, fix.blk.digest());
        res.set_record_digest_for_test(2, [5u8; 32]);
        SHARED.apply();
        let dir = root.join("record");
        std::fs::create_dir(&dir).unwrap();
        let outs = serve_stream(&res, &a22_cfg(2, u64::MAX, None), (0..2).map(|q| req(&dir, q)), &mut |_| {});
        for o in &outs {
            assert_eq!(o.status, "refused");
            let d = o.detail.clone().unwrap_or_default();
            assert!(!d.contains("incomplete run directory") && !dir.join(format!("run-{}", o.q)).exists(), "request {}: a changed record was not refused before the run header: {d}", o.q);
        }
        lines.push(format!("a resident record changed after the startup (blocks shared): every request refused before the run header, nothing created: {}", outs[0].detail.clone().unwrap_or_default()));
        std::fs::remove_dir_all(&root).unwrap();
        for line in lines {
            eprintln!("A23-WRONG {line}");
        }
    }
}

// ---- end of [A23] ----

// ---- [A33] the sealing pass's CS-3 does not repeat the block's public check ----
//
// (`results/zk60_a33_seal_dedup_20261117/README.md`; the source gates are in `r6_tests.rs`.) On the
// sealing chain `check_lookup_misses_after_public_check` replaces `check_lookup_misses` when the
// witness build has just run the block's public check at the same shape. These tests run the
// sealing pass (`seal_chain` over `A19Synth`, the W16R2 rung's synthetic stack, three layers) with
// ONE layer's load changed, and pin the refusal text of each case; the same tests run on the tree
// before the change print the same lines (that is the evidence, in the README).

use crate::private_block::trained_block::StackModel as A33StackModel;

/// [A33] `A19Synth` with one layer's load changed
struct A33Model<'a> {
    inner: A19Synth<'a>,
    layer: usize,
    fault: A33Fault,
}

#[derive(Clone, Copy)]
enum A33Fault {
    /// a weight word of the block is -128: `check_accuracy_for_shape` refuses it (step 8), the build first
    Weight,
    /// the layer's record carries another gate shift than its block's data: the pass's shape is then
    /// not the shape the build checked, so CS-3 must still run the whole public check
    RecordGate,
}

impl crate::private_block::trained_block::StackModel for A33Model<'_> {
    fn shape(&self) -> &crate::private_block::shape::Shape {
        self.inner.shape()
    }
    fn layers(&self) -> &[u32] {
        self.inner.layers()
    }
    fn load_layer(&self, k: usize) -> Result<crate::private_block::trained_block::TrainedLayer, String> {
        let mut l = self.inner.load_layer(k)?;
        if k == self.layer {
            match self.fault {
                A33Fault::Weight => {
                    l.blk.attention.gamma_a[0] = i8::MIN;
                    l.record = LayerRecord::of_block(k as u32, &l.blk, vec![]);
                }
                A33Fault::RecordGate => {
                    let g = l.record.accuracy_gate_shift.expect("an R13 record");
                    l.record.accuracy_gate_shift = Some(if g < 24 { g + 1 } else { g - 1 });
                }
            }
        }
        Ok(l)
    }
    fn reload_block(&self, k: usize) -> Result<BlockPublic, String> {
        self.inner.reload_block(k)
    }
    fn seq(&self, layer: u32) -> Result<(Vec<i16>, Vec<i16>), String> {
        self.inner.seq(layer)
    }
    fn statement_of_records(&self, records: Vec<LayerRecord>) -> Result<TrainedModelStatement, String> {
        self.inner.statement_of_records(records)
    }
    fn run_shape(&self) -> Result<RunShape, String> {
        self.inner.run_shape()
    }
    fn context(&self) -> Result<Digest, String> {
        self.inner.context()
    }
    fn variant(&self) -> &str {
        self.inner.variant()
    }
    fn scope(&self) -> &'static str {
        self.inner.scope()
    }
}

/// [A33] the sealing pass over three layers, layer 1's load changed by `fault`; the refusal text
fn a33_refusal(fault: A33Fault) -> String {
    use crate::private_block::trained_block::a20_seal_summary_for_tests;
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 3);
    let inner = A19Synth { fix: &fix, layers: (0..3u32).collect(), ctx: [33; 32], hash_load: true, record0: LayerRecord::of_block(0, &fix.blk, vec![]) };
    let model = A33Model { inner, layer: 1, fault };
    a20_seal_summary_for_tests(&model, u64::MAX).expect_err("a changed layer was sealed")
}

/// **[A33] a block that fails its public check is refused by the BUILD, with the build's text**, before
/// CS-3 is reached (so the copy of the check inside CS-3 cannot be the one that fires on the sealing chain)
#[test]
fn a33_a_block_that_fails_its_public_check_is_refused_by_the_build_with_the_builders_text() {
    let e = a33_refusal(A33Fault::Weight);
    assert_eq!(e, "the witness builder refuses layer 1 (before the run header; ruling H-1): R13 public weights/gains must be symmetric int8");
    eprintln!("A33-REFUSAL weight: {e}");
}

/// **[A33] where the pass's shape is NOT the shape the build checked** (a record at another gate shift than its
/// block's data), the whole public check still runs in CS-3 and refuses, by its own text, in CS-3's place
#[test]
fn a33_a_record_at_another_gate_shift_is_still_refused_by_the_full_cs3_check() {
    let e = a33_refusal(A33Fault::RecordGate);
    assert_eq!(e, "layer 1, in the sealing pass (before the run header; ruling H-1): R13 public folded gate denominator differs from the stage shape");
    eprintln!("A33-REFUSAL record-gate: {e}");
}

/// **[A33] the honest sealing pass, whole**: its summary line (the statement identity, every block digest and
/// record, every sealed plane and endpoint, the stage shapes, the kept witnesses and every plane of each) as
/// one SHA-256, printed; the tree before the change prints the same value
#[test]
fn a33_the_honest_sealing_pass_summary() {
    use crate::private_block::trained_block::{a20_seal_summary_for_tests, hex, sha256};
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, 3);
    let model = A19Synth { fix: &fix, layers: (0..3u32).collect(), ctx: [33; 32], hash_load: true, record0: LayerRecord::of_block(0, &fix.blk, vec![]) };
    for budget in [u64::MAX, 0] {
        let (line, _) = a20_seal_summary_for_tests(&model, budget).expect("the honest chain seals");
        eprintln!("A33-SEAL budget {budget}: summary {} B, sha256 {}", line.len(), hex(&sha256(line.as_bytes())));
    }
}

/// **[A33] the same at 8B, on the CPU and on the device**: the sealing pass over A19's synthetic 8B stack (`L` =
/// `HL_A33_8B_L`, default 4), its summary line's SHA-256 with the witness builder's products on the host and with
/// `HL_GPU=1`, at two budgets; the two must be equal here, and the tree before the change prints the same values
#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[test]
#[ignore = "A33: the 8B synthetic block; heavy, guarded, alone, HL_PB_ORACLE=0; toggles HL_GPU in-process"]
fn a33_the_8b_sealing_pass_summary_on_the_cpu_and_on_the_device() {
    use crate::private_block::trained_block::{a20_seal_summary_for_tests, hex, sha256};
    let _k = a20_knobs();
    let l: usize = env_or("HL_A33_8B_L", 4usize).max(3);
    let fix = A18Fix::new(crate::private_block::shape::W16R2_8B_T128_H24, l);
    let model = A19Synth { fix: &fix, layers: (0..l as u32).collect(), ctx: [33; 32], hash_load: true, record0: LayerRecord::of_block(0, &fix.blk, vec![]) };
    let mut seen: Vec<(&str, u64, String)> = Vec::new();
    for (name, gpu) in [("cpu", false), ("device", true)] {
        if gpu {
            std::env::set_var("HL_GPU", "1");
        } else {
            std::env::remove_var("HL_GPU");
        }
        for budget in [32u64 << 30, 0] {
            let (line, _) = a20_seal_summary_for_tests(&model, budget).unwrap_or_else(|e| panic!("{name}, budget {budget}: {e}"));
            let d = hex(&sha256(line.as_bytes()));
            eprintln!("A33-SEAL-8B L{l} {name} budget {budget}: summary {} B, sha256 {d}", line.len());
            seen.push((name, budget, d));
        }
    }
    std::env::remove_var("HL_GPU");
    for budget in [32u64 << 30, 0] {
        let of = |n: &str| seen.iter().find(|(m, b, _)| *m == n && *b == budget).map(|(_, _, d)| d.clone()).unwrap();
        assert_eq!(of("cpu"), of("device"), "the 8B sealing pass at budget {budget}: the CPU and the device builds differ");
    }
}

/// **[HOST-FAST-W2] Read B M3(2) & L7: trained-block D55 sealing path (`trained_block::seal_chain` ->
/// `D55Hand` -> `StackSource::witness_sealed` -> `d55_seal_and_prove`) interior-fork byte parity.**
/// Verifies on a seeded 3-block (`l = 3`) W16R2 rung through production's `d55_seal_and_prove` that
/// (every receipt is verified from disk via `read_fork_receipt` + `verify_run_with_forks` with 0
/// verifier W2 hits/fallbacks, and the interior fork `k = 1` is compared byte-for-byte against an
/// `hw0` whole re-proof via `a19_interior_forks_whole`, since `prepare_endpoints` uses OS RNG for
/// the outer endpoint commitments):
/// - `hw1` (`window=0`, `shared=true`) hits `HF_W2_SEAL_HIST == 3` with 0 W2 fallbacks;
/// - `hw1` (`window=1`, `shared=true`) hits `HF_W2_SEAL_HIST == 2` (only the `l - 1` kept blocks
///   outside the ahead window collect histograms, Read B L7) with 0 fallbacks;
/// - `hw1` (`window=0`, `shared=false` / `HL_A19_SHARE=0`) skips histogram collection cleanly
///   (`HF_W2_SEAL_HIST == 0`, 0 fallbacks, Read B L7).
#[test]
#[ignore = "HOST-FAST-W2: toggles A19 share/window, SeededForks, host-fast, and host-fast-w2 in-process; run alone by name with --ignored --exact --test-threads=1"]
fn host_fast_w2_trained_block_d55_sealing_byte_identical() {
    use crate::private_block::trained_block::{d55_seal_and_prove, set_a19_share_for_test, D55Run};
    let _hf_lock = crate::zk::host_fast_test_lock();
    let _knobs = a19_knobs();
    let _seeded = SeededForks::on(A18_SEED, a18_seeded);
    struct Reset {
        prev_hf: Option<bool>,
        prev_w2: Option<bool>,
        prev_ad: Option<bool>,
    }
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::zk::set_host_fast_for_test(self.prev_hf);
            crate::zk::set_host_fast_w2_for_test(self.prev_w2);
            crate::zk::set_host_fast_async_drop_for_test(self.prev_ad);
            set_a19_share_for_test(None);
        }
    }
    let _guard = Reset {
        prev_hf: crate::zk::set_host_fast_for_test(Some(true)),
        prev_w2: crate::zk::set_host_fast_w2_for_test(Some(false)),
        prev_ad: crate::zk::set_host_fast_async_drop_for_test(Some(false)),
    };

    let l = 3usize;
    let fix = A18Fix::new(crate::private_block::shape::W16R2_RUNG_H24, l);
    let model = A19Synth {
        fix: &fix,
        layers: (0..l as u32).collect(),
        ctx: [0x2a; 32],
        hash_load: false,
        record0: LayerRecord::of_block(0, &fix.blk, vec![]),
    };
    let root = scratch("w2-d55-seal");

    let run_case = |tag: &str, w2_on: bool, share: bool, window: usize, budget: u64| -> ([u64; 10], [u64; 5]) {
        crate::zk::set_host_fast_w2_for_test(Some(w2_on));
        set_a19_share_for_test(Some(share));
        set_ahead_for_test(Some(window), Some(1), Some(1));
        let out = root.join(tag);
        let hb = crate::zk::host_fast_w2_hits_for_test();
        let fb = crate::zk::host_fast_w2_fallbacks_for_test();
        let proved = d55_seal_and_prove(
            &model,
            D55OptIn::unreviewed_prototype(),
            &D55Run { workers: 2, out: &out, budget, test_receipt: true, events: false, turn: None },
        )
        .unwrap_or_else(|e| panic!("d55_seal_and_prove [{tag}]: {e}"));
        let ha = crate::zk::host_fast_w2_hits_for_test();
        let fa = crate::zk::host_fast_w2_fallbacks_for_test();
        // Verify from disk (and confirm 0 verifier W2 hits/fallbacks even when w2_on is true)
        let rep = RepeatBlock::new(&fix.blk, l);
        let fr = ForkRun::new(proved.statement(), D55OptIn::unreviewed_prototype()).expect("ForkRun");
        let (rc, _) = read_fork_receipt(&fr, &out).expect("read_fork_receipt");
        let vhb = crate::zk::host_fast_w2_hits_for_test();
        let vfb = crate::zk::host_fast_w2_fallbacks_for_test();
        verify_run_with_forks(&fr, &rep, &rc, 2).expect("verify_run_with_forks");
        assert_eq!(crate::zk::host_fast_w2_hits_for_test(), vhb, "[{tag}] verifier hit host_fast_w2");
        assert_eq!(crate::zk::host_fast_w2_fallbacks_for_test(), vfb, "[{tag}] verifier recorded host_fast_w2 fallback");
        // Byte-identical interior fork comparison against baseline hw0 proved whole on the exact same ForkRun:
        // (`prepare_endpoints` inside `d55_seal_and_prove` uses OS RNG for endpoint commitments, while
        // `SeededForks` seeds the commit phase and every fork; `a19_interior_forks_whole` replays the commit
        // phase and proves every interior fork under hw0, asserting `o.bytes == rc.forks[k]` byte-for-byte!)
        crate::zk::set_host_fast_w2_for_test(Some(false));
        let compared = a19_interior_forks_whole(&fr, &rep, &fix.planes, &|k| fix.witness(k), &rc);
        assert_eq!(compared, l - 2, "[{tag}] expected {} interior forks compared", l - 2);
        (
            std::array::from_fn(|i| ha[i] - hb[i]),
            std::array::from_fn(|i| fa[i] - fb[i]),
        )
    };

    let (base_h, base_f) = run_case("hw0-share1-win0", false, true, 0, u64::MAX);
    assert_eq!(base_h, [0; 10], "hw0 must record 0 W2 hits: {base_h:?}");
    assert_eq!(base_f, [0; 5], "hw0 must record 0 W2 fallbacks: {base_f:?}");

    let (w2_h, w2_f) = run_case("hw1-share1-win0", true, true, 0, u64::MAX);
    assert_eq!(w2_h[crate::zk::HF_W2_SEAL_HIST], l as u64, "hw1 (share=1, win=0) expected HF_W2_SEAL_HIST == {l}, got {w2_h:?}");
    assert_eq!(w2_f, [0; 5], "hw1 (share=1, win=0) unexpected W2 fallbacks: {w2_f:?}");

    let (win1_h, win1_f) = run_case("hw1-share1-win1", true, true, 1, u64::MAX);
    assert_eq!(win1_h[crate::zk::HF_W2_SEAL_HIST], (l - 1) as u64, "hw1 (share=1, win=1) expected HF_W2_SEAL_HIST == {}, got {win1_h:?}", l - 1);
    assert_eq!(win1_f, [0; 5], "hw1 (share=1, win=1) unexpected W2 fallbacks: {win1_f:?}");

    let (noshare_h, noshare_f) = run_case("hw1-share0-win0", true, false, 0, u64::MAX);
    assert_eq!(noshare_h[crate::zk::HF_W2_SEAL_HIST], 0, "hw1 (share=0) must not collect unused histograms: {noshare_h:?}");
    assert_eq!(noshare_f, [0; 5], "hw1 (share=0) must record 0 W2 fallbacks: {noshare_f:?}");

    eprintln!(
        "HOST-FAST-W2 [trained_block::d55_seal_and_prove L={l}]: hw0 == hw1 interior forks byte-identical (share1/win0, share1/win1, share0/win0); seal_hist=({},{},{}), fb=0",
        w2_h[crate::zk::HF_W2_SEAL_HIST],
        win1_h[crate::zk::HF_W2_SEAL_HIST],
        noshare_h[crate::zk::HF_W2_SEAL_HIST],
    );
}

// =========================================================================
// D90: 8B small receipt (compact /2 A/H block + J31 internal boundaries +
// 2 retained W16R2 external endpoints + legacy M) — Gates (1), (2), (3), (6)
// =========================================================================

fn d90_process_cpu_s() -> f64 {
    cpu_seconds()
}

fn d90_synthetic_8b_stack(profile: &str, l: usize) -> (Shape, BlockPublic, Vec<Vec<i16>>, Vec<Vec<i16>>, Vec<i16>, Vec<i16>) {
    let original = crate::private_block::range16_tests::built(profile);
    let (sh, data, public, ff) = crate::private_block::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public.clone(), ff.clone()).with_accuracy(data.clone());
    let mut s = 0usize;
    let x0 = loop {
        let input: Vec<i16> = (0..sh.tokens * sh.width).map(|i| ((i * 37 + 11 + s) % (41 + 20 * (s % 3))) as i16 - 20).collect();
        match witness::build_accuracy(&sh, &public, &ff, &data, &input) {
            Ok(_) => break input,
            Err(_) if s < 6 => s += 1,
            Err(e) => panic!("{}: no admissible synthetic input: {e}", sh.name),
        }
    };
    let ids = Ids::new(&sh).unwrap();
    let mut xs = vec![x0];
    let mut planes = Vec::with_capacity(l.saturating_sub(1));
    let mut input = Vec::new();
    let mut output = Vec::new();
    for k in 0..l {
        let w = witness::build_accuracy(&sh, &public, &ff, &data, &xs[k]).unwrap_or_else(|e| panic!("{}: layer {k}: {e}", sh.name));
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
    (sh, blk, xs, planes, input, output)
}

fn d90_build_statement(sh: &Shape, blk: &BlockPublic, l: usize, run_profile: &'static str, context: Digest, expected: ExpectedIo) -> RunStatement {
    let mut prov = Provenance::recipe("D90 8B small receipt fixture (public synthetic)", 1.0, [3; 32], [4; 32]);
    prov.rope_theta = crate::private_block::shape::trained_rope_theta(sh.profile).expect("pinned 8B RoPE base");
    prov.rope_scaling = crate::private_block::shape::trained_rope_scaling(sh.profile).expect("pinned 8B RoPE transform");
    let source = ModelSource {
        kind: SourceKind::PublicSyntheticRecipe,
        repo: "synthetic/d90-8b-j31".into(),
        revision: "d90".into(),
        weights_sha256: [0; 32],
        config_sha256: [0; 32],
        checkpoint_parameters: 0,
        checkpoint_layers: l as u32,
    };
    let r0 = LayerRecord::of_block(0, blk, vec![]);
    let records: Vec<LayerRecord> = (0..l)
        .map(|i| {
            let mut r = r0.clone();
            r.index = i as u32;
            r
        })
        .collect();
    let model = TrainedModelStatement::new_synthetic_at_trained_profile_for_tests(
        sh,
        run_profile,
        source,
        IntegerCalibration::as_the_code_proves(sh, &prov),
        records,
    )
    .expect("synthetic D90 8B model statement");
    let digest = blk.digest();
    let rs = RunShape::new(sh.clone(), l, run_profile).expect("D90 RunShape");
    RunStatement::new_bound_from_digests(rs, context, expected, vec![digest; l], &vec![crate::private_block::ENDPOINT_SCALES; l], &model).expect("D90 RunStatement")
}

/// D90 selector & profile unit checks (fast, runs in default lib suite with HL_GPU=0).
#[test]
fn d90_selector_guards_and_soundness_floor_accounting() {
    use crate::private_block::shape;
    let original = crate::private_block::range16_tests::built(shape::W16B6B_8B_T128_H24_V2);
    let (sh, data, public, ff) = crate::private_block::range16_tests::case(original, 3);
    let blk = BlockPublic::new(public, ff).with_accuracy(data);
    let ctx = [0x90u8; 32];
    let spec = IoSpec::new_shaped(&sh, ctx, 0, 0).unwrap();
    let expected = ExpectedIo::from_roots(spec, [0x11; 32], [0x22; 32]);
    let st = d90_build_statement(&sh, &blk, 32, run::RUN_PROFILE_W16B6J_8B_T128_DEV, ctx, expected.clone());

    // Wrong opt-ins must be refused:
    assert!(ForkRun::new(&st, D55OptIn::registered_profile()).is_err(), "registered_profile must refuse D90 dev profile");
    // Wrong L must be refused:
    let st_l2 = d90_build_statement(&sh, &blk, 2, run::RUN_PROFILE_W16B6J_8B_T128_DEV, ctx, expected.clone());
    assert!(ForkRun::new(&st_l2, D55OptIn::dev_8b_joint_j31()).is_err(), "J31 must refuse L != 32");
    // Wrong base with dev_8b_joint_j31 must be refused:
    let r13_sh = crate::private_block::range16_tests::built(shape::R13_8B_T128_H24);
    let (r13_sh, r13_data, r13_pub, r13_ff) = crate::private_block::range16_tests::case(r13_sh, 3);
    let r13_blk = BlockPublic::new(r13_pub, r13_ff).with_accuracy(r13_data);
    let r13_spec = IoSpec::new_shaped(&r13_sh, ctx, 0, 0).unwrap();
    let r13_st = d90_build_statement(&r13_sh, &r13_blk, 32, run::RUN_PROFILE_R13_8B_T128_H24, ctx, ExpectedIo::from_roots(r13_spec, [0x11; 32], [0x22; 32]));
    assert!(ForkRun::new(&r13_st, D55OptIn::dev_8b_joint_j31()).is_err(), "dev_8b_joint_j31 must refuse R13 base");
    // Sequential D12a verifier must refuse D90 base:
    let mut rep = RepeatBlock::new(&blk, 32);
    assert!(verify_run_with(&st, &mut rep, &[]).is_err(), "sequential D12a verifier must refuse D90 profile");

    // Valid D90 ForkRun constructs, passes census, and derives exact whole-run floor:
    let fr = ForkRun::new(&st, D55OptIn::dev_8b_joint_j31()).expect("D90 ForkRun");
    assert!(fr.is_joint_compact());
    assert!(!fr.is_registered());
    assert_eq!(fr.profile(), run::RUN_PROFILE_D55_W16B6J_8B_T128_DEV);
    let acct = fr.whole_run_accounting().expect("D90 whole-run accounting");
    assert_eq!(acct.openings, 34, "32 legacy M + 2 retained external endpoints");
    assert_eq!(acct.block_regime_openings, 2);
    assert!(acct.floor_bits >= 97, "expected >= 97-bit whole-run floor, got {} ({:.4})", acct.floor_bits, -acct.total_log2);
    eprintln!(
        "D90_ACCOUNTING profile={} openings={} floor_bits={} total_bits={:.4} col_bits={:.4} logup_bits={:.4} omitted_bits={:.4}",
        fr.profile(),
        acct.openings,
        acct.floor_bits,
        -acct.total_log2,
        -acct.column_log2,
        -acct.logup_log2,
        -acct.omitted_log2,
    );
}

/// D90 Gate (1): ONE compact 8B block (`W16B6B_8B_T128_H24_V2`) proves and verifies
/// (run guarded with both HL_GPU=0 and HL_GPU=1).
#[test]
#[ignore = "heavy: D90 Gate (1) single compact 8B block proof + verify; run guarded"]
fn d90_gate1_one_compact_8b_block_proves_and_verifies() {
    use crate::private_block::shape;
    let (sh, blk, xs, _planes, input, output) = d90_synthetic_8b_stack(shape::W16B6B_8B_T128_H24_V2, 1);
    let lay = Layout::for_shape(&sh).unwrap();
    let ntt = NttTables::new(protocol::ntt_log_at(&sh));
    assert_eq!(protocol::ntt_log_at(&sh), 21);
    let ctx = [0xD9u8; 32];
    let spec = IoSpec::new_shaped(&sh, ctx, crate::private_block::ENDPOINT_SCALES.0, crate::private_block::ENDPOINT_SCALES.1).unwrap();
    let (expected, externals) = prepare_endpoints(spec, &input, &output).unwrap();
    let [ein, eout] = protocol::check_endpoints(&sh, &expected, externals).unwrap();
    let wit = witness::build_accuracy(&sh, blk.attention(), blk.feed_forward(), blk.accuracy().unwrap(), &xs[0]).unwrap();
    let sealed = protocol::check_lookup_misses_sealed(&sh, &lay, &blk, wit, false).unwrap();

    let mut rng = ZkRng::from_os(b"d90-gate1-single-block-test/v1").unwrap();
    let mut tr_p = protocol::tagged_transcript(&sh, b"d90-gate1-single-block/1");
    let mut ph_p = timing::Phases::start();
    let mut phases = Vec::new();
    let mut tick = Instant::now();
    let cpu0 = d90_process_cpu_s();
    let t0 = Instant::now();
    let ahead = protocol::prove_core_before_sealed(&sh, &lay, &blk, sealed, &ntt, &mut rng, &mut ph_p, &mut phases, &mut tick, protocol::CoreHints::default()).unwrap();
    let core = protocol::prove_core_after_with(&sh, &lay, &blk, ahead, [&ein.data, &eout.data], &ntt, &mut rng, &mut tr_p, &mut ph_p, &mut phases, &mut tick, protocol::CoreHints::default()).unwrap();
    let in_open = pcs::open_zk_fast(&ein, &core.io_claims[0], &mut tr_p);
    let out_open = pcs::open_zk_fast(&eout, &core.io_claims[1], &mut tr_p);
    let prove_wall = t0.elapsed().as_secs_f64();
    let prove_cpu = d90_process_cpu_s() - cpu0;

    let tower_bytes = core.b6b_open.as_ref().expect("compact A/H tower bytes");
    let mut m_buf = Vec::new();
    core.mask_open.write_bytes(&mut m_buf);
    let mut ep_buf = Vec::new();
    in_open.write_bytes(&mut ep_buf);
    assert_eq!(m_buf.len(), 243_712, "legacy M opening must be 243,712 B");
    assert_eq!(ep_buf.len(), 761_728, "retained W16R2 8B endpoint opening must be 761,728 B");
    assert!(tower_bytes.len() > 700_000 && tower_bytes.len() < 1_000_000, "unexpected compact A/H tower size: {}", tower_bytes.len());

    // Verify block core + both external endpoints cleanly on CPU transcript replay
    let t_v = Instant::now();
    let mut tr_v = protocol::tagged_transcript(&sh, b"d90-gate1-single-block/1");
    let mut ph_v = timing::Phases::start();
    let empty = pcs::OpeningZk::default();
    let view = CoreView {
        b6b_open: Some(tower_bytes),
        a_root: core.a_root,
        h_root: core.h_root,
        mask_root: core.mask_root,
        slots: &core.slots,
        mask_open: &core.mask_open,
        a_open: &empty,
        h_open: &empty,
    };
    let ([ic, oc], _) = protocol::verify_core(&sh, &lay, &blk, view, &ntt, &mut tr_v, &mut ph_v).expect("Gate 1 verify_core");
    let ep = protocol::endpoint_pcs_params(&sh);
    let zko = ZkOpts::standard(&ep);
    let tag = sh.hash_tag();
    pcs::verify_zk_tagged(&ep, &zko, &protocol::commitment(expected.input, sh.endpoint_rows, sh.endpoint_log_n), &ic, &in_open, &ntt, &mut tr_v, &tag).expect("Gate 1 verify in_open");
    pcs::verify_zk_tagged(&ep, &zko, &protocol::commitment(expected.output, sh.endpoint_rows, sh.endpoint_log_n), &oc, &out_open, &ntt, &mut tr_v, &tag).expect("Gate 1 verify out_open");
    assert_eq!((tr_v.state(), tr_v.counter()), (tr_p.state(), tr_p.counter()));
    let verify_wall = t_v.elapsed().as_secs_f64();

    // Negative control on single block: tamper 1 byte of compact tower -> refused
    let mut bad_tower = tower_bytes.clone();
    let mid = bad_tower.len() / 2;
    bad_tower[mid] ^= 0x01;
    let mut tr_bad = protocol::tagged_transcript(&sh, b"d90-gate1-single-block/1");
    let mut ph_bad = timing::Phases::start();
    let bad_view = CoreView {
        b6b_open: Some(&bad_tower),
        a_root: core.a_root,
        h_root: core.h_root,
        mask_root: core.mask_root,
        slots: &core.slots,
        mask_open: &core.mask_open,
        a_open: &empty,
        h_open: &empty,
    };
    assert!(protocol::verify_core(&sh, &lay, &blk, bad_view, &ntt, &mut tr_bad, &mut ph_bad).is_err(), "tampered compact tower must be refused");

    eprintln!(
        "D90_GATE1_PASS gpu={} prove_wall_s={:.3} prove_cpu_s={:.3} verify_wall_s={:.3} tower_bytes={} legacy_m_bytes={} endpoint_bytes={}",
        std::env::var("HL_GPU").unwrap_or_else(|_| "unset".into()),
        prove_wall,
        prove_cpu,
        verify_wall,
        tower_bytes.len(),
        m_buf.len(),
        ep_buf.len(),
    );
}

/// D90 Gates (2), (3), and (6): Whole 32-block 8B D55 + J31 run on the exact synthetic
/// 8B shape that the 818,728,672 B anchor used.
/// - Gate (2): workers=1 and workers=6 parity (both prove & verify, plus disk dir roundtrip).
/// - Gate (3): rejection controls (damaged head/fork/tail, wrong selector, J site moved,
///   endpoint root swapped, stale fork state, unjoined claim).
/// - Gate (6): exact receipt byte breakdown, whole-run soundness floor, wall-s and CPU-s.
#[test]
#[ignore = "heavy: D90 Gates (2)/(3)/(6) full 32-block 8B compact+J31 D55 run; run guarded"]
fn d90_gate2_gate3_gate6_8b_j31_full_run() {
    use crate::private_block::shape;
    let l = 32usize;
    let builders: usize = env_or("HL_D90_BUILDERS", 8usize).max(1);
    let mode: String = env_or("HL_D90_MODE", "all".to_string()); // "all", "gate23", "bench"
    let bench_passes: usize = env_or("HL_D90_BENCH_PASSES", 2usize).max(1);

    let t_setup = Instant::now();
    let (sh, blk, xs, planes, input, output) = d90_synthetic_8b_stack(shape::W16B6B_8B_T128_H24_V2, l);
    let rep = RepeatBlock::new(&blk, l);
    let ctx = [0xD9u8; 32];
    let spec = IoSpec::new_shaped(&sh, ctx, crate::private_block::ENDPOINT_SCALES.0, crate::private_block::ENDPOINT_SCALES.1).unwrap();
    let (expected, externals_proto) = prepare_endpoints(spec.clone(), &input, &output).unwrap();
    let st = d90_build_statement(&sh, &blk, l, run::RUN_PROFILE_W16B6J_8B_T128_DEV, ctx, expected.clone());
    let fr = ForkRun::new(&st, D55OptIn::dev_8b_joint_j31()).expect("D90 ForkRun");
    let acct = fr.whole_run_accounting().expect("D90 accounting");
    eprintln!(
        "D90_SETUP setup_s={:.2} profile={} floor_bits={} total_bits={:.4} openings={}",
        t_setup.elapsed().as_secs_f64(),
        fr.profile(),
        acct.floor_bits,
        -acct.total_log2,
        acct.openings,
    );

    let make_chain = || -> Chain {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut got: Vec<(usize, Witness)> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..builders.min(l))
                .map(|_| {
                    let (next, xs, sh, blk) = (&next, &xs, &sh, &blk);
                    sc.spawn(move || {
                        let mut mine = Vec::new();
                        loop {
                            let k = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                            if k >= l {
                                break;
                            }
                            let w = witness::build_accuracy(sh, blk.attention(), blk.feed_forward(), blk.accuracy().unwrap(), &xs[k]).unwrap();
                            mine.push((k, w));
                        }
                        mine
                    })
                })
                .collect();
            hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        got.sort_by_key(|(k, _)| *k);
        Chain { witnesses: got.into_iter().map(|(_, w)| Some(w)).collect(), planes: planes.clone(), tamper: None }
    };

    let fresh_endpoints = || -> (RunStatement, Endpoints) {
        let (exp, ext) = prepare_endpoints(spec.clone(), &input, &output).unwrap();
        let st_i = d90_build_statement(&sh, &blk, l, run::RUN_PROFILE_W16B6J_8B_T128_DEV, ctx, exp);
        (st_i, ext)
    };
    drop(externals_proto);

    if mode == "all" || mode == "gate23" {
        // ---- GATE (2): workers=1 and workers=6 parity ----
        let (st1, ext1) = fresh_endpoints();
        let fr1 = ForkRun::new(&st1, D55OptIn::dev_8b_joint_j31()).unwrap();
        let mut ch1 = make_chain();
        let cpu1_0 = d90_process_cpu_s();
        let t1_0 = Instant::now();
        let (rc1, s1) = prove_run_with_forks(&fr1, &rep, &mut ch1, ext1, 1).expect("Gate 2 workers=1 prove");
        let w1_wall = t1_0.elapsed().as_secs_f64();
        let w1_cpu = d90_process_cpu_s() - cpu1_0;
        let tv1 = Instant::now();
        verify_run_with_forks(&fr1, &rep, &rc1, 1).expect("Gate 2 workers=1 verify (v=1)");
        verify_run_with_forks(&fr1, &rep, &rc1, 6).expect("Gate 2 workers=1 verify (v=6)");
        let v1_wall = tv1.elapsed().as_secs_f64();

        let (st6, ext6) = fresh_endpoints();
        let fr6 = ForkRun::new(&st6, D55OptIn::dev_8b_joint_j31()).unwrap();
        let mut ch6 = make_chain();
        let cpu6_0 = d90_process_cpu_s();
        let t6_0 = Instant::now();
        let (rc6, s6) = prove_run_with_forks(&fr6, &rep, &mut ch6, ext6, 6).expect("Gate 2 workers=6 prove");
        let w6_wall = t6_0.elapsed().as_secs_f64();
        let w6_cpu = d90_process_cpu_s() - cpu6_0;
        let tv6 = Instant::now();
        verify_run_with_forks(&fr6, &rep, &rc6, 1).expect("Gate 2 workers=6 verify (v=1)");
        verify_run_with_forks(&fr6, &rep, &rc6, 6).expect("Gate 2 workers=6 verify (v=6)");
        let v6_wall = tv6.elapsed().as_secs_f64();

        // Structural parity between workers=1 and workers=6:
        assert_eq!(rc1.head.len(), 112);
        assert_eq!(rc6.head.len(), 112);
        assert_eq!(rc1.forks.len(), 32);
        assert_eq!(rc6.forks.len(), 32);
        assert_eq!(rc1.tail.len(), rc6.tail.len());
        assert_eq!(rc1.tail.len(), 8 + 32 + 8 + 32 + 4 + 657_200 + 2 * 761_728 + 32);
        assert_eq!(s1.join_claim_bytes, s6.join_claim_bytes);
        assert_eq!(s1.generators, 33);
        assert_eq!(s6.generators, 33);
        assert!(rc1.bytes() < 39_500_000 && rc6.bytes() < 39_500_000, "receipt exceeded 39.5 MB ceiling: w1={} w6={}", rc1.bytes(), rc6.bytes());

        // Disk directory roundtrip (write_fork_receipt + verify_run_with_forks_from_dir)
        let dir = std::env::var("HL_D90_OUT_DIR")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|_| std::env::temp_dir().join(format!("d90_gate2_dir_{}", std::process::id())));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let written = write_fork_receipt(&dir, &rc6).expect("Gate 2 write_fork_receipt");
        let verified = verify_run_with_forks_from_dir(&fr6, &rep, &dir, 6).expect("Gate 2 verify_run_with_forks_from_dir");
        assert_eq!(written, verified, "written and verified frame SHA-256 lists must match");
        if std::env::var("HL_D90_OUT_DIR").is_err() {
            let _ = std::fs::remove_dir_all(&dir);
        }

        let forks_sum_1: usize = rc1.forks.iter().map(Vec::len).sum();
        let forks_sum_6: usize = rc6.forks.iter().map(Vec::len).sum();
        eprintln!(
            "D90_GATE2_PASS w1_bytes={} (head={} forks={} tail={}) w1_wall_s={:.3} w1_cpu_s={:.3} w1_commit_s={:.3} w1_forks_s={:.3} w1_join_s={:.3} v1_s={:.3} | w6_bytes={} (head={} forks={} tail={}) w6_wall_s={:.3} w6_cpu_s={:.3} w6_commit_s={:.3} w6_forks_s={:.3} w6_join_s={:.3} v6_s={:.3}",
            rc1.bytes(), rc1.head.len(), forks_sum_1, rc1.tail.len(), w1_wall, w1_cpu, s1.commit_s, s1.forks_s, s1.join_s, v1_wall,
            rc6.bytes(), rc6.head.len(), forks_sum_6, rc6.tail.len(), w6_wall, w6_cpu, s6.commit_s, s6.forks_s, s6.join_s, v6_wall,
        );

        // ---- GATE (3): Rejection controls ----
        // (3a) Damaged frames: head (j_root & s0_tag), fork (tower & M & swap), tail (J31 & in_open & out_open & end_tag)
        let mut rc_bad = rc6.clone();
        rc_bad.head[50] ^= 0x01; // flip j_root byte
        assert!(verify_run_with_forks(&fr6, &rep, &rc_bad, 2).is_err(), "Gate 3a: damaged head j_root must be refused");

        let mut rc_bad = rc6.clone();
        rc_bad.head[90] ^= 0x01; // flip s0_tag byte
        assert!(verify_run_with_forks(&fr6, &rep, &rc_bad, 2).is_err(), "Gate 3a: damaged head s0_tag must be refused");

        let mut rc_bad = rc6.clone();
        let flen = rc_bad.forks[5].len();
        rc_bad.forks[5][flen - 100] ^= 0x01; // flip compact tower byte
        assert!(verify_run_with_forks(&fr6, &rep, &rc_bad, 2).is_err(), "Gate 3a: damaged fork compact tower must be refused");

        let mut rc_bad = rc6.clone();
        rc_bad.forks[5][26_800] ^= 0x01; // flip legacy M byte
        assert!(verify_run_with_forks(&fr6, &rep, &rc_bad, 2).is_err(), "Gate 3a: damaged fork M opening must be refused");

        let mut rc_bad = rc6.clone();
        rc_bad.forks.swap(1, 2);
        assert!(verify_run_with_forks(&fr6, &rep, &rc_bad, 2).is_err(), "Gate 3a: swapped fork frames must be refused");

        let mut rc_bad = rc6.clone();
        rc_bad.tail[100] ^= 0x01; // flip J31 payload byte
        assert!(verify_run_with_forks(&fr6, &rep, &rc_bad, 2).is_err(), "Gate 3a: damaged tail J31 payload must be refused");

        let mut rc_bad = rc6.clone();
        let tlen = rc_bad.tail.len();
        rc_bad.tail[tlen - 761_728 - 200] ^= 0x01; // flip in_open byte
        assert!(verify_run_with_forks(&fr6, &rep, &rc_bad, 2).is_err(), "Gate 3a: damaged tail in_open must be refused");

        let mut rc_bad = rc6.clone();
        rc_bad.tail[tlen - 200] ^= 0x01; // flip out_open byte
        assert!(verify_run_with_forks(&fr6, &rep, &rc_bad, 2).is_err(), "Gate 3a: damaged tail out_open must be refused");

        // (3b) Wrong selector: offer D90 J31 receipt to a legacy W16R2 8B D55 verifier
        let leg_orig = crate::private_block::range16_tests::built(shape::W16R2_8B_T128_H24);
        let (leg_sh, leg_data, leg_pub, leg_ff) = crate::private_block::range16_tests::case(leg_orig, 3);
        let leg_blk = BlockPublic::new(leg_pub, leg_ff).with_accuracy(leg_data);
        let leg_rep = RepeatBlock::new(&leg_blk, l);
        let leg_spec = IoSpec::new_shaped(&leg_sh, ctx, 0, 0).unwrap();
        let leg_run_p = crate::private_block::w16_privacy_gate_tests::W16_TEST_RUN_PROFILES
            .iter()
            .find(|(_, b)| *b == shape::W16R2_8B_T128_H24)
            .map(|(r, _)| *r)
            .unwrap();
        let leg_st = d90_build_statement(&leg_sh, &leg_blk, l, leg_run_p, ctx, ExpectedIo::from_roots(leg_spec, st6.expected.input, st6.expected.output));
        let leg_fr = ForkRun::new(&leg_st, D55OptIn::unreviewed_prototype()).unwrap();
        assert!(verify_run_with_forks(&leg_fr, &leg_rep, &rc6, 2).is_err(), "Gate 3b: legacy W16R2 D55 verifier must refuse D90 J31 receipt");

        // (3c) Endpoint root swapped (swap input & output roots in statement)
        let swapped_exp = ExpectedIo::from_roots(st6.expected.spec.clone(), st6.expected.output, st6.expected.input);
        let swapped_st = d90_build_statement(&sh, &blk, l, run::RUN_PROFILE_W16B6J_8B_T128_DEV, ctx, swapped_exp);
        let swapped_fr = ForkRun::new(&swapped_st, D55OptIn::dev_8b_joint_j31()).unwrap();
        assert!(verify_run_with_forks(&swapped_fr, &rep, &rc6, 2).is_err(), "Gate 3c: swapped endpoint roots must be refused");

        // (3d) J site moved: BOTH prover-side refusal AND verifier-side refusal against real valid JointProof
        let (st_m, ext_m) = fresh_endpoints();
        let fr_m = ForkRun::new(&st_m, D55OptIn::dev_8b_joint_j31()).unwrap();
        let mut ch_m = make_chain();
        let moved_prover_err = prove_run_with_forks_tampered(&fr_m, &rep, &mut ch_m, ext_m, 6, ForkTamper::JointSiteMoved { a: 0, b: 2 }, true)
            .err()
            .expect("Gate 3d-1: prover must refuse inconsistent moved J site");
        assert!(moved_prover_err.contains("ProverSum"), "Gate 3d-1: expected ProverSum refusal, got: {moved_prover_err}");

        // Gate 3d-2: verifier-side refusal when a J site is moved (site swapped OR offset shifted)
        // on a REAL honest JointProof (with non-vacuous positive control first).
        {
            let cfg = crate::private_block::joint_boundary::JointConfig::LLAMA_8B_J31;
            let ntt_v = NttTables::new(st6.rs().ntt_log());
            let mut tr_base = fr6.transcript().unwrap();
            let bind_v = tr_base.state();
            let (j_root_v, _s0_v) = crate::private_block::wire::fork::decode_compact_head(&rc6.head, &bind_v, l).unwrap();
            let mut tr_s1 = fr6.s0_joint(cfg, &j_root_v).unwrap();
            let mut seen_v = Vec::with_capacity(l);
            for k in 0..l {
                let s = verify_one_fork(&fr6, &rep, &[], Some(j_root_v), &ntt_v, &bind_v, k, &rc6.forks[k]).unwrap();
                let jc = s.joint_claims.as_ref().unwrap();
                let ic_j = if k == 0 { s.claims[0].clone() } else { jc.join_zclaims(crate::private_block::joint_boundary::Lane::In) };
                let oc_j = if k + 1 == l { s.claims[1].clone() } else { jc.join_zclaims(crate::private_block::joint_boundary::Lane::Out) };
                absorb_join(&mut tr_s1, k, &s.end.0, s.end.1, &ic_j, &oc_j);
                seen_v.push(s);
            }
            close_join(&mut tr_s1, l);
            let j_tower_v = crate::private_block::joint_boundary::installed_tower_for(cfg).unwrap();
            let j_codec_v = astra_column_multiproof::wide::JointWire::new(&j_tower_v).unwrap();
            let (tail_v, _) = crate::private_block::wire::fork::decode_compact_tail(&rc6.tail, &sh, &bind_v, l, j_codec_v.encoded_len(), &position_tag(&tr_s1)).unwrap();
            let jp_v = j_codec_v.decode(&tail_v.joint_wire).unwrap();
            let honest_jc: Vec<_> = seen_v.into_iter().map(|s| s.joint_claims.unwrap()).collect();

            // Non-vacuous positive control: honest sites verify
            let mut tr_ok = fr6.transcript().unwrap();
            let jv_ok = crate::private_block::joint_boundary::ForkJointVerifier::begin(cfg, j_root_v, &mut tr_ok, &st6.context, fr6.boundary_scale().unwrap()).unwrap();
            let mut tr_s1_ok = fr6.s0_joint(cfg, &j_root_v).unwrap();
            for (k, jc) in honest_jc.iter().enumerate() {
                let s = verify_one_fork(&fr6, &rep, &[], Some(j_root_v), &ntt_v, &bind_v, k, &rc6.forks[k]).unwrap();
                let ic_j = if k == 0 { s.claims[0].clone() } else { jc.join_zclaims(crate::private_block::joint_boundary::Lane::In) };
                let oc_j = if k + 1 == l { s.claims[1].clone() } else { jc.join_zclaims(crate::private_block::joint_boundary::Lane::Out) };
                absorb_join(&mut tr_s1_ok, k, &s.end.0, s.end.1, &ic_j, &oc_j);
            }
            close_join(&mut tr_s1_ok, l);
            jv_ok.finish(honest_jc.clone(), &mut tr_s1_ok, &ntt_v, &jp_v).expect("Gate 3d-2 positive control must pass");

            // Negative control A: move site out(0) <-> in(2)
            let mut swapped_jc = honest_jc.clone();
            let (left, right) = swapped_jc.split_at_mut(2);
            left[0].tamper_swap_out_with_in(&mut right[0]).unwrap();
            let mut tr_sw = fr6.transcript().unwrap();
            let jv_sw = crate::private_block::joint_boundary::ForkJointVerifier::begin(cfg, j_root_v, &mut tr_sw, &st6.context, fr6.boundary_scale().unwrap()).unwrap();
            let mut tr_s1_sw = tr_s1;
            assert!(jv_sw.finish(swapped_jc, &mut tr_s1_sw, &ntt_v, &jp_v).is_err(), "Gate 3d-2a: verifier must refuse swapped J site");

            // Negative control B: shift site out(0)'s column offset -> refused
            let mut shifted_jc = honest_jc;
            shifted_jc[0].tamper_move_site_offset(crate::private_block::joint_boundary::Lane::Out, 1).unwrap();
            let mut tr_sh = fr6.transcript().unwrap();
            let jv_sh = crate::private_block::joint_boundary::ForkJointVerifier::begin(cfg, j_root_v, &mut tr_sh, &st6.context, fr6.boundary_scale().unwrap()).unwrap();
            let mut tr_s1_sh = fr6.s0_joint(cfg, &j_root_v).unwrap();
            assert!(jv_sh.finish(shifted_jc, &mut tr_s1_sh, &ntt_v, &jp_v).is_err(), "Gate 3d-2b: verifier must refuse offset-moved J site");
        }

        // (3e) Stale fork state & ClaimNotJoined (with forged tags)
        let (st_s, ext_s) = fresh_endpoints();
        let fr_s = ForkRun::new(&st_s, D55OptIn::dev_8b_joint_j31()).unwrap();
        let mut ch_s = make_chain();
        let (rc_s, _) = prove_run_with_forks_tampered(&fr_s, &rep, &mut ch_s, ext_s, 6, ForkTamper::StaleForkState { block: 1 }, true)
            .expect("Gate 3e stale prover completes");
        assert!(verify_run_with_forks(&fr_s, &rep, &rc_s, 6).is_err(), "Gate 3e: stale fork state must be refused");

        let (st_c, ext_c) = fresh_endpoints();
        let fr_c = ForkRun::new(&st_c, D55OptIn::dev_8b_joint_j31()).unwrap();
        let mut ch_c = make_chain();
        let (rc_c, _) = prove_run_with_forks_tampered(&fr_c, &rep, &mut ch_c, ext_c, 6, ForkTamper::ClaimNotJoined { block: 1 }, true)
            .expect("Gate 3e unjoined-claim prover completes");
        assert!(verify_run_with_forks(&fr_c, &rep, &rc_c, 6).is_err(), "Gate 3e: unjoined claim must be refused");

        eprintln!("D90_GATE3_PASS controls=15/15 refused (head_jroot, head_s0, fork_tower, fork_m, fork_swap, tail_j31, tail_in, tail_out, wrong_selector, endpoint_root_swapped, j_site_moved_prover, j_site_moved_verifier_swap, j_site_moved_verifier_offset, stale_fork_state, claim_not_joined)");
    }

    if mode == "all" || mode == "bench" {
        // ---- GATE (6): Warm + timed 6-worker benchmark ----
        for pass in 0..bench_passes {
            let (st_b, ext_b) = fresh_endpoints();
            let fr_b = ForkRun::new(&st_b, D55OptIn::dev_8b_joint_j31()).unwrap();
            let mut ch_b = make_chain();
            let cpu0 = d90_process_cpu_s();
            let t0 = Instant::now();
            let (rc_b, sb) = prove_run_with_forks(&fr_b, &rep, &mut ch_b, ext_b, 6).expect("Gate 6 bench prove");
            let wall_s = t0.elapsed().as_secs_f64();
            let cpu_s = d90_process_cpu_s() - cpu0;
            let vcpu0 = d90_process_cpu_s();
            let tv0 = Instant::now();
            verify_run_with_forks(&fr_b, &rep, &rc_b, 6).expect("Gate 6 bench verify");
            let vwall_s = tv0.elapsed().as_secs_f64();
            let vcpu_s = d90_process_cpu_s() - vcpu0;
            let forks_bytes: usize = rc_b.forks.iter().map(Vec::len).sum();
            let min_fork = rc_b.forks.iter().map(Vec::len).min().unwrap_or(0);
            let max_fork = rc_b.forks.iter().map(Vec::len).max().unwrap_or(0);
            eprintln!(
                "D90_GATE6_PASS pass={pass} total_bytes={} head_bytes={} forks_bytes={} min_fork={} max_fork={} tail_bytes={} floor_bits={} total_bits={:.4} prove_wall_s={:.3} prove_cpu_s={:.3} commit_s={:.3} forks_s={:.3} join_s={:.3} verify_wall_s={:.3} verify_cpu_s={:.3} ratio_vs_818m={:.2}",
                rc_b.bytes(),
                rc_b.head.len(),
                forks_bytes,
                min_fork,
                max_fork,
                rc_b.tail.len(),
                acct.floor_bits,
                -acct.total_log2,
                wall_s,
                cpu_s,
                sb.commit_s,
                sb.forks_s,
                sb.join_s,
                vwall_s,
                vcpu_s,
                818_728_672.0 / rc_b.bytes() as f64,
            );
        }
    }
}

#[test]
fn d101_fork_turn_gate_and_slot_pool_unit() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Barrier;

    // 1. Pure turn-width policy and ForkTurnGate (zero process-global mutation):
    //    width=2 admits two threads simultaneously and recovers its permit on panic.
    assert_eq!(d101_fork_turn_width_of(2, 0), 1);
    assert_eq!(d101_fork_turn_width_of(2, 8), 2);
    assert_eq!(d101_fork_turn_width_of(1, 8), 1);
    assert_eq!(ForkTurnGate::new(1).width(), 1);
    assert_eq!(ForkTurnGate::new(2).width(), 2);

    let gate = ForkTurnGate::new(2);
    let inside = AtomicUsize::new(0);
    let peak = AtomicUsize::new(0);
    let b2 = Barrier::new(2);
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                let _p = gate.acquire();
                let cur = inside.fetch_add(1, Ordering::SeqCst) + 1;
                peak.fetch_max(cur, Ordering::SeqCst);
                b2.wait();
                inside.fetch_sub(1, Ordering::SeqCst);
            });
        }
    });
    assert_eq!(peak.load(Ordering::SeqCst), 2);
    assert_eq!(inside.load(Ordering::SeqCst), 0);

    // Panic inside a permit drops the permit and never deadlocks subsequent acquires.
    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _p = gate.acquire();
        panic!("simulated worker panic");
    }));
    let p1 = gate.acquire();
    let p2 = gate.acquire();
    drop((p1, p2));

    // 2. Shared ForkSlotPool enforces strict slot cap W, observes 2-lane overlap,
    //    and recovers slots cleanly after a panic.
    let pool = ForkSlotPool::new(3, 1).unwrap();
    let active = AtomicUsize::new(0);
    let peak_active = AtomicUsize::new(0);
    let lane_bar = Barrier::new(2);
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                let _lg = pool.enter_lane();
                lane_bar.wait();
                for _ in 0..6 {
                    let permit = pool.acquire();
                    let cur = active.fetch_add(1, Ordering::SeqCst) + 1;
                    peak_active.fetch_max(cur, Ordering::SeqCst);
                    std::thread::yield_now();
                    active.fetch_sub(1, Ordering::SeqCst);
                    drop(permit);
                }
            });
        }
    });
    let st = pool.stats();
    assert_eq!(st.acquisitions, 12);
    assert_eq!(st.peak_lanes, 2);
    assert!(st.overlap_acquisitions > 0);
    assert!(st.peak_active <= 3 && peak_active.load(Ordering::SeqCst) <= 3);

    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _p = pool.acquire();
        panic!("simulated slot panic");
    }));
    let permits: Vec<_> = (0..3).map(|_| pool.acquire()).collect();
    assert_eq!(permits.len(), 3);
    drop(permits);

    // 3. One-worker / W=1 edge case (lanes=2, workers=1, W=1): even though the
    //    prover turn width is 2, a 1-slot ForkSlotPool strictly serializes both
    //    lanes' single workers so peak active `prove_on` never exceeds 1.
    assert_eq!(d101_fork_turn_width_of(2, 1), 2);
    let pool1 = ForkSlotPool::new(1, 1).unwrap();
    let active1 = AtomicUsize::new(0);
    let peak1 = AtomicUsize::new(0);
    let bar1 = Barrier::new(2);
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                let _lg = pool1.enter_lane();
                bar1.wait();
                for _ in 0..4 {
                    let permit = pool1.acquire();
                    let cur = active1.fetch_add(1, Ordering::SeqCst) + 1;
                    peak1.fetch_max(cur, Ordering::SeqCst);
                    std::thread::yield_now();
                    active1.fetch_sub(1, Ordering::SeqCst);
                    drop(permit);
                }
            });
        }
    });
    let st1 = pool1.stats();
    assert_eq!(st1.acquisitions, 8);
    assert_eq!(st1.peak_lanes, 2);
    assert_eq!(st1.peak_active, 1);
    assert_eq!(peak1.load(Ordering::SeqCst), 1);
}

#[cfg(all(target_os = "macos", feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[path = "d101_j31_stream.rs"]
mod d101_j31_stream;
