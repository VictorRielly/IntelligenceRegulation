//! **THE CLASSIFIER RUN** (DESIGN_CLASSIFIER v2, rung R-C1): ONE transcript,
//! `L + 2` stages — stage IN-C, the `L` blocks (unchanged), stage OUT-C —
//! under the classifier run profile. One external endpoint (the input token
//! plane: template and content); the PUBLIC verdict in the statement.
//!
//! **The sealing pass (ruling H-1, the t34 lesson applied up front).** Before
//! the run header exists the prover checks every input-provokable refusal:
//! stage IN-C's lookup, template ids and control-id rule, the input
//! endpoint's sealed plane, every block's CS-1 / CS-4 / CS-6 check and its
//! CS-3 lookup-miss check, and stage OUT-C's bytes, limb pads and the
//! verdict-margin identity. A refused run builds no header and hands the sink
//! nothing. A new file; the frozen next-token run is untouched.
//!
//! **ROUND 14 (REVIEW_R13 N-r13-1):** the prover and the verifier take
//! [`BoundClassifierTables`] only (derived from the pinned tensor for the
//! statement's trained statement; `super::classify_tied`) and refuse tables
//! bound to anything else than the statement names. A short item's run reads
//! the public verdict row `P0 + n + S - 1` (round 14, DESIGN v2.4 §15).

use super::super::boundary::{self, BoundarySpec, PreparedBoundary};
use super::super::layout::{Ids, A_X, A_X2};
use super::super::protocol::{self, CoreView};
use super::super::timing;
use super::super::wire::{self, Segment};
use super::super::witness::Witness;
use super::super::BlockPublic;
use super::classify::*;
use super::classify_tied::BoundClassifierTables;
use super::run::{BlockPin, ResidentBlocks, TokenBlocks, VerifierPolicy};
use super::stage_in::StageInWitness;
use super::stage_out_c::{OutCValues, StageOutCWitness};
use super::*;
use crate::ntt::NttTables;
use crate::pcs::{self, CommittedZk, ZkOpts};
use crate::zk::ZkRng;

fn position_tag(tr: &Transcript) -> [u8; 32] {
    let mut c = Transcript::clone_state(tr);
    let v = c.challenge_fp2_vec(2);
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&v[0].to_bytes());
    out[16..].copy_from_slice(&v[1].to_bytes());
    out
}

/// The private inputs of a classifier run, one stage at a time (a test
/// source may lie about any of them: the tamper controls).
pub(crate) trait ClassifyRunSource {
    fn stage_in(&mut self) -> Result<(StageInWitness, Vec<i16>), String>;
    fn witness(&mut self, k: usize, blk: &BlockPublic, sh: &Shape) -> Result<Witness, String>;
    /// **[W2-2]** Ownership-bound witness + optional sealing-pass histograms collected by
    /// [`protocol::check_lookup_misses_sealed`] (`HL_HOST_FAST_W2=1`). Default implementation
    /// wraps [`Self::witness`] with no histograms so every existing source stays unchanged.
    fn witness_sealed(&mut self, k: usize, blk: &BlockPublic, sh: &Shape) -> Result<protocol::SealedWitness, String> {
        self.witness(k, blk, sh).map(protocol::SealedWitness::unsealed)
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String>;
    fn stage_out(&mut self) -> Result<StageOutCWitness, String>;
    fn seal_check(&mut self, k: usize, blk: &BlockPublic, sh: &Shape, check: &mut dyn FnMut(&Witness) -> Result<(), String>) -> Result<(), String>;
}

#[derive(Debug, Default)]
pub(crate) struct ClassifyRunStats {
    pub prove_s: Vec<f64>,
    pub segment_bytes: Vec<usize>,
}

#[cfg(test)]
thread_local! {
    /// test only: classifier run headers built on this thread
    static CLASSIFY_HEADERS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// test only: classifier run headers built on this thread so far
#[cfg(test)]
pub(crate) fn classify_headers() -> u64 {
    CLASSIFY_HEADERS.with(|c| c.get())
}

pub(crate) fn stage_block_is_the_statements(st: &ClassifyRunStatement, k: usize, blk: &BlockPublic, cs6: bool) -> Result<(), String> {
    stage_block_is_the_statements_at(st, k, blk, &st.stage_shape(k)?, cs6)
}

/// [`stage_block_is_the_statements`] at the stage shape `ssh` the caller derived (the same
/// checks, order and refusals)
fn stage_block_is_the_statements_at(st: &ClassifyRunStatement, k: usize, blk: &BlockPublic, ssh: &Shape, cs6: bool) -> Result<(), String> {
    blk.check_for_shape(ssh).map_err(|e| format!("classifier run: block {k}: {e}"))?;
    if cs6 && blk.digest() != st.block_digests[k] {
        return Err(format!("classifier run: ruling CS-6 — block {k} is not the block the statement names"));
    }
    Ok(())
}

/// **[A26] the prover's** [`stage_block_is_the_statements`] (the same checks, in the same
/// order, with the same refusals), returning the record of its passed CS-1 / CS-4 check: the
/// very block object and the stage shape (`protocol::CheckedPublic`, A17's record), which
/// `prove_core_with` honours only for that object at an equal shape. With a resident server's
/// `kept` record for this very object (`HL_A26_KEPT`, see [`prove_classify_run_with`]), the
/// CS-1 / CS-4 pass recorded on it at startup at an equal shape stands for the check (D74's
/// conditions; any other shape is checked) and CS-6 compares its kept digest (D72's).
fn stage_block_kept<'b>(st: &ClassifyRunStatement, k: usize, blk: &'b BlockPublic, cs6: bool, kept: Option<&'b super::super::run::fork::KeptBlock>) -> Result<protocol::CheckedPublic<'b>, String> {
    let ssh = st.stage_shape(k)?;
    // only a record made on this very object
    let kept = kept.filter(|kb| std::ptr::eq(kb.block(), blk));
    let rec = match kept.and_then(|kb| protocol::CheckedPublic::of_kept(kb, &ssh)) {
        Some(r) => r,
        None => protocol::CheckedPublic::check(blk, &ssh).map_err(|e| format!("classifier run: block {k}: {e}"))?,
    };
    if cs6 {
        let digest = match kept {
            Some(kb) => kb.digest(),
            None => blk.digest(),
        };
        if digest != st.block_digests[k] {
            return Err(format!("classifier run: ruling CS-6 — block {k} is not the block the statement names"));
        }
    }
    Ok(rec)
}

/// [A26] `HL_A26_RUN_RECORD` (default on; `0`: `prove_core` re-checks the block, as before)
fn a26_run_record_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("HL_A26_RUN_RECORD").map(|v| v != "0").unwrap_or(true))
}

/// [A26] `HL_A26_KEPT` (default OFF; `1`: a resident classifier server's prover takes its
/// startup records for CS-1 / CS-4 / CS-6, see [`prove_classify_run_with`]). Off by default:
/// D72 and D74 were read for `stack-serve` and the D55 preflight; their reading for
/// `classify-serve` is the security owner's to give.
fn a26_kept_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    #[cfg(test)]
    match A26_KEPT_TEST.load(std::sync::atomic::Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    *ON.get_or_init(|| std::env::var("HL_A26_KEPT").map(|v| v == "1").unwrap_or(false))
}

/// [A26] `HL_A26_VERIFY_ONCE` (default ON, ruling D96, which amends D72's and D74's clause
/// that the verifier keeps all its checks for this one repeat; `0`: the stage loop repeats
/// every check, as before). Over a resident source that pins its blocks, the verifier's stage
/// loop does not repeat its pre-header pass's CS-1 / CS-4 / CS-6 on the very object that pass
/// checked and hashed in the same call, at an equal stage shape. D96's conditions, as built:
/// (i) no path writes a resident block (`results/zk60_claude_verify_once_20261201/README.md`
/// lists the audit, and [`a26_verify_once_takes_the_pass`]'s callers read blocks through `&`
/// only); (ii) the pass's record holds a [`BlockPin`], an owned share of the object, until the
/// stage loop has read it, so an equal address is that object; (iii) the stage shape must equal
/// the one checked, by `Shape: PartialEq`, or the check runs again; (iv) a check that runs
/// refuses by its own name ([`stage_block_is_the_statements`], unchanged); (v) the pre-header
/// pass checks and hashes every block once per verification, whatever the switch.
fn a26_verify_once_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    #[cfg(test)]
    match A26_VERIFY_ONCE_TEST.with(|c| c.get()) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    *ON.get_or_init(|| std::env::var("HL_A26_VERIFY_ONCE").map(|v| v != "0").unwrap_or(true))
}

#[cfg(test)]
thread_local! {
    /// TEST BUILDS ONLY: `HL_A26_VERIFY_ONCE`'s override on this thread (0 the environment,
    /// 1 off, 2 on); thread-local, so concurrent tests do not move each other's switch
    static A26_VERIFY_ONCE_TEST: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
    /// TEST BUILDS ONLY: the verifier's stage-loop CS-1 / CS-4 / CS-6 checks run on this thread
    static A26_STAGE_CHECKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// TEST BUILDS ONLY: set `HL_A26_VERIFY_ONCE`'s override on this thread (0 the environment,
/// 1 off, 2 on)
#[cfg(test)]
pub(crate) fn set_a26_verify_once_for_test(v: u8) {
    A26_VERIFY_ONCE_TEST.with(|c| c.set(v));
}

/// TEST BUILDS ONLY: the verifier's stage-loop CS-1 / CS-4 / CS-6 checks run on this thread
/// so far (the repeats `HL_A26_VERIFY_ONCE` skips)
#[cfg(test)]
pub(crate) fn a26_stage_checks() -> u64 {
    A26_STAGE_CHECKS.with(|c| c.get())
}

/// **[A26, D96] the verifier's pre-header pass record for one block**: the object it checked
/// and hashed, PINNED (an owned share of it, held until the stage loop has read the block), and
/// the stage shape it was checked at
pub(crate) struct VerifyPassed {
    pin: BlockPin,
    shape: Shape,
}

impl VerifyPassed {
    /// the record of a pass that just succeeded on `blk` at `shape`: only when `pin` names that
    /// very object (`None` otherwise, and the stage loop then checks the block again)
    pub(crate) fn of(pin: BlockPin, blk: &BlockPublic, shape: &Shape) -> Option<VerifyPassed> {
        std::ptr::eq(pin.block(), blk).then(|| VerifyPassed { pin, shape: shape.clone() })
    }
}

/// **[A26, D96] whether the verifier's stage loop takes its pre-header pass for `blk` at the
/// stage shape `ssh`**: only when the pass recorded this very object (its pin, still held, makes
/// an equal address that object and no other: D96 (ii)) at a shape equal to `ssh` (D96 (iii)).
/// A replaced object, another shape or no record: `false`, and the full check runs.
pub(crate) fn a26_verify_once_takes_the_pass(rec: Option<&VerifyPassed>, blk: &BlockPublic, ssh: &Shape) -> bool {
    rec.is_some_and(|p| std::ptr::eq(p.pin.block(), blk) && p.shape == *ssh)
}

/// **The verifier's stage-loop CS-1 / CS-4 / CS-6 for block `k`**, unless (D96)
/// [`a26_verify_once_takes_the_pass`] takes the pre-header pass on this very object at this
/// shape. A check that runs is [`stage_block_is_the_statements`]'s at `ssh` (the caller passes
/// `st.stage_shape(k)`), refusing by its own names.
pub(crate) fn verify_stage_block(st: &ClassifyRunStatement, k: usize, blk: &BlockPublic, ssh: &Shape, rec: Option<&VerifyPassed>) -> Result<(), String> {
    if a26_verify_once_takes_the_pass(rec, blk, ssh) {
        return Ok(());
    }
    #[cfg(test)]
    A26_STAGE_CHECKS.with(|c| c.set(c.get() + 1));
    stage_block_is_the_statements_at(st, k, blk, ssh, true)
}

/// TEST BUILDS ONLY: `HL_A26_KEPT`'s override (0 the environment, 1 off, 2 on; process-wide;
/// the kept records change no byte, so a concurrent test sees the same receipts)
#[cfg(test)]
pub(crate) static A26_KEPT_TEST: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

fn endpoint_is_the_witnesss(ep: &CommittedZk, spec: &super::super::endpoint_g::EndpointSpecG, plane: &[Fp]) -> Result<(), String> {
    if plane.len() != spec.len() || ep.data.len() < spec.len() || ep.data[..spec.len()] != *plane {
        return Err("classifier: the input token endpoint's sealed plane is not stage IN-C's (refused in the sealing pass, before any header)".into());
    }
    Ok(())
}

/// **THE CLASSIFIER RUN PROVER** over a resident slice of blocks
pub(crate) fn prove_classify_run(
    st: &ClassifyRunStatement,
    blocks: &[BlockPublic],
    tables: &BoundClassifierTables,
    src: &mut dyn ClassifyRunSource,
    owner: CommittedZk,
    sink: &mut dyn FnMut(usize, Vec<u8>) -> Result<(), String>,
) -> Result<(ClassifyRunStats, Decommitment), String> {
    prove_classify_run_with(st, &mut ResidentBlocks(blocks), None, tables, src, owner, None, sink)
}

#[cfg(test)]
pub(crate) enum WriterFaultForTest {
    /// Return `Err` from the writer thread on `segment_index` before calling `SegmentSink::accept`.
    ErrAtSegment(usize),
    /// Panic on the writer thread when processing `segment_index` before calling `SegmentSink::accept`.
    PanicAtSegment(usize),
    /// Hold the writer thread on `hold_segment` until `release` is set (after setting `entered = true`),
    /// then let it finish `hold_segment` and record in `abort_skipped` if the next queued job sees `abort == true`.
    HoldThenCheckAbort {
        hold_segment: usize,
        entered: std::sync::Arc<std::sync::atomic::AtomicBool>,
        release: std::sync::Arc<std::sync::atomic::AtomicBool>,
        abort_skipped: std::sync::Arc<std::sync::atomic::AtomicBool>,
    },
}

#[cfg(test)]
struct WriterTestHooks {
    fault: Option<std::sync::Arc<WriterFaultForTest>>,
    active: Option<std::sync::Arc<std::sync::atomic::AtomicUsize>>,
    fail_after_block: Option<usize>,
}

#[cfg(test)]
thread_local! {
    static WRITER_TEST_HOOKS: std::cell::RefCell<WriterTestHooks> = const {
        std::cell::RefCell::new(WriterTestHooks { fault: None, active: None, fail_after_block: None })
    };
}

#[cfg(test)]
pub(crate) struct WriterTestHooksGuard {
    prev_fault: Option<std::sync::Arc<WriterFaultForTest>>,
    prev_active: Option<std::sync::Arc<std::sync::atomic::AtomicUsize>>,
    prev_fail_after_block: Option<usize>,
}

#[cfg(test)]
impl Drop for WriterTestHooksGuard {
    fn drop(&mut self) {
        WRITER_TEST_HOOKS.with(|h| {
            let mut h = h.borrow_mut();
            h.fault = self.prev_fault.take();
            h.active = self.prev_active.take();
            h.fail_after_block = self.prev_fail_after_block.take();
        });
    }
}

/// TEST BUILDS ONLY: attach thread-local fault/observability hooks that are cloned into the
/// scoped async writer thread spawned by `prove_classify_run_loop_fast` on this thread only.
#[cfg(test)]
pub(crate) fn install_writer_test_hooks(
    fault: Option<std::sync::Arc<WriterFaultForTest>>,
    active: Option<std::sync::Arc<std::sync::atomic::AtomicUsize>>,
    fail_after_block: Option<usize>,
) -> WriterTestHooksGuard {
    WRITER_TEST_HOOKS.with(|h| {
        let mut h = h.borrow_mut();
        WriterTestHooksGuard {
            prev_fault: std::mem::replace(&mut h.fault, fault),
            prev_active: std::mem::replace(&mut h.active, active),
            prev_fail_after_block: std::mem::replace(&mut h.fail_after_block, fail_after_block),
        }
    })
}

enum SinkJob {
    Raw {
        index: usize,
        bytes: Vec<u8>,
    },
    Block {
        index: usize,
        seg: Box<Segment>,
        lay: super::super::layout::Layout,
        geom: wire::SegGeom,
        binding: Digest,
        start: [u8; 32],
        end: [u8; 32],
    },
}

enum SegmentDispatcher<'a> {
    Sync,
    Async {
        job_tx: Option<std::sync::mpsc::SyncSender<SinkJob>>,
        done_rx: std::sync::mpsc::Receiver<Result<(usize, usize), String>>,
        abort: &'a std::sync::atomic::AtomicBool,
        on_segment: &'a mut dyn FnMut(usize, usize),
    },
}

impl SegmentDispatcher<'_> {
    fn drain_done(
        done_rx: &std::sync::mpsc::Receiver<Result<(usize, usize), String>>,
        stats: &mut ClassifyRunStats,
        on_segment: &mut dyn FnMut(usize, usize),
        blocking: bool,
    ) -> Result<(), String> {
        let mut first_err: Option<String> = None;
        loop {
            let item = if blocking {
                match done_rx.recv() {
                    Ok(r) => r,
                    Err(_) => break,
                }
            } else {
                match done_rx.try_recv() {
                    Ok(r) => r,
                    Err(_) => break,
                }
            };
            match item {
                Ok((idx, nbytes)) => {
                    stats.segment_bytes.push(nbytes);
                    record_classify_host_fast_hit(CHF_C2_ASYNC_SINK);
                    if first_err.is_none() {
                        on_segment(idx, nbytes);
                    }
                }
                Err(e) => {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
        }
        match first_err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    fn send_async(
        &mut self,
        job: SinkJob,
        stats: &mut ClassifyRunStats,
    ) -> Result<(), String> {
        if let SegmentDispatcher::Async { job_tx, done_rx, abort, on_segment } = self {
            if let Err(e) = Self::drain_done(done_rx, stats, *on_segment, false) {
                abort.store(true, std::sync::atomic::Ordering::Release);
                job_tx.take();
                return Err(e);
            }
            let sent = job_tx.as_ref().expect("async sink channel open").send(job);
            if sent.is_err() {
                abort.store(true, std::sync::atomic::Ordering::Release);
                job_tx.take();
                Self::drain_done(done_rx, stats, *on_segment, true)?;
                return Err("classifier run: async segment writer stopped unexpectedly".into());
            }
            if let Err(e) = Self::drain_done(done_rx, stats, *on_segment, false) {
                abort.store(true, std::sync::atomic::Ordering::Release);
                job_tx.take();
                return Err(e);
            }
        }
        Ok(())
    }

    fn send_raw(
        &mut self,
        index: usize,
        bytes: Vec<u8>,
        stats: &mut ClassifyRunStats,
        sink: &mut dyn FnMut(usize, Vec<u8>) -> Result<(), String>,
    ) -> Result<(), String> {
        match self {
            SegmentDispatcher::Sync => {
                stats.segment_bytes.push(bytes.len());
                sink(index, bytes)
            }
            SegmentDispatcher::Async { .. } => self.send_async(SinkJob::Raw { index, bytes }, stats),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn send_block(
        &mut self,
        index: usize,
        seg: Segment,
        lay: super::super::layout::Layout,
        geom: wire::SegGeom,
        binding: Digest,
        start: [u8; 32],
        end: [u8; 32],
        ph: &mut timing::Phases,
        stats: &mut ClassifyRunStats,
        sink: &mut dyn FnMut(usize, Vec<u8>) -> Result<(), String>,
    ) -> Result<(), String> {
        match self {
            SegmentDispatcher::Sync => {
                let bytes = wire::encode_segment(&seg, &lay, geom, &binding, &start, &end)?;
                drop(seg);
                let nbytes = bytes.len() as u64;
                ph.mark(timing::Half::Frame, "frame: encode segment", nbytes, "bytes");
                stats.segment_bytes.push(bytes.len());
                sink(index, bytes)?;
                ph.mark(timing::Half::Frame, "sink: segment to disk", nbytes, "bytes");
                Ok(())
            }
            SegmentDispatcher::Async { .. } => {
                self.send_async(
                    SinkJob::Block { index, seg: Box::new(seg), lay, geom, binding, start, end },
                    stats,
                )?;
                ph.mark(timing::Half::Frame, "frame+sink: enqueue async segment", 1, "segment");
                Ok(())
            }
        }
    }

    fn finish(
        mut self,
        stats: &mut ClassifyRunStats,
    ) -> Result<(), String> {
        if let SegmentDispatcher::Async { ref mut job_tx, ref done_rx, ref mut on_segment, .. } = self {
            job_tx.take();
            Self::drain_done(done_rx, stats, *on_segment, true)?;
        }
        Ok(())
    }

    fn abort_and_close(&mut self) {
        if let SegmentDispatcher::Async { job_tx, abort, .. } = self {
            abort.store(true, std::sync::atomic::Ordering::Release);
            job_tx.take();
        }
    }
}

impl Drop for SegmentDispatcher<'_> {
    fn drop(&mut self) {
        self.abort_and_close();
    }
}

/// **THE CLASSIFIER RUN PROVER.** One transcript, `L + 2` segments handed to
/// `sink` (UNPUBLISHED until this returns Ok), block `k` at its own stage.
///
/// **[A26] `kept`**: a resident server's blocks (`run::fork::KeptBlock`, the same objects
/// `blocks` hands out). Under `HL_A26_KEPT` the prover's CS-6 compares the digest kept with
/// block `k` (D72's four conditions: computed by `BlockPublic::digest` on that very object at
/// startup, stored with it, the object reachable by `&` only, a mismatch refused by CS-6's
/// name) and its CS-1 / CS-4 check takes the pass recorded on that very object at an equal
/// stage shape (D74's four conditions); any other block object or shape is checked and hashed
/// as before. `None` (every other caller): the prover before A26. The verifier never reads
/// these records.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_classify_run_with(
    st: &ClassifyRunStatement,
    blocks: &mut dyn TokenBlocks,
    kept: Option<&[std::sync::Arc<super::super::run::fork::KeptBlock>]>,
    tables: &BoundClassifierTables,
    src: &mut dyn ClassifyRunSource,
    owner: CommittedZk,
    async_disk: Option<(&mut super::super::run_sink::DirSink, &mut dyn FnMut(usize, usize))>,
    sink: &mut dyn FnMut(usize, Vec<u8>) -> Result<(), String>,
) -> Result<(ClassifyRunStats, Decommitment), String> {
    use std::time::Instant;
    let kept_of = |k: usize| kept.filter(|_| a26_kept_on()).and_then(|v| v.get(k)).map(|a| &**a);
    let (sh, l, cp) = (st.sh(), st.l(), &st.cp);
    #[cfg(test)]
    let cheating = protocol::cheating_prover_is_on();
    #[cfg(not(test))]
    let cheating = false;
    rulings_are_built()?;
    if blocks.count() != l {
        return Err(format!("classifier run: the statement names {l} blocks and {} were handed", blocks.count()));
    }
    protocol::fits_the_ntt_tables(sh)?;
    // N-r13-1: the tables are bound to the statement's trained statement and are its own
    if classify_host_fast_on() {
        st.check_tables_prover(tables)?;
    } else {
        st.check_tables(tables)?;
    }
    let tables = tables.tables();
    if owner.commitment().root != st.in_root() || owner.cm.rows != st.in_spec.commitment_rows() {
        return Err("classifier run: the input endpoint owner is not the statement's".into());
    }
    // ---- THE SEALING PASS (H-1): every refusal before the run header
    let t_seal = Instant::now();
    let (win, b_in_plane) = src.stage_in()?;
    let mut joint_outputs = if st.is_joint() {
        if l != super::super::joint_boundary::BLOCKS || b_in_plane.len() != super::super::joint_boundary::WIDTH {
            return Err("joint classifier: wrong number of blocks or input plane words".into());
        }
        Some(Vec::with_capacity(l))
    } else {
        None
    };
    if !cheating {
        super::stage_in_c::lookup_misses(cp, tables, &win, &b_in_plane).map_err(|e| format!("{e} (refused in the sealing pass, before any header)"))?;
        let toks: Vec<u64> = win.tok[..cp.tokens].iter().map(|x| x.0).collect();
        endpoint_is_the_witnesss(&owner, &st.in_spec, &input_plane(cp, &toks))?;
    }
    for k in 0..l {
        let blk = blocks.block(k)?;
        // [A26] `stage_block_is_the_statements`, with a resident server's kept record (D72 / D74)
        stage_block_kept(st, k, &blk, !cheating, kept_of(k))?;
        let (ssh, lay) = (st.stage_shape(k)?, st.block_layout(k)?);
        src.seal_check(k, &blk, &ssh, &mut |w| if cheating { Ok(()) } else { protocol::check_lookup_misses(&ssh, &lay, &blk, w).map_err(|e| format!("block {k}: {e} (refused in the sealing pass, before any header)")) })?;
        if let Some(outputs) = joint_outputs.as_mut() {
            let plane = src.boundary_plane(k)?;
            if plane.len() != super::super::joint_boundary::WIDTH {
                return Err(format!("joint classifier: wrong sealed plane size at block {k}"));
            }
            outputs.push(plane);
        }
    }
    let wout = src.stage_out()?;
    let out_lay = super::stage_out_c::layout(sh, cp);
    if !cheating {
        super::stage_out_c::seal_check(&out_lay, cp, tables, &wout, st.verdict()).map_err(|e| format!("{e} (refused in the sealing pass, before any header)"))?;
    }
    // [GPU-CLASSIFIER LANE, diagnostic only]
    if timing::enabled() {
        println!("PB-CLI prove | run sealing pass (every block loaded once, statement checks) | {:.3} s", t_seal.elapsed().as_secs_f64());
    }
    let mut rng = ZkRng::from_os(&super::super::hash_domain::run_seed_domain(st.profile())).map_err(|e| format!("classifier run randomness: {e}"))?;
    let tag = sh.hash_tag();
    let ntt = NttTables::new(st.ntt_log());
    let mut tr = st.transcript()?;
    #[cfg(test)]
    CLASSIFY_HEADERS.with(|c| c.set(c.get() + 1));
    let binding = tr.state();
    if joint_outputs.is_some() || classify_host_fast_on() || async_disk.is_some() {
        return prove_classify_run_loop_fast(
            st,
            blocks,
            kept,
            tables,
            src,
            owner,
            win,
            b_in_plane,
            joint_outputs,
            wout,
            out_lay,
            cheating,
            &ntt,
            &mut rng,
            &mut tr,
            &tag,
            binding,
            async_disk,
            sink,
        );
    }
    let mut stats = ClassifyRunStats::default();

    // ---- stage IN-C
    let t0 = Instant::now();
    let start = position_tag(&tr);
    let in_lay = super::stage_in_c::layout(sh, cp);
    let b0 = st.boundary_spec(0)?;
    let inp = super::stage_in_c::prove(&in_lay, cp, tables, win, &b0, &b_in_plane, owner, &ntt, &mut rng, &mut tr, &tag)?;
    let end = position_tag(&tr);
    let bytes = st.in_geom(&in_lay).encode_classifier(st.sh(), &inp.seg, &binding, &start, &end)?;
    stats.segment_bytes.push(bytes.len());
    sink(0, bytes)?;
    stats.prove_s.push(t0.elapsed().as_secs_f64());
    let in_dec = inp.decommitment;
    let mut pending: Vec<ZClaim> = inp.pending_b;
    let mut prev: (BoundarySpec, PreparedBoundary) = (b0, inp.b_owner);

    // ---- the blocks, unchanged
    for k in 0..l {
        let t0 = Instant::now();
        let mut ph = timing::Phases::start();
        let mut phases: Vec<(&'static str, f64)> = Vec::new();
        let mut tick = Instant::now();
        let start = position_tag(&tr);
        tr.absorb_u64(b"pb-run-stage", (k + 1) as u64);
        tr.absorb(b"pb-run-block", &st.block_digests[k]);
        let blk = blocks.block(k)?;
        // [A26] CS-1 / CS-4 / CS-6 as `stage_block_is_the_statements` (the same checks, order and
        // refusals), keeping the record of the passed CS-1 / CS-4 check for `prove_core_with`
        let checked = Some(stage_block_kept(st, k, &blk, !cheating, kept_of(k))?);
        // [GPU-CLASSIFIER LANE, diagnostic only] phase marks (write-only recorder, inert unless HL_PB_TIMING=1)
        ph.mark(timing::Half::Run, "run: block load + statement check", 1, "block");
        let spec = st.boundary_spec(k + 1)?;
        let plane = src.boundary_plane(k)?;
        if plane.len() != spec.len() {
            return Err(format!("classifier run: boundary {}'s plane is {} words, the padded plane is {}", k + 1, plane.len(), spec.len()));
        }
        let words: Vec<Fp> = plane.iter().map(|x| Fp::from_i64(i64::from(*x))).collect();
        let cur = boundary::prepare(&spec, &words, &ntt, &mut rng, &tag)?;
        ph.mark_bytes(timing::Half::Run, "run: boundary B_k commitment", spec.len() as u64, "words", 8 * spec.len() as u64);
        protocol::absorb_root(&mut tr, b"B", &cur.root(), spec.commitment_rows(), spec.log_n());
        let lay = st.block_layout(k)?;
        let ssh = st.stage_shape(k)?;
        let sealed = src.witness_sealed(k, &blk, &ssh)?;
        ph.mark(timing::Half::Run, "run: witness (CliSource)", 1, "block");
        // [A26] the record above stands in for `prove_core`'s own CS-1 / CS-4 re-check of this very
        // block at this very shape and for `define`'s per-slot registry re-checks (A17 / A18's
        // `CoreHints`: honoured only for the same object at an equal shape; `HL_A17_CHECKED=0` /
        // `HL_A18_REGISTRY=0` or `HL_A26_RUN_RECORD=0` re-check as before). The same bytes.
        let hints = protocol::CoreHints { checked: checked.as_ref().filter(|_| a26_run_record_on()) };
        let core = protocol::prove_core_sealed(&ssh, &lay, &blk, sealed, [prev.1.data(), cur.data()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick, hints)?;
        let [ic, oc] = core.io_claims;
        let mut claims = std::mem::take(&mut pending);
        claims.extend(ic);
        let (pspec, powner) = prev;
        let in_open = powner.into_opening(&pspec, &claims, &mut tr)?;
        ph.mark(timing::Half::Open, "run: boundary B_(k-1) opening", claims.len() as u64, "claims");
        pending = oc;
        let end = position_tag(&tr);
        let seg = Segment { b6b_open: core.b6b_open, b_root: Some(cur.root()), a_root: core.a_root, h_root: core.h_root, mask_root: core.mask_root, slots: core.slots, mask_open: core.mask_open, a_open: core.a_open, h_open: core.h_open, in_open, out_open: None };
        let bytes = wire::encode_segment(&seg, &lay, st.block_geom(k)?, &binding, &start, &end)?;
        drop(seg);
        let nbytes = bytes.len() as u64;
        ph.mark(timing::Half::Frame, "frame: encode segment", nbytes, "bytes");
        stats.segment_bytes.push(bytes.len());
        sink(k + 1, bytes)?;
        ph.mark(timing::Half::Frame, "sink: segment to disk", nbytes, "bytes");
        prev = (spec, cur);
        drop(blk);
        ph.mark(timing::Half::Run, "run: drop block", 1, "block");
        ph.report("prove", st.profile());
        stats.prove_s.push(t0.elapsed().as_secs_f64());
    }

    // ---- stage OUT-C
    let t0 = Instant::now();
    let start = position_tag(&tr);
    let (bspec, bowner) = prev;
    let outp = super::stage_out_c::prove(&out_lay, cp, tables, wout, st.verdict(), &bspec, bowner, pending, (l + 1) as u64, &ntt, &mut rng, &mut tr, &tag)?;
    let end = position_tag(&tr);
    let bytes = st.out_geom(&out_lay)?.encode_classifier(st.sh(), &outp.seg, &binding, &start, &end)?;
    stats.segment_bytes.push(bytes.len());
    sink(l + 1, bytes)?;
    stats.prove_s.push(t0.elapsed().as_secs_f64());
    Ok((stats, in_dec))
}

/// Out-of-line `HL_CLASSIFY_HOST_FAST=1` stage loop (`C2` bounded-1 scoped writer thread
/// + `C3` `boundary::prepare_i16`), keeping [`prove_classify_run_with`] verbatim on the unset path.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn prove_classify_run_loop_fast(
    st: &ClassifyRunStatement,
    blocks: &mut dyn TokenBlocks,
    kept: Option<&[std::sync::Arc<super::super::run::fork::KeptBlock>]>,
    tables: &ClassifierTables,
    src: &mut dyn ClassifyRunSource,
    owner: CommittedZk,
    win: StageInWitness,
    b_in_plane: Vec<i16>,
    joint_outputs: Option<Vec<Vec<i16>>>,
    wout: StageOutCWitness,
    out_lay: StageLayout,
    cheating: bool,
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    tag: &zkp_core::hashtag::HashTag,
    binding: Digest,
    async_disk: Option<(&mut super::super::run_sink::DirSink, &mut dyn FnMut(usize, usize))>,
    sink: &mut dyn FnMut(usize, Vec<u8>) -> Result<(), String>,
) -> Result<(ClassifyRunStats, Decommitment), String> {
    use std::time::Instant;
    let kept_of = |k: usize| kept.filter(|_| a26_kept_on()).and_then(|v| v.get(k)).map(|a| &**a);
    let (sh, l, cp) = (st.sh(), st.l(), &st.cp);

    if async_disk.is_none() {
        record_classify_host_fast_fallback(CHF_C2_ASYNC_SINK);
    }
    #[cfg(test)]
    let (test_fault, test_active, test_fail_after_block) = WRITER_TEST_HOOKS.with(|h| {
        let h = h.borrow();
        (h.fault.clone(), h.active.clone(), h.fail_after_block)
    });
    let abort = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        let mut dispatcher = if let Some((disk, on_segment)) = async_disk {
            let (job_tx, job_rx) = std::sync::mpsc::sync_channel::<SinkJob>(1);
            let (done_tx, done_rx) = std::sync::mpsc::channel::<Result<(usize, usize), String>>();
            let abort_ref = &abort;
            #[cfg(test)]
            let writer_fault = test_fault.clone();
            #[cfg(test)]
            let writer_active = test_active.clone();
            scope.spawn(move || {
                use super::super::run_sink::SegmentSink;
                #[cfg(test)]
                struct ActiveGuard(Option<std::sync::Arc<std::sync::atomic::AtomicUsize>>);
                #[cfg(test)]
                impl Drop for ActiveGuard {
                    fn drop(&mut self) {
                        if let Some(ref c) = self.0 {
                            c.fetch_sub(1, std::sync::atomic::Ordering::Release);
                        }
                    }
                }
                #[cfg(test)]
                let _active_guard = {
                    if let Some(ref c) = writer_active {
                        c.fetch_add(1, std::sync::atomic::Ordering::AcqRel);
                    }
                    ActiveGuard(writer_active)
                };
                for job in job_rx {
                    if abort_ref.load(std::sync::atomic::Ordering::Acquire) {
                        #[cfg(test)]
                        if let Some(ref f) = writer_fault {
                            if let WriterFaultForTest::HoldThenCheckAbort { abort_skipped, .. } = f.as_ref() {
                                abort_skipped.store(true, std::sync::atomic::Ordering::Release);
                            }
                        }
                        break;
                    }
                    #[cfg(test)]
                    let job_index = match &job {
                        SinkJob::Raw { index, .. } => *index,
                        SinkJob::Block { index, .. } => *index,
                    };
                    #[cfg(test)]
                    let injected_err: Option<String> = match writer_fault.as_deref() {
                        Some(WriterFaultForTest::ErrAtSegment(target)) if *target == job_index => {
                            Some(format!("test-injected async writer error at segment {job_index}"))
                        }
                        Some(WriterFaultForTest::PanicAtSegment(target)) if *target == job_index => {
                            panic!("test-injected async writer panic at segment {job_index}");
                        }
                        Some(WriterFaultForTest::HoldThenCheckAbort { hold_segment, entered, release, .. })
                            if *hold_segment == job_index =>
                        {
                            entered.store(true, std::sync::atomic::Ordering::Release);
                            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
                            while !release.load(std::sync::atomic::Ordering::Acquire)
                                && !abort_ref.load(std::sync::atomic::Ordering::Acquire)
                                && std::time::Instant::now() < deadline
                            {
                                std::thread::yield_now();
                            }
                            None
                        }
                        _ => None,
                    };
                    #[cfg(test)]
                    if let Some(e) = injected_err {
                        let _ = done_tx.send(Err(e));
                        break;
                    }
                    let res = match job {
                        SinkJob::Raw { index, bytes } => {
                            let n = bytes.len();
                            SegmentSink::accept(disk, index, bytes).map(|()| (index, n))
                        }
                        SinkJob::Block { index, seg, lay, geom, binding, start, end } => {
                            let enc = wire::encode_segment(&seg, &lay, geom, &binding, &start, &end);
                            drop(seg);
                            enc.and_then(|bytes| {
                                let n = bytes.len();
                                SegmentSink::accept(disk, index, bytes).map(|()| (index, n))
                            })
                        }
                    };
                    let failed = res.is_err();
                    let _ = done_tx.send(res);
                    if failed {
                        break;
                    }
                }
            });
            SegmentDispatcher::Async { job_tx: Some(job_tx), done_rx, abort: &abort, on_segment }
        } else {
            SegmentDispatcher::Sync
        };

        let body = (|dispatcher: &mut SegmentDispatcher<'_>, sink: &mut dyn FnMut(usize, Vec<u8>) -> Result<(), String>| -> Result<(ClassifyRunStats, Decommitment), String> {
            if let Some(outputs) = joint_outputs {
                return joint_run::prove(st, blocks, kept, tables, src, owner, win, b_in_plane,
                    outputs, wout, out_lay, cheating, ntt, rng, tr, tag, &binding, dispatcher, sink);
            }
            let mut stats = ClassifyRunStats::default();

            // ---- stage IN-C
            let t0 = Instant::now();
            let start = position_tag(tr);
            let in_lay = super::stage_in_c::layout(sh, cp);
            let b0 = st.boundary_spec(0)?;
            let inp = super::stage_in_c::prove(&in_lay, cp, tables, win, &b0, &b_in_plane, owner, ntt, rng, tr, tag)?;
            let end = position_tag(tr);
            let bytes = st.in_geom(&in_lay).encode_classifier(st.sh(), &inp.seg, &binding, &start, &end)?;
            dispatcher.send_raw(0, bytes, &mut stats, &mut *sink)?;
            stats.prove_s.push(t0.elapsed().as_secs_f64());
            let in_dec = inp.decommitment;
            let mut pending: Vec<ZClaim> = inp.pending_b;
            let mut prev: (BoundarySpec, PreparedBoundary) = (b0, inp.b_owner);

            // ---- the blocks, unchanged
            for k in 0..l {
                let t0 = Instant::now();
                let mut ph = timing::Phases::start();
                let mut phases: Vec<(&'static str, f64)> = Vec::new();
                let mut tick = Instant::now();
                let start = position_tag(tr);
                tr.absorb_u64(b"pb-run-stage", (k + 1) as u64);
                tr.absorb(b"pb-run-block", &st.block_digests[k]);
                let blk = blocks.block(k)?;
                let checked = Some(stage_block_kept(st, k, &blk, !cheating, kept_of(k))?);
                ph.mark(timing::Half::Run, "run: block load + statement check", 1, "block");
                let spec = st.boundary_spec(k + 1)?;
                let plane = src.boundary_plane(k)?;
                if plane.len() != spec.len() {
                    return Err(format!("classifier run: boundary {}'s plane is {} words, the padded plane is {}", k + 1, plane.len(), spec.len()));
                }
                let cur = boundary::prepare_i16(&spec, &plane, ntt, rng, tag)?;
                ph.mark_bytes(timing::Half::Run, "run: boundary B_k commitment", spec.len() as u64, "words", 8 * spec.len() as u64);
                protocol::absorb_root(tr, b"B", &cur.root(), spec.commitment_rows(), spec.log_n());
                let lay = st.block_layout(k)?;
                let ssh = st.stage_shape(k)?;
                let sealed = src.witness_sealed(k, &blk, &ssh)?;
                ph.mark(timing::Half::Run, "run: witness (CliSource)", 1, "block");
                let hints = protocol::CoreHints { checked: checked.as_ref().filter(|_| a26_run_record_on()) };
                let core = protocol::prove_core_sealed(&ssh, &lay, &blk, sealed, [prev.1.data(), cur.data()], ntt, rng, tr, &mut ph, &mut phases, &mut tick, hints)?;
                let [ic, oc] = core.io_claims;
                let mut claims = std::mem::take(&mut pending);
                claims.extend(ic);
                let (pspec, powner) = prev;
                let in_open = powner.into_opening(&pspec, &claims, tr)?;
                ph.mark(timing::Half::Open, "run: boundary B_(k-1) opening", claims.len() as u64, "claims");
                pending = oc;
                let end = position_tag(tr);
                let seg = Segment { b6b_open: core.b6b_open, b_root: Some(cur.root()), a_root: core.a_root, h_root: core.h_root, mask_root: core.mask_root, slots: core.slots, mask_open: core.mask_open, a_open: core.a_open, h_open: core.h_open, in_open, out_open: None };
                let geom = st.block_geom(k)?;
                dispatcher.send_block(k + 1, seg, lay, geom, binding, start, end, &mut ph, &mut stats, &mut *sink)?;
                #[cfg(test)]
                if test_fail_after_block == Some(k) {
                    if let Some(ref f) = test_fault {
                        if let WriterFaultForTest::HoldThenCheckAbort { entered, .. } = f.as_ref() {
                            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
                            while !entered.load(std::sync::atomic::Ordering::Acquire) && std::time::Instant::now() < deadline {
                                std::thread::yield_now();
                            }
                        }
                    }
                    return Err(format!("test-injected prover failure after block {k}"));
                }
                prev = (spec, cur);
                drop(blk);
                ph.mark(timing::Half::Run, "run: drop block", 1, "block");
                ph.report("prove", st.profile());
                stats.prove_s.push(t0.elapsed().as_secs_f64());
            }

            // ---- stage OUT-C
            let t0 = Instant::now();
            let start = position_tag(tr);
            let (bspec, bowner) = prev;
            let outp = super::stage_out_c::prove(&out_lay, cp, tables, wout, st.verdict(), &bspec, bowner, pending, (l + 1) as u64, ntt, rng, tr, tag)?;
            let end = position_tag(tr);
            let bytes = st.out_geom(&out_lay)?.encode_classifier(st.sh(), &outp.seg, &binding, &start, &end)?;
            dispatcher.send_raw(l + 1, bytes, &mut stats, &mut *sink)?;
            stats.prove_s.push(t0.elapsed().as_secs_f64());
            Ok((stats, in_dec))
        })(&mut dispatcher, &mut *sink);

        match body {
            Ok((mut stats, in_dec)) => {
                dispatcher.finish(&mut stats)?;
                Ok((stats, in_dec))
            }
            Err(e) => {
                dispatcher.abort_and_close();
                Err(e)
            }
        }
    })
}

/// [`prove_classify_run_with`] writing segments directly into a [`DirSink`].
/// When `HL_CLASSIFY_HOST_FAST=1`, passes `(&mut disk, on_segment)` explicitly (no thread-local
/// handoff) to overlap `wire::encode_segment`, `drop(seg)` and `DirSink::accept` (`write_all` +
/// `sync_all` + `rename` + `digest_hex`) on one scoped bounded-1 writer thread while emitting
/// `on_segment(index, bytes)` in strict FIFO order `0..=L+1` on the calling (request) thread,
/// and joining the writer thread before returning on `Ok`, `Err`, or panic. When
/// `HL_CLASSIFY_HOST_FAST` is off, runs synchronously.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(crate) fn prove_classify_run_with_dir_sink(
    st: &ClassifyRunStatement,
    blocks: &mut dyn TokenBlocks,
    kept: Option<&[std::sync::Arc<super::super::run::fork::KeptBlock>]>,
    tables: &BoundClassifierTables,
    src: &mut dyn ClassifyRunSource,
    owner: CommittedZk,
    mut disk: super::super::run_sink::DirSink,
    on_segment: &mut dyn FnMut(usize, usize),
) -> Result<(ClassifyRunStats, Decommitment, super::super::run_sink::DirSink), String> {
    use super::super::run_sink::SegmentSink;
    if !classify_host_fast_on() {
        let (stats, dec) = prove_classify_run_with(st, blocks, kept, tables, src, owner, None, &mut |k, bytes| {
            let n = bytes.len();
            SegmentSink::accept(&mut disk, k, bytes)?;
            on_segment(k, n);
            Ok(())
        })?;
        return Ok((stats, dec, disk));
    }
    let mut unused_sink = |_k: usize, _bytes: Vec<u8>| -> Result<(), String> {
        Err("classifier run: async dir sink fell back to raw sink unexpectedly".into())
    };
    let (stats, dec) = prove_classify_run_with(st, blocks, kept, tables, src, owner, Some((&mut disk, on_segment)), &mut unused_sink)?;
    Ok((stats, dec, disk))
}

/// **THE CLASSIFIER RUN VERIFIER** over a resident slice of blocks
pub(crate) fn verify_classify_run(st: &ClassifyRunStatement, blocks: &[BlockPublic], tables: &BoundClassifierTables, segments: &[Vec<u8>], policy: VerifierPolicy) -> Result<(), String> {
    verify_classify_run_with(st, &mut ResidentBlocks(blocks), tables, segments, policy)
}

/// **THE CLASSIFIER RUN VERIFIER.** Exactly `L + 2` segments; every geometry,
/// opening place and claim from its own statement, the verdict the
/// statement's.
pub(crate) fn verify_classify_run_with(st: &ClassifyRunStatement, blocks: &mut dyn TokenBlocks, tables: &BoundClassifierTables, segments: &[Vec<u8>], policy: VerifierPolicy) -> Result<(), String> {
    let (sh, l, cp) = (st.sh(), st.l(), &st.cp);
    rulings_are_built()?;
    cp.tier.check()?;
    if st.whole_run().floor_bits < policy.min_whole_run_bits {
        return Err(format!("classifier run: the statement's derived whole-run figure ({} bits) is below the verifier's minimum of {} bits (D27 policy)", st.whole_run().floor_bits, policy.min_whole_run_bits));
    }
    if blocks.count() != l || segments.len() != l + 2 {
        return Err(format!("classifier run: {} blocks and {} segments were offered, this run has {l} blocks and {} segments", blocks.count(), segments.len(), l + 2));
    }
    protocol::fits_the_ntt_tables(sh)?;
    // N-r13-1: the tables are bound to the statement's trained statement and are its own
    st.check_tables(tables)?;
    // ROUND 16 (REVIEW_R13 §10 item 4, native R13's `fit_the_stages`): at an
    // R13 profile every block is checked against ITS OWN stage shape (its
    // layer's gate denominator), and is the statement's, before the run header
    // exists — never against the run seed's shape. A streaming source reloads
    // each block once more for it. Legacy profiles keep the per-stage check
    // below only (their bytes and costs do not move).
    use std::time::Instant;
    let t_pre = Instant::now();
    // [A26] `HL_A26_VERIFY_ONCE` (default ON, D96): over a RESIDENT source that pins its
    // blocks, the stage loop below skips its repeat of this pass's CS-1 / CS-4 / CS-6 on the
    // very object this pass checked and hashed in this same call (`passed[k]`: that object's
    // pin, held until this call returns, and the shape checked), at an equal stage shape.
    // Every block is still checked and re-hashed once per verification, before the header.
    let once = a26_verify_once_on() && blocks.resident();
    let mut passed: Vec<Option<VerifyPassed>> = (0..l).map(|_| None).collect();
    if sh.accuracy_stack() != super::super::accuracy_precision::Stack::Legacy {
        for (k, at) in passed.iter_mut().enumerate() {
            // the pin first: the object checked below is then kept alive until the stage loop
            let pin = if once { blocks.pin(k) } else { None };
            let blk = blocks.block(k)?;
            stage_block_is_the_statements(st, k, &blk, true)?;
            if let Some(pin) = pin {
                *at = VerifyPassed::of(pin, &blk, &st.stage_shape(k)?);
            }
        }
    }
    // [GPU-CLASSIFIER LANE, diagnostic only]
    if timing::enabled() {
        println!("PB-CLI verify | pre-header stage-shape check (every block loaded once) | {:.3} s", t_pre.elapsed().as_secs_f64());
    }
    let tables = tables.tables();
    let tag = sh.hash_tag();
    let ntt = NttTables::new(st.ntt_log());
    let mut tr = st.transcript()?;
    let binding = tr.state();
    if st.is_joint() {
        return joint_run::verify(st, blocks, tables, segments, &passed, &ntt, &mut tr, &binding);
    }

    // ---- stage IN-C
    let t_stage = Instant::now();
    let in_lay = super::stage_in_c::layout(sh, cp);
    let start = position_tag(&tr);
    let (seg, end) = st.in_geom(&in_lay).decode_classifier(sh, &segments[0], &binding, &start, &st.in_root())?;
    let b0 = st.boundary_spec(0)?;
    // ROUND 12 (gate round 16 capture request 2.2): the run capture opens
    // stage IN-C where the token run opens stage IN (decoded, before the
    // stage words). A no-op unless a recorder is attached; test builds only.
    #[cfg(test)]
    super::super::run_capture::stage_begin_stage(0, "IN-C", &segments[0], start, seg.b_root, seg.a_root, seg.h_root, seg.mask_root, super::stage_in_c::capture_planes(&in_lay), &tr);
    let (mut pending, b_root) = super::stage_in_c::verify(&in_lay, cp, tables, &seg, &b0, &st.in_spec, &st.in_root(), &ntt, &mut tr, &tag)?;
    if position_tag(&tr) != end {
        return Err("classifier run: stage IN-C's trailer is not the verifier's own transcript position".into());
    }
    #[cfg(test)]
    super::super::run_capture::stage_end(0, end, &tr);
    let mut prev: (BoundarySpec, Digest) = (b0, b_root);
    // [GPU-CLASSIFIER LANE, diagnostic only]
    if timing::enabled() {
        println!("PB-CLI verify | stage IN-C | {:.3} s", t_stage.elapsed().as_secs_f64());
    }

    // ---- the blocks
    for k in 0..l {
        // [GPU-CLASSIFIER LANE, diagnostic only] the recorder starts before the block load
        let mut ph = timing::Phases::start();
        let blk = blocks.block(k)?;
        verify_stage_block(st, k, &blk, &st.stage_shape(k)?, passed[k].as_ref())?;
        ph.mark(timing::Half::Run, "run: block load + statement check", 1, "block");
        let lay = st.block_layout(k)?;
        let start = position_tag(&tr);
        let (seg, end) = wire::decode_segment_with_root(&segments[k + 1], &lay, st.block_geom(k)?, &binding, &start, Some(&prev.1))?;
        super::super::hash_domain::segment_paths_are_the_tree_depth(&seg, sh)?;
        ph.mark(timing::Half::Frame, "frame: decode segment + path depths", segments[k + 1].len() as u64, "bytes");
        #[cfg(test)]
        super::super::run_capture::stage_begin_stage(k + 1, "BLOCK", &segments[k + 1], start, seg.b_root, seg.a_root, seg.h_root, seg.mask_root, super::super::run_capture::StagePlanes::Block(&lay), &tr);
        tr.absorb_u64(b"pb-run-stage", (k + 1) as u64);
        tr.absorb(b"pb-run-block", &st.block_digests[k]);
        let spec = st.boundary_spec(k + 1)?;
        let root = seg.b_root.ok_or_else(|| format!("classifier run: block segment {k} carries no boundary root"))?;
        protocol::absorb_root(&mut tr, b"B", &root, spec.commitment_rows(), spec.log_n());
        let view = CoreView { b6b_open: seg.b6b_open.as_deref(), a_root: seg.a_root, h_root: seg.h_root, mask_root: seg.mask_root, slots: &seg.slots, mask_open: &seg.mask_open, a_open: &seg.a_open, h_open: &seg.h_open };
        let ssh = st.stage_shape(k)?;
        let ([ic, oc], _) = protocol::verify_core(&ssh, &lay, &blk, view, &ntt, &mut tr, &mut ph).map_err(|e| format!("block {k}: {e}"))?;
        drop(blk);
        let mut claims = std::mem::take(&mut pending);
        #[cfg(test)]
        let (pending_n, incoming_n) = (claims.len(), ic.len());
        claims.extend(ic);
        let (pspec, proot) = prev;
        boundary::check_opening(&pspec, &claims, &tr)?;
        let bp = pspec.params();
        #[cfg(test)]
        let rc_before = super::super::run_capture::checkpoint(&tr);
        pcs::verify_zk_tagged(&bp, &ZkOpts::standard(&bp), &protocol::commitment(proot, pspec.commitment_rows(), pspec.log_n()), &claims, &seg.in_open, &ntt, &mut tr, &tag).map_err(|e| format!("boundary {k}{}: {e}", if k == 0 { " (B_in)" } else { "" }))?;
        // ROUND 12: the boundary opening, as the token run wraps it; B_in
        // (k = 0) carries stage IN-C's QZC claims, a later boundary the
        // previous block's outgoing equality slot's
        #[cfg(test)]
        super::super::run_capture::pcs(
            super::super::run_capture::Geom {
                role: "Input",
                commitment_kind: if k == 0 { "B-in" } else { "internal-boundary" },
                params: bp,
                root: proot,
                rows: pspec.commitment_rows(),
                data_rows: pspec.data_rows(),
                site_rows: pspec.site_rows(),
                sum_rows: None,
                prox_row: pspec.prox_row(),
                boundary: Some(k),
                claim_sources: vec![if k == 0 { (0, super::stage_in_c::SIC_QZC, pending_n) } else { (k, super::super::layout::SC_IO_OUT, pending_n) }, (k + 1, super::super::layout::SC_IO_IN, incoming_n)],
            },
            &claims,
            &seg.in_open,
            &ntt,
            rc_before,
            &tr,
        );
        ph.mark(timing::Half::Open, "verify boundary B_(k-1) opening (pcs::verify_zk)", claims.len() as u64, "claims");
        pending = oc;
        prev = (spec, root);
        if position_tag(&tr) != end {
            return Err(format!("classifier run: block segment {k}'s trailer is not the verifier's own transcript position"));
        }
        #[cfg(test)]
        super::super::run_capture::stage_end(k + 1, end, &tr);
        ph.report("verify", st.profile());
    }

    // ---- stage OUT-C
    let out_lay = super::stage_out_c::layout(sh, cp);
    let t_stage = Instant::now();
    let start = position_tag(&tr);
    let (seg, end) = st.out_geom(&out_lay)?.decode_classifier(sh, &segments[l + 1], &binding, &start, &prev.1)?;
    let (bspec, broot) = prev;
    #[cfg(test)]
    super::super::run_capture::stage_begin_stage(l + 1, "OUT-C", &segments[l + 1], start, seg.b_root, seg.a_root, seg.h_root, seg.mask_root, super::stage_out_c::capture_planes(&out_lay), &tr);
    super::stage_out_c::verify(&out_lay, cp, tables, st.verdict(), &seg, &bspec, &broot, pending, (l + 1) as u64, &ntt, &mut tr, &tag)?;
    if position_tag(&tr) != end {
        return Err("classifier run: stage OUT-C's trailer is not the verifier's own transcript position".into());
    }
    // [GPU-CLASSIFIER LANE, diagnostic only]
    if timing::enabled() {
        println!("PB-CLI verify | stage OUT-C | {:.3} s", t_stage.elapsed().as_secs_f64());
    }
    #[cfg(test)]
    {
        super::super::run_capture::stage_end(l + 1, end, &tr);
        super::super::run_capture::run_accepted();
    }
    Ok(())
}

#[path = "classify_joint_run.rs"]
mod joint_run;

// ---------------------------------------------------------------- the input owner's check

/// **THE INPUT OWNER'S CHECK (design §6.1, the B-8 binding option R = D45(3))**,
/// under the VERIFIED statement: the decommitment rebuilds the input root, and
/// the plane is the policy's template around the owner's own content (round
/// 14: then the public pad id up to `T` for a short item), every content id in
/// the vocabulary and no control id, the words beyond `T` zero.
pub(crate) fn owner_check_input(st: &ClassifyRunStatement, dec: &Decommitment, content: &[u64]) -> Result<(), String> {
    let cp = &st.cp;
    let words = owner_rebuild_root(&st.in_spec, &st.in_root(), dec, &st.sh().hash_tag())?;
    if content.len() != cp.n {
        return Err(format!("owner check: the owner's content has {} ids; the statement seals n = {}", content.len(), cp.n));
    }
    if words.len() != cp.in_ep_words() {
        return Err("owner check: the input plane is not of the statement's length".into());
    }
    let want = cp.tokens_of(content)?;
    for (t, w) in words.iter().enumerate() {
        if t >= cp.tokens {
            if !w.is_zero() {
                return Err("owner check: a sealed input pad word is not zero".into());
            }
            continue;
        }
        if cp.is_template(t) && w.0 != cp.kappa(t) {
            return Err("owner check: a sealed template position is not the policy's id".into());
        }
        if !cp.is_template(t) && (w.0 >= cp.v as u64 || cp.ctl(w.0)) {
            return Err("owner check: a sealed content id is outside the vocabulary or a control id".into());
        }
        if w.0 != want[t] {
            return Err("owner check: the sealed input plane is not the owner's content".into());
        }
    }
    Ok(())
}

// ---------------------------------------------------------------- the honest pipeline

/// The whole forward pass a production caller runs BEFORE sealing (H-1):
/// item tokens -> `B_in` -> each block -> `B_out` -> the final norm, the
/// margin and the verdict.
pub(crate) struct HonestClassify {
    pub tokens: Vec<u64>,
    pub stage_in: StageInWitness,
    pub b_in: Vec<i16>,
    pub witnesses: Vec<Option<Witness>>,
    pub planes: Vec<Vec<i16>>,
    pub out_values: OutCValues,
    pub stage_out: StageOutCWitness,
    pub in_plane: Vec<Fp>,
}

pub(crate) fn honest_classify(shapes: &[Shape], cp: &ClassifierProfile, tables: &ClassifierTables, blocks: &[BlockPublic], tokens: &[u64]) -> Result<HonestClassify, String> {
    let (wit_in, b_in, in_plane) = super::stage_in_c::honest_inputs(cp, tables, tokens)?;
    let (witnesses, planes, ov, wout) = downstream(shapes, cp, tables, blocks, &b_in, true)?;
    Ok(HonestClassify { tokens: tokens.to_vec(), stage_in: wit_in, b_in, witnesses, planes, out_values: ov, stage_out: wout, in_plane })
}

/// everything downstream of a `B_in` plane (`check` = false lets a cheating
/// prover past the final norm's refusals)
#[allow(clippy::type_complexity)]
pub(crate) fn downstream(shapes: &[Shape], cp: &ClassifierProfile, tables: &ClassifierTables, blocks: &[BlockPublic], b_in: &[i16], check: bool) -> Result<(Vec<Option<Witness>>, Vec<Vec<i16>>, OutCValues, StageOutCWitness), String> {
    let sh = shapes.first().ok_or("classifier pipeline: no block")?;
    if shapes.len() != blocks.len() {
        return Err("classifier pipeline: one stage shape per block".into());
    }
    let ids = Ids::new(sh)?;
    let mut x: Vec<i16> = (0..sh.tokens).flat_map(|t| (0..sh.width).map(move |i| (t, i))).map(|(t, i)| b_in[t * sh.d_pad + i]).collect();
    let mut witnesses = Vec::with_capacity(blocks.len());
    let mut planes = Vec::with_capacity(blocks.len());
    for (k, b) in blocks.iter().enumerate() {
        // ROUND 16: the block's own builder (R13: its accuracy data, at the stage's G;
        // legacy: the block-shape check, then the frozen builder)
        let w = super::super::witness::build_for_block(&shapes[k], b, &x).map_err(|e| format!("classifier pipeline: block {k}: {e}"))?;
        let plane: Vec<i16> = w.planes[ids.at(A_X2)].iter().map(|v| i16::try_from(*v).map_err(|_| "classifier pipeline: a block output outside int16".to_string())).collect::<Result<Vec<i16>, String>>()?;
        if k == 0 && w.planes[ids.at(A_X)].iter().zip(b_in.iter()).any(|(a, b)| *a != i64::from(*b)) {
            return Err("classifier pipeline: block 0's input plane is not B_in".into());
        }
        x = (0..sh.tokens).flat_map(|t| (0..sh.width).map(move |i| (t, i))).map(|(t, i)| plane[t * sh.d_pad + i]).collect();
        planes.push(plane);
        witnesses.push(Some(w));
    }
    let b_out = planes.last().ok_or("classifier pipeline: no block")?;
    let ov = super::stage_out_c::out_values(cp, tables, &super::stage_out_c::row_of(cp, b_out, cp.verdict_row()), check)?;
    let wout = super::stage_out_c::witness_from_values(cp, &ov)?;
    Ok((witnesses, planes, ov, wout))
}

/// the honest source: the pipeline's own values, each once
pub(crate) struct ClassifySource<'a>(pub &'a mut HonestClassify);

impl ClassifyRunSource for ClassifySource<'_> {
    fn stage_in(&mut self) -> Result<(StageInWitness, Vec<i16>), String> {
        Ok((self.0.stage_in.clone(), self.0.b_in.clone()))
    }
    fn witness(&mut self, k: usize, _blk: &BlockPublic, _sh: &Shape) -> Result<Witness, String> {
        self.0.witnesses.get_mut(k).and_then(|w| w.take()).ok_or_else(|| format!("classifier pipeline: block {k}'s witness was already consumed"))
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
        self.0.planes.get(k).cloned().ok_or_else(|| format!("classifier pipeline: no plane after block {k}"))
    }
    fn stage_out(&mut self) -> Result<StageOutCWitness, String> {
        Ok(self.0.stage_out.clone())
    }
    fn seal_check(&mut self, k: usize, _blk: &BlockPublic, _sh: &Shape, check: &mut dyn FnMut(&Witness) -> Result<(), String>) -> Result<(), String> {
        check(self.0.witnesses.get(k).and_then(|w| w.as_ref()).ok_or_else(|| format!("classifier pipeline: no witness for block {k}"))?)
    }
}
