//! **THE CLASSIFIER CLI** (round 12, rung R-C1; round 13, rung R-C2; round 14,
//! rung R-C3: short items and the library binding; round 15: the label's
//! whole-post check; DESIGN_CLASSIFIER v2.5):
//!
//! ```text
//! zk60_classify prove        --export DIR --tables DIR --policy ID --content-file FILE|-
//!                            (--seq ID | --seq-dir DIR) --out DIR [--owner-dir DIR] [--label L]
//! zk60_classify verify       --export DIR --tables DIR --policy ID --artifact DIR
//!                            --expect-statement HEX [--label L] [--min-bits N]
//! zk60_classify input-owner  (verify's arguments) --decommitment FILE --content-file FILE|-
//! zk60_classify label        --export DIR --tables DIR --policy ID --runs DIR,DIR,...
//!                            --expect-statement HEX --expect-total N [--label L] [--min-bits N]
//! zk60_classify prove-batch  --export DIR --tables DIR --content-file FILE --batch-file FILE [--label L]
//! ```
//!
//! * **Token round 18 (A5, `classify_batch.rs`): `prove-batch` proves ONE
//!   post's whole plan** (the three moderate D37 categories, every chunk
//!   exactly once, in that order; the R13 Shieldstral T128 profile only)
//!   after ONE export / checkpoint pass and ONE tied table derivation. Each
//!   job is exactly a `prove` below (its own two fresh OS draws, seal,
//!   transcript, witness source and digest-checked block reloads). The
//!   request (`--batch-file`, owner-only, at most 64 KiB) names each job's
//!   policy, chunk, activations, run and owner directory. One post per
//!   process: a repeated flag is refused. A refused batch removes every
//!   directory its finished jobs made (REVIEW A5 finding 1) before the
//!   fail-closed line. It never verifies: `verify`, `input-owner` and
//!   `label` (fresh processes) decide acceptance, as for `prove`.
//!
//! * **D41 (DESIGN v2.2 §13), chunks:** `--content-file` holds the WHOLE
//!   content's ids (N of them); `prove --chunk J` (default 0) proves chunk J
//!   of the profile's public split (size `T - P0 - S`, the registered
//!   overlap, the last chunk end-aligned), sliced by the prover itself. The
//!   statement names the chunk (index, count, range, N, size, overlap), the
//!   transcript absorbs it, and `verify` re-derives the range from (N, J,
//!   the plan). `input-owner` checks the slice of the whole content. `label`
//!   verifies every chunk run of one item and prints the category's label:
//!   the OR of the chunk verdicts, FAIL-CLOSED (a missing, repeated or
//!   refused chunk, or chunks naming different public fields, give
//!   `flagged`).
//! * **Round 14 (DESIGN v2.4 §15), short items:** a content of N ids with
//!   `1 <= N < T - P0 - S` is ONE chunk of its true length `[0, N)`: the item
//!   is the prefix, the content, the suffix, then the policy's PUBLIC pad id
//!   up to T (pinned by the template clause), and stage OUT-C reads the public
//!   verdict row `P0 + N + S - 1`. The prover's activations (`--seq` /
//!   `--seq-dir`) are those of that padded item. N is public (D45(1)).
//! * **Round 15 (REVIEW_R14 N-r14-1), the label's whole-post check:**
//!   `label --expect-total N` is REQUIRED. N is the POST's own token count
//!   (the caller's, from the policy's pinned tokenizer; public by D45(1)),
//!   never a number taken from the proofs. The label is refused (fail-closed)
//!   unless every chunk run's `content_total` is N and their D41 ranges are
//!   exactly the split of `[0, N)`: a proof set of only the first k < N ids
//!   of a post (since round 14 a short item of any k >= 1 is one chunk) is
//!   refused, and so is a label call without the post's count.
//!
//! * `--tables DIR` holds the classifier's public tables: `token_io.json` +
//!   `embedding_int16.bin` (the token run's embedding format) and
//!   `classifier.json` + `margin_int16.bin` (the int16 margin vector `w_Delta`,
//!   `d` words LE; its SHA-256, BOS and the final norm in `classifier.json`).
//! * The content NEVER travels on the command line (PR4-17): `--content-file`
//!   (mode 0600) or `-` (stdin); `--content` is refused (exit 2). The item's
//!   ids are the policy's template prefix, the content, the template suffix
//!   (B-1's split, tokenised by the caller with the policy's canonical
//!   tokenizer, B-2).
//! * `prove` runs the token CLI's sealing pass first (the builder's own chain
//!   for every block, int16, bit-exact parity against the export's `seq_*`,
//!   CS-3), computes the margin and the verdict from the builder's last plane,
//!   seals the ONE input endpoint, proves, and writes `<out>/` (built as
//!   `<out>.incomplete/`), an UNVERIFIED statement and the input owner's
//!   decommitment (`input.dec`, 0600, in the owner directory). The verdict is
//!   PUBLIC: `flagged` (the model answered "yes" with margin above c) or
//!   `not-flagged`; both are normal results (D37 revised).
//! * **R-C2 (round 13):** prove and verify RE-DERIVE the margin row `w` and the
//!   embedding's digest from the pinned tied tensor (the registered policy's
//!   yes / no ids and public scale; `classify_tied`), and BOS / the final norm
//!   from the export's `profile.json.token_io_parameters`; a table file that
//!   disagrees is refused, never trusted. `--min-bits` below the profile's
//!   floor (D27: 93 only at the development rung, else 95) is refused.
//! * `verify` re-derives EVERYTHING from its own inputs (B-3: the margin
//!   vector from the pinned tensor, the yes / no ids, c and the template from the
//!   pre-registered `--policy`, the model from `--export` pinned by
//!   `--expect-statement`), re-renders the canonical statement and refuses
//!   unless the found statement is that text byte for byte, BEFORE any segment
//!   is read; then verifies every segment and writes `<artifact>/statement/`.
//! * **Fail-closed (ruling B-4 = D45(4), Victor 2026-10-29):** a refusal once
//!   the arguments are read prints `refused`, then
//!   `{"event":"app-outcome","outcome":"flagged",...}`, and exits 1: an item
//!   without an accepted proof is handled as flagged. An ARGUMENT refusal
//!   prints neither (TOKEN ROUND 19b, REVIEW_R19 N-5; this text said "every
//!   refusal prints" the line, as `classify_batch.rs` did before round 19):
//!   `--content` on the command line, an unknown flag or a flag without its
//!   value exits 2 with one line on stderr. The router fails closed on any
//!   non-zero exit, so neither kind leaves an accepted result.
//!
//! * **Round 16 (native R13, REVIEW_R13 §10):** the R13 Shieldstral T128 /
//!   T256 LOW + h24 exports load under their classifier run profiles; the
//!   sealing chain and the prover build each block with `build_for_block` at
//!   its layer record's stage shape (`LayerRecord::shape_at`: its own
//!   calibration and gate denominator); the verifier checks every block
//!   against its own stage shape before its header; the loader's one
//!   checkpoint pass also derives the margin row (N-r13-5).
//!
//! * **[A25] `--dev-w16r2-public-content-only`** (prove, verify, input-owner, label, serve,
//!   check-serve; `classify_w16r2.rs`): the same commands under the UNREGISTERED W16R2
//!   development classifier run profile (the 26 blocks at `W16R2_SHIELD_T128_H24`, rate 1/2,
//!   `Q = 280`; IN-C and OUT-C unchanged), its own trained statement identity, for PUBLIC
//!   development content only. Without the switch nothing changes.
//!
//! SCOPE: the development rung and the R13 Shieldstral classifier profiles;
//! public-row variant (n public, D45(1)); NO privacy acceptance. JSON lines on stdout; exit 0 = done, 1 = refused, 2 =
//! bad arguments. The frozen next-token CLI (`zk60_token_io`) is untouched.

use super::classify::*;
use super::classify_run::*;
use super::cli::{leftover_refusal, owner_dir_at, read_prompt_file};
use super::load::{read_exact_streamed, ExportPublic, ExportTokenBlocks, MAX_MANIFEST_BYTES};
use super::stage_in::StageInWitness;
use super::stage_out_c::StageOutCWitness;
use super::run::{TokenBlocks, VerifierPolicy};
use super::*;
use super::super::layout::{Ids, A_X2};
use super::super::run::{read_regular_file_bounded, RunShape, RUN_PROFILE_CLASSIFY_RUNG_TC};
use super::super::run_sink::{self, SegmentSink};
use super::super::trained_block::{check_statement_dir, clear_stale_writing_dirs, flag, flags, js, need, parse_json, publish_statement_dir, refuse_prover_private_entries, stack_context, unhex32, write_new, TrainedExport, J};
use super::super::witness::Witness;
use super::super::BlockPublic;
use crate::pcs::CommittedZk;
use std::path::{Path, PathBuf};
use std::time::Instant;

/// the classifier run's context label (a deployment constant, ruling C-R4's rule)
pub(crate) const CLASSIFY_LABELS: [&str; 1] = ["zk60-classify-verdict"];
const MAX_STATEMENT_BYTES: u64 = 1 << 20;
const MAX_DECOMMITMENT_BYTES: u64 = 16 << 20;
/// ROUND 14: `/3` adds `item_length`, `pad_id`, `pad_positions` and
/// `verdict_row` (short items) and the profile text's new terms; a `/2`
/// statement is refused (its profile digest is not this build's)
pub(crate) const CLASSIFY_STATEMENT_SCHEMA: &str = "zk60-classify-run/3";
const CONTENT_ON_COMMAND_LINE: &str = "--content is not accepted: the hidden content never goes on the command line (it shows in the process list and shell history); give --content-file FILE (mode 0600) or --content-file - (standard input) (PR4-17)";
const FAIL_CLOSED_LINE: &str = "{\"event\":\"app-outcome\",\"outcome\":\"flagged\",\"why\":\"no accepted proof: fail-closed (ruling D45(4), Victor 2026-10-29)\"}";

fn refused(what: &str, e: &str) -> i32 {
    println!("{{\"event\":\"refused\",\"command\":{},\"error\":{}}}", js(what), js(e));
    println!("{FAIL_CLOSED_LINE}");
    1
}

thread_local! {
    /// **[A24] a resident server's capture of ONE request's event lines** on the thread that
    /// runs it (`classify_serve.rs`); `None` (every CLI command): each line goes to stdout,
    /// exactly as before
    static EVENT_CAPTURE: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// [A24] one event line of a prove: into the calling thread's capture when a server set one,
/// else to stdout (the CLI's bytes, unchanged)
fn event(line: String) {
    let left = EVENT_CAPTURE.with(|c| match c.borrow_mut().as_mut() {
        Some(v) => {
            v.push(line);
            None
        }
        None => Some(line),
    });
    if let Some(l) = left {
        println!("{l}");
    }
}

/// [A24] run `f` with this thread's event lines captured; returns its result and the lines.
/// Restores the previous thread-local capture on panic unwind so subsequent requests on the
/// same worker thread never inherit partial events from an aborted request.
fn with_captured_events<R>(f: impl FnOnce() -> R) -> (R, Vec<String>) {
    struct Restore(Option<Option<Vec<String>>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(was) = self.0.take() {
                EVENT_CAPTURE.with(|c| {
                    let _ = c.replace(was);
                });
            }
        }
    }
    let was = EVENT_CAPTURE.with(|c| c.replace(Some(Vec::new())));
    let mut guard = Restore(Some(was));
    let r = f();
    let was = guard.0.take().flatten();
    let lines = EVENT_CAPTURE.with(|c| c.replace(was)).unwrap_or_default();
    (r, lines)
}

fn label_of<'a>(f: &'a [(String, String)]) -> Result<&'a str, String> {
    let label = flag(f, "--label").unwrap_or(CLASSIFY_LABELS[0]);
    if !CLASSIFY_LABELS.contains(&label) {
        return Err(format!("--label: the classifier run's context label is a deployment constant; this build admits {CLASSIFY_LABELS:?}, not {label:?}"));
    }
    Ok(label)
}

fn sibling(out: &Path, suffix: &str) -> PathBuf {
    use std::ffi::OsString;
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    let mut bytes = out.as_os_str().as_bytes().to_vec();
    while bytes.len() > 1 && bytes.last() == Some(&b'/') {
        bytes.pop();
    }
    let mut s = OsString::from_vec(bytes);
    s.push(suffix);
    PathBuf::from(s)
}

fn open_private(path: &Path) -> Result<std::fs::File, String> {
    use std::os::unix::fs::OpenOptionsExt;
    std::fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)
        .map_err(|e| format!("{}: {e}", path.display()))
}

fn write_private(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write;
    let mut f = open_private(path)?;
    f.write_all(bytes).and_then(|_| f.sync_all()).map_err(|e| format!("{}: {e}", path.display()))
}

/// the directories THIS prove created, removed (and said so) unless it completes
struct Claimed(Vec<PathBuf>);

impl Claimed {
    fn dir(&mut self, d: &Path, private: bool, what: &str) -> Result<(), String> {
        let made = if private {
            use std::os::unix::fs::DirBuilderExt;
            std::fs::DirBuilder::new().mode(0o700).create(d)
        } else {
            std::fs::create_dir(d)
        };
        match made {
            Ok(()) => {
                self.0.push(d.to_path_buf());
                Ok(())
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Err(leftover_refusal(d, what)),
            Err(e) => Err(format!("{}: {e}", d.display())),
        }
    }
    fn keep(mut self) {
        self.0.clear();
    }
}

impl Drop for Claimed {
    fn drop(&mut self) {
        for d in self.0.iter().rev() {
            match std::fs::remove_dir_all(d) {
                Ok(()) => event(format!("{{\"event\":\"removed\",\"path\":{},\"why\":\"the prove was refused; this directory was created by this prove and is removed with everything in it\"}}", js(&d.display().to_string()))),
                Err(e) => {
                    let line = format!("{{\"event\":\"REMOVAL-FAILED\",\"path\":{},\"error\":{},\"what_to_do\":\"remove it by hand (rm -r) before anything syncs its parent\"}}", js(&d.display().to_string()), js(&e.to_string()));
                    event(line.clone());
                    eprintln!("{line}");
                }
            }
        }
    }
}

struct ProofDirectories {
    out: PathBuf,
    incomplete: PathBuf,
    unverified: PathBuf,
    owners_dir: Option<PathBuf>,
    claimed: Claimed,
}

fn claim_proof_directories(
    out: PathBuf,
    owner_flags: Option<&[(String, String)]>,
) -> Result<ProofDirectories, String> {
    let (incomplete, unverified) = (sibling(&out, ".incomplete"), sibling(&out, ".unverified-statement"));
    if std::fs::symlink_metadata(&out).is_ok() {
        return Err(format!("{} exists; a classifier run's directories must be new", out.display()));
    }
    let owners_dir = match owner_flags {
        Some(flags) => {
            let home = std::env::var_os("HOME").map(PathBuf::from);
            Some(owner_dir_at(flags, &out, home.as_deref())?)
        }
        None => None,
    };
    let mut claimed = Claimed(Vec::new());
    claimed.dir(&incomplete, false, "a classifier run's directories")?;
    claimed.dir(&unverified, false, "a classifier run's directories")?;
    if let Some(dir) = &owners_dir {
        claimed.dir(dir, true, "a run's owner directory")?;
    }
    Ok(ProofDirectories { out, incomplete, unverified, owners_dir, claimed })
}

struct PreparedProof {
    owner: CommittedZk,
    directories: ProofDirectories,
}

fn proof_directories(
    flags: &[(String, String)],
    prepared: Option<PreparedProof>,
) -> Result<(ProofDirectories, Option<CommittedZk>), String> {
    match prepared {
        Some(PreparedProof { owner, directories }) => Ok((directories, Some(owner))),
        None => Ok((claim_proof_directories(PathBuf::from(need(flags, "--out")?), Some(flags))?, None)),
    }
}

/// the export's hidden activations for parity (the token CLI's `SeqIn`)
enum SeqIn {
    InExport(String),
    Dir(PathBuf),
}

impl SeqIn {
    fn of(f: &[(String, String)]) -> Result<SeqIn, String> {
        match (flag(f, "--seq"), flag(f, "--seq-dir")) {
            (Some(s), None) => Ok(SeqIn::InExport(s.to_string())),
            (None, Some(d)) => Ok(SeqIn::Dir(PathBuf::from(d))),
            _ => Err("exactly one of --seq ID (the export's seq_<ID>/) or --seq-dir DIR is required".into()),
        }
    }
    fn load(&self, ex: &TrainedExport, sh: &Shape, layer: u32) -> Result<(Vec<i16>, Vec<i16>), String> {
        match self {
            SeqIn::InExport(s) => ex.load_seq(sh, s, layer),
            SeqIn::Dir(d) => TrainedExport::load_seq_dir(d, sh, layer),
        }
    }
}

fn unpad(sh: &Shape, plane: &[i16]) -> Vec<i16> {
    (0..sh.tokens).flat_map(|t| (0..sh.width).map(move |i| (t, i))).map(|(t, i)| plane[t * sh.d_pad + i]).collect()
}

fn pad_plane(sh: &Shape, x: &[i16]) -> Vec<i16> {
    let mut p = vec![0i16; sh.t_pad * sh.d_pad];
    for t in 0..sh.tokens {
        p[t * sh.d_pad..t * sh.d_pad + sh.width].copy_from_slice(&x[t * sh.width..(t + 1) * sh.width]);
    }
    p
}

/// the classifier run profile of an export's block shape
pub(crate) fn classify_run_profile_of(sh: &Shape) -> Result<&'static str, String> {
    use super::super::shape::TRAINED_CALIB_RUNG_PROFILE;
    match sh.profile {
        p if p == TRAINED_CALIB_RUNG_PROFILE => Ok(RUN_PROFILE_CLASSIFY_RUNG_TC),
        // ROUND 16: the native R13 Shieldstral LOW + h24 block profiles (T128,
        // T256; non-DD), each its own classifier run profile (D17)
        p => super::super::run::accuracy_classify_run_profile(p).ok_or_else(|| format!("classifier: no classifier run profile is registered for the block profile {p} (round 16 registers the R13 Shieldstral T128 / T256 non-DD profiles and the development rung)")),
    }
}

/// the export's public side (the digest pass) with the trained statement
/// under the CLASSIFIER run profile (round 16: built under it directly, with
/// the export's tied record at a tied model; the rung's statement is the one
/// earlier rounds rebuilt)
pub(crate) fn load_export(path: &Path) -> Result<ExportPublic, String> {
    ExportPublic::load_with(path, classify_run_profile_of)
}

/// [A25] a command's export: [`load_export`], or under the W16R2 DEVELOPMENT classifier
/// profile when its flags carry `--dev-w16r2-public-content-only` (`classify_w16r2.rs`)
fn load_export_for(path: &Path, f: &[(String, String)]) -> Result<ExportPublic, String> {
    if let Some(block) = w16r2::selected_w16b6b_block(f)? {
        w16r2::load_export_w16b6b(path, block)
    } else if w16r2::wants_joint_v2_prod(f) {
        // [D113] the J v2 production run profile, only behind its own explicit switch
        w16r2::load_export_joint_v2_prod(path)
    } else if w16r2::wants_joint_v2(f) {
        w16r2::load_export_joint_v2(path)
    } else if w16r2::wants_joint(f) {
        w16r2::load_export_joint(path)
    } else if w16r2::wants_w16r2(f) {
        w16r2::load_export_w16r2(path, false).map(|(p, _)| p)
    } else {
        load_export(path)
    }
}

/// D41: the deployment profile's chunk plan for a policy (size `T - P0 - S`)
fn chunk_plan(sh: &Shape, policy: &Policy, run_profile: &str) -> Result<ChunkPlan, String> {
    let size = sh.tokens.checked_sub(policy.prefix.len() + policy.suffix.len()).filter(|n| *n > 0).ok_or("classifier: the policy's template leaves no content position")?;
    Ok(ChunkPlan { size, overlap: chunk_overlap_of(run_profile)? })
}

fn manifest(path: &Path) -> Result<J, String> {
    let b = read_regular_file_bounded(path, MAX_MANIFEST_BYTES, false)?;
    parse_json(&b).map_err(|e| format!("{}: {e}", path.display()))
}

fn sha_hex(s: &str, path: &Path, what: &str) -> Result<String, String> {
    if s.len() != 64 || !s.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err(format!("{}: {what} is not a 64-hex-digit SHA-256", path.display()));
    }
    Ok(s.to_ascii_lowercase())
}

/// **R-C1'S TABLES READER** (TEST BUILDS ONLY since round 14, REVIEW_R13
/// N-r13-10: no production path trusts the files again): the embedding
/// (token_io.json), the margin vector, BOS and the final norm
/// (classifier.json), each binary table read with its length checked first
/// and its SHA-256 streamed and compared with its own manifest
#[cfg(test)]
pub(crate) fn load_classifier_tables(dir: &Path, d: usize) -> Result<(ClassifierTables, u64, FinalNorm), String> {
    read_classifier_files(dir, d).map(|(t, bos, norm, _)| (t, bos, norm))
}

/// the R-C1 file reader, also returning the embedding file's SHA-256 (the
/// streamed digest, equal to its manifest's): R-C2's
/// [`super::classify_tied::load_tied_classifier_tables`] compares it, the
/// margin row, BOS and the final norm with the pinned tensor's re-derivation
pub(crate) fn read_classifier_files(dir: &Path, d: usize) -> Result<(ClassifierTables, u64, FinalNorm, [u8; 32]), String> {
    let tp = dir.join("token_io.json");
    let cp = dir.join("classifier.json");
    let tio = manifest(&tp)?;
    let cj = manifest(&cp)?;
    let et = tio.get("embedding_table").map_err(|e| format!("{}: {e}", tp.display()))?;
    let emb_sha = sha_hex(et.get("sha256").and_then(J::str).map_err(|e| format!("{}: {e}", tp.display()))?, &tp, "embedding_table.sha256")?;
    let shape = et.get("shape").and_then(J::arr).map_err(|e| format!("{}: embedding_table.shape: {e}", tp.display()))?;
    let uint = |j: &J, what: &str| -> Result<usize, String> { j.i64().ok().and_then(|v| usize::try_from(v).ok()).ok_or_else(|| format!("{what}: not a nonnegative integer")) };
    if shape.len() != 2 {
        return Err(format!("{}: embedding_table.shape is not [V, d]", tp.display()));
    }
    let (v, ed) = (uint(&shape[0], "embedding_table.shape[0]")?, uint(&shape[1], "embedding_table.shape[1]")?);
    if cj.get("schema").and_then(J::str).map_err(|e| format!("{}: {e}", cp.display()))? != "zk60-classifier-tables/1" {
        return Err(format!("{}: not schema zk60-classifier-tables/1", cp.display()));
    }
    let mv = cj.get("margin_vector").map_err(|e| format!("{}: {e}", cp.display()))?;
    let w_sha = sha_hex(mv.get("sha256").and_then(J::str).map_err(|e| format!("{}: margin_vector: {e}", cp.display()))?, &cp, "margin_vector.sha256")?;
    let wd = uint(mv.get("d").map_err(|e| format!("{}: margin_vector: {e}", cp.display()))?, "margin_vector.d")?;
    if ed != d || wd != d {
        return Err(format!("classifier tables: the embedding is {ed} wide and the margin vector {wd}; the block width is {d}"));
    }
    let bos = uint(cj.get("bos").map_err(|e| format!("{}: {e}", cp.display()))?, "bos")? as u64;
    if let Some(b) = tio.opt("bos") {
        if uint(b, "token_io.json bos")? as u64 != bos {
            return Err(format!("{} and {} declare different BOS ids", tp.display(), cp.display()));
        }
    }
    let fnm = cj.get("final_norm").map_err(|e| format!("{}: {e}", cp.display()))?;
    let int = |k: &str| fnm.get(k).and_then(J::i64).map_err(|e| format!("{}: final_norm.{k}: {e}", cp.display()));
    let tn = u32::try_from(int("tn")?).map_err(|_| format!("{}: final_norm.tn is out of range", cp.display()))?;
    let norm = FinalNorm { g0: int("g0")?, cn: int("cn")?, tn, ceps: int("ceps")? };
    let n = v.checked_mul(d).ok_or("classifier tables: V x d overflows")?;
    let mut emb: Vec<i16> = Vec::with_capacity(n);
    read_exact_streamed(&dir.join("embedding_int16.bin"), 2 * n, &emb_sha, |b| emb.extend(b.chunks_exact(2).map(|c| i16::from_le_bytes([c[0], c[1]]))))?;
    let mut w: Vec<i16> = Vec::with_capacity(d);
    read_exact_streamed(&dir.join("margin_int16.bin"), 2 * d, &w_sha, |b| w.extend(b.chunks_exact(2).map(|c| i16::from_le_bytes([c[0], c[1]]))))?;
    Ok((ClassifierTables::new(v, d, emb, w)?, bos, norm, unhex32(&emb_sha)?))
}

/// the content ids: a 0600 file or stdin (never the command line)
fn content_of(f: &[(String, String)]) -> Result<Vec<u64>, String> {
    read_prompt_file(need(f, "--content-file")?).map_err(|e| e.replace("--prompt-file", "--content-file"))
}

fn verdict_text(b: u8) -> &'static str {
    if b == 1 {
        "flagged"
    } else {
        "not-flagged"
    }
}

fn ids_json(v: &[u64]) -> String {
    format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Writer {
    Prover,
    Verifier,
}

impl Writer {
    fn text(self) -> &'static str {
        match self {
            Writer::Prover => "zk60_classify prove, WITHOUT a verification (unverified)",
            Writer::Verifier => "zk60_classify verify, after its fresh-process verification of the run directory, from its own data",
        }
    }
}

/// THE STATEMENT a classifier run directory carries, rendered from the
/// writer's own data (the verifier re-renders and compares: B-3)
fn render(p: &ExportPublic, st: &ClassifyRunStatement, label: &str, writer: Writer) -> Result<String, String> {
    let cp = &st.cp;
    Ok(format!(
        "{{\n \"schema\": {},\n \"scope\": {},\n \"statement_written_by\": {},\n \"run_profile\": {},\n \"block_profile\": {},\n \"blocks\": {},\n \"export_variant\": {},\n \"trained_statement_identity\": {},\n \"policy\": {},\n \"verdict\": {},\n \"verdict_bit\": {},\n \"threshold_c\": {},\n \"yes_id\": {},\n \"no_id\": {},\n \"template_prefix_ids\": {},\n \"template_suffix_ids\": {},\n \"content_length_n\": {},\n \"chunk\": {{\"index\": {}, \"count\": {}, \"range\": [{}, {}], \"content_total\": {}, \"chunk_size\": {}, \"overlap\": {}, \"split\": \"end-aligned (DESIGN v2.2 13.1); a short content is one chunk of its length (v2.4 15)\"}},\n \"T\": {},\n \"item_length\": {},\n \"pad_id\": {},\n \"pad_positions\": {},\n \"verdict_row\": {},\n \"control_ids_below\": {},\n \"tokenizer\": {},\n \"margin_vector_digest\": {},\n \"margin_scale\": {:e},\n \"tied_source\": {},\n \"embedding_digest\": {},\n \"bos\": {},\n \"final_norm\": {{\"g0\": {}, \"cn\": {}, \"tn\": {}, \"ceps\": {}}},\n \"classifier_profile_digest\": {},\n \"rulings\": {},\n \"context_label\": {},\n \"context\": {},\n \"input_token_endpoint_root\": {},\n \"whole_run_floor_bits\": {},\n \"parameter_line\": {}\n}}\n",
        js(CLASSIFY_STATEMENT_SCHEMA),
        // [A25] a W16R2 development profile's statement says what it is
        // ([D113] the J v2 production profile's, checked first; every other scope is unchanged)
        js(if st.profile() == super::super::run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_PROD_JV2 { w16r2::JV2_PROD_SCOPE } else if st.is_joint() { "W16B6J public-content development proof using compact revision 2 blocks and one joint boundary opening." } else if super::super::shape::is_w16b6b_profile(st.sh().profile) {w16r2::B6B_DEV_SCOPE} else if w16r2::is_dev(st.profile()) { w16r2::DEV_SCOPE } else { "a classifier proof (DESIGN_CLASSIFIER v2.4, rung R-C3): the approved integer model's verdict on hidden content under a pre-registered policy; the margin row and the embedding re-derived from the pinned tied tensor; one external endpoint; the verdict bit and the content length are public (D45); a short item's trailing positions hold the public pad id; NOT a privacy acceptance" }),
        js(writer.text()),
        js(st.profile()),
        js(st.sh().profile),
        st.l(),
        js(&p.ex.variant),
        js(&hex(&st.model_identity())),
        js(&cp.policy.id),
        js(verdict_text(st.verdict())),
        st.verdict(),
        cp.policy.c,
        cp.policy.yes,
        cp.policy.no,
        ids_json(&cp.policy.prefix),
        ids_json(&cp.policy.suffix),
        cp.n,
        st.chunk().index,
        st.chunk().count,
        st.chunk().a,
        st.chunk().b,
        st.chunk().total,
        st.chunk().size,
        st.chunk().overlap,
        cp.tokens,
        cp.item_len(),
        cp.policy.pad,
        cp.pad_positions(),
        cp.verdict_row(),
        cp.policy.num_special,
        js(&cp.policy.tokenizer),
        js(&hex(&cp.w_digest)),
        cp.policy.margin_scale(),
        js(&super::classify_tied::TiedSource::of_run_profile(st.profile())?.describe()),
        js(&hex(&cp.emb_digest)),
        cp.bos,
        cp.norm.g0,
        cp.norm.cn,
        cp.norm.tn,
        cp.norm.ceps,
        js(&hex(&cp.digest_under(st.profile()))),
        js(&rulings_text()),
        js(label),
        js(&hex(&st.context())),
        js(&hex(&st.in_root())),
        st.whole_run().floor_bits,
        js(&st.parameter_line()?)
    ))
}

/// what a found statement names that the verifier cannot re-derive: the
/// verdict, the content length, the context and the root (all checked by
/// the byte-for-byte re-render)
struct Found {
    verdict: u8,
    n: usize,
    chunk_index: usize,
    chunk_total: usize,
    policy: String,
    context: Digest,
    root: Digest,
}

fn found_statement(bytes: &[u8]) -> Result<Found, String> {
    let j = parse_json(bytes).map_err(|e| format!("statement.json: {e}"))?;
    let s = |k: &str| j.get(k).and_then(J::str).map_err(|e| format!("statement.json: {k}: {e}"));
    let i = |k: &str| j.get(k).and_then(J::i64).map_err(|e| format!("statement.json: {k}: {e}"));
    if s("schema")? != CLASSIFY_STATEMENT_SCHEMA {
        return Err(format!("statement.json: not schema {CLASSIFY_STATEMENT_SCHEMA}"));
    }
    let verdict = u8::try_from(i("verdict_bit")?).ok().filter(|b| *b <= 1).ok_or("statement.json: verdict_bit is not 0 or 1")?;
    let n = usize::try_from(i("content_length_n")?).map_err(|_| "statement.json: content_length_n is negative")?;
    let ch = j.get("chunk").map_err(|e| format!("statement.json: chunk: {e}"))?;
    let cu = |k: &str| ch.get(k).and_then(J::i64).map_err(|e| format!("statement.json: chunk.{k}: {e}")).and_then(|v| usize::try_from(v).map_err(|_| format!("statement.json: chunk.{k} is negative")));
    let (chunk_index, chunk_total) = (cu("index")?, cu("content_total")?);
    Ok(Found { verdict, n, chunk_index, chunk_total, policy: s("policy")?.to_string(), context: unhex32(s("context")?)?, root: unhex32(s("input_token_endpoint_root")?)? })
}

/// the CLI's source: the stage witnesses from the sealing pass, the block
/// witnesses rebuilt from the builder's chain (parity re-checked)
struct CliSource<'a> {
    p: &'a ExportPublic,
    seq: &'a SeqIn,
    ids: Ids,
    stage_in: Option<(StageInWitness, Vec<i16>)>,
    stage_out: Option<StageOutCWitness>,
    x: Vec<i16>,
    parity: usize,
    /// the CLI's own sealing pass ([`seal_chain`]) has run the builder, the
    /// int16 check, parity and CS-3 on every block before any header
    sealed: bool,
    /// **[A24]** the witnesses the sealing pass kept (a resident server's budget; empty for
    /// every CLI command): block `k`'s is used only at the very stage shape and input plane
    /// it was built from, else the block's witness is rebuilt as before
    kept: Vec<Option<KeptWitness>>,
}

/// [A24] a witness the sealing pass kept: the stage shape and the input plane it was built
/// from (the builder is a function of the block, the shape and the plane), and the
/// ownership-bound [`super::super::protocol::SealedWitness`] (which carries optional
/// sealing-pass histograms only when `HL_HOST_FAST_W2=1` on a resident server)
type KeptWitness = (Shape, Vec<i16>, super::super::protocol::SealedWitness);

/// [A24] a witness's plane words, in bytes (the server's per-request budget)
fn witness_bytes(w: &Witness) -> u64 {
    w.planes.iter().map(|p| 8 * p.len() as u64).sum()
}

impl CliSource<'_> {
    fn witness_inner(&mut self, k: usize, blk: &BlockPublic, ssh: &Shape) -> Result<super::super::protocol::SealedWitness, String> {
        let sh = &self.p.sh;
        // ROUND 16: the block's own builder (R13 accuracy data at the stage's G); [A24] the
        // sealing pass's own witness when it kept the one this stage would build
        let sw = match self.kept.get_mut(k).and_then(Option::take) {
            Some((ks, kx, ksw)) if ks == *ssh && kx == self.x => ksw,
            _ => super::super::protocol::SealedWitness::unsealed(super::super::witness::build_for_block(ssh, blk, &self.x)?),
        };
        // ROUND 16: the stage shape's own plane ids (an R13 stage is the run
        // seed at its layer's gate denominator; the plane list is the same)
        let ids = Ids::new(ssh)?;
        if ids.at(A_X2) != self.ids.at(A_X2) {
            return Err(format!("classifier run: block {k}'s stage shape moves the output plane"));
        }
        let out: Vec<i16> = sw.witness().planes[ids.at(A_X2)].iter().map(|v| i16::try_from(*v).map_err(|_| "classifier run: a block output outside int16".to_string())).collect::<Result<_, _>>()?;
        let next = unpad(sh, &out);
        if next != self.seq.load(&self.p.ex, sh, self.p.layers[k])?.1 {
            return Err(format!("classifier run: block {k}'s output is not the export's x_out_L{:02} (parity)", self.p.layers[k]));
        }
        self.parity += 1;
        self.x = next;
        Ok(sw)
    }
}

impl ClassifyRunSource for CliSource<'_> {
    fn stage_in(&mut self) -> Result<(StageInWitness, Vec<i16>), String> {
        self.stage_in.take().ok_or_else(|| "classifier run: stage IN-C asked twice".to_string())
    }
    fn witness(&mut self, k: usize, blk: &BlockPublic, ssh: &Shape) -> Result<Witness, String> {
        self.witness_inner(k, blk, ssh).map(super::super::protocol::SealedWitness::into_witness)
    }
    fn witness_sealed(&mut self, k: usize, blk: &BlockPublic, ssh: &Shape) -> Result<super::super::protocol::SealedWitness, String> {
        self.witness_inner(k, blk, ssh)
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
        Ok(pad_plane(&self.p.sh, &self.seq.load(&self.p.ex, &self.p.sh, self.p.layers[k])?.1))
    }
    fn stage_out(&mut self) -> Result<StageOutCWitness, String> {
        self.stage_out.take().ok_or_else(|| "classifier run: stage OUT-C asked twice".to_string())
    }
    /// the CLI's own sealing pass ran the builder, int16, parity and CS-3 on
    /// every block before any header
    fn seal_check(&mut self, k: usize, _blk: &BlockPublic, _ssh: &Shape, _check: &mut dyn FnMut(&Witness) -> Result<(), String>) -> Result<(), String> {
        if self.sealed {
            Ok(())
        } else {
            Err(format!("classifier run: block {k} was not sealed by the CLI's sealing pass"))
        }
    }
}

/// the sealing chain (the token CLI's, PR4-4): every block from the builder's
/// own chain, int16, parity, CS-3; the builder's last plane ([A24] over any block
/// source: the export's digest-checked reloads, or a resident server's kept blocks)
fn seal_chain(p: &ExportPublic, seq: &SeqIn, blocks: &mut dyn TokenBlocks, x_in0: Vec<i16>) -> Result<Vec<i16>, String> {
    seal_chain_keeping(p, seq, blocks, x_in0, 0).map(|(x, _)| x)
}

/// [A24] [`seal_chain`], keeping each block's witness (with its stage shape and input plane)
/// while their total stays within `budget` bytes (0: none kept, `seal_chain` itself). Every
/// check, in its order and with its string, is `seal_chain`'s.
fn seal_chain_keeping(p: &ExportPublic, seq: &SeqIn, blocks: &mut dyn TokenBlocks, x_in0: Vec<i16>, budget: u64) -> Result<(Vec<i16>, Vec<Option<KeptWitness>>), String> {
    let sh = &p.sh;
    let is_resident = blocks.resident();
    let mut x = x_in0;
    let mut kept: Vec<Option<KeptWitness>> = Vec::with_capacity(if budget > 0 { p.model.layers.len() } else { 0 });
    let mut used = 0u64;
    for (k, r) in p.model.layers.iter().enumerate() {
        // ROUND 16 (REVIEW_R13 §10 item 3): the bound layer record's whole
        // stage context — its own calibration and, at R13, its gate
        // denominator (native `LayerRecord::shape_at`); at a legacy shape this
        // is the token CLI's `cli_stage_shape`
        let ssh = r.shape_at(sh).map_err(|e| format!("block {k}: {e} (the sealing pass, before any header)"))?;
        let ids = Ids::new(&ssh)?;
        let lay = super::super::layout::Layout::for_shape(&ssh)?;
        let blk = blocks.block(k)?;
        let w = super::super::witness::build_for_block(&ssh, &blk, &x).map_err(|e| format!("block {k}: the witness builder refuses: {e} (the sealing pass, before any header)"))?;
        let out: Vec<i16> = w.planes[ids.at(A_X2)].iter().map(|v| i16::try_from(*v).map_err(|_| format!("block {k}: an output outside int16 (the sealing pass, before any header)"))).collect::<Result<_, _>>()?;
        let next = unpad(sh, &out);
        if next != seq.load(&p.ex, sh, p.layers[k])?.1 {
            return Err(format!("block {k}: the builder's output is not the export's x_out_L{:02} (parity, in the sealing pass, before any header)", p.layers[k]));
        }
        let wb = if budget > 0 { witness_bytes(&w) } else { 0 };
        let keep_this = budget > 0 && used.saturating_add(wb) <= budget;
        let sw = if keep_this && is_resident && crate::zk::host_fast_w2_on() {
            super::super::protocol::check_lookup_misses_sealed(&ssh, &lay, &blk, w, false)
                .map_err(|e| format!("block {k}: {e} (the sealing pass, before any header)"))?
        } else {
            super::super::protocol::check_lookup_misses(&ssh, &lay, &blk, &w)
                .map_err(|e| format!("block {k}: {e} (the sealing pass, before any header)"))?;
            super::super::protocol::SealedWitness::unsealed(w)
        };
        let x_in = std::mem::replace(&mut x, next);
        if budget > 0 {
            if keep_this {
                used += wb;
                kept.push(Some((ssh, x_in, sw)));
            } else {
                kept.push(None);
            }
        }
    }
    Ok((x, kept))
}

/// `HL_CLASSIFY_HOST_FAST=1` counterpart of [`CliSource`] carrying the `x_out_L{k}` outputs
/// retained from [`seal_chain_keeping_fast`] (C3: verified against `manifest.json` when present,
/// otherwise raw reads of the same files the sealing pass compared).
struct CliSourceFast<'a> {
    p: &'a ExportPublic,
    seq: &'a SeqIn,
    ids: Ids,
    stage_in: Option<(StageInWitness, Vec<i16>)>,
    stage_out: Option<StageOutCWitness>,
    x: Vec<i16>,
    parity: usize,
    sealed: bool,
    kept: Vec<Option<KeptWitness>>,
    verified_outs: Vec<Vec<i16>>,
}

impl CliSourceFast<'_> {
    fn witness_inner(&mut self, k: usize, blk: &BlockPublic, ssh: &Shape) -> Result<super::super::protocol::SealedWitness, String> {
        let sh = &self.p.sh;
        let sw = match self.kept.get_mut(k).and_then(Option::take) {
            Some((ks, kx, ksw)) if ks == *ssh && kx == self.x => ksw,
            _ => super::super::protocol::SealedWitness::unsealed(super::super::witness::build_for_block(ssh, blk, &self.x)?),
        };
        let ids = Ids::new(ssh)?;
        if ids.at(A_X2) != self.ids.at(A_X2) {
            return Err(format!("classifier run: block {k}'s stage shape moves the output plane"));
        }
        let out: Vec<i16> = sw.witness().planes[ids.at(A_X2)].iter().map(|v| i16::try_from(*v).map_err(|_| "classifier run: a block output outside int16".to_string())).collect::<Result<_, _>>()?;
        let next = unpad(sh, &out);
        let expected_out;
        let want: &[i16] = if let Some(cached) = self.verified_outs.get(k) {
            record_classify_host_fast_hit(CHF_C3_SEQ_BOUNDARY);
            cached.as_slice()
        } else {
            expected_out = self.seq.load(&self.p.ex, sh, self.p.layers[k])?.1;
            expected_out.as_slice()
        };
        if next != want {
            return Err(format!("classifier run: block {k}'s output is not the export's x_out_L{:02} (parity)", self.p.layers[k]));
        }
        self.parity += 1;
        self.x = next;
        Ok(sw)
    }
}

impl ClassifyRunSource for CliSourceFast<'_> {
    fn stage_in(&mut self) -> Result<(StageInWitness, Vec<i16>), String> {
        self.stage_in.take().ok_or_else(|| "classifier run: stage IN-C asked twice".to_string())
    }
    fn witness(&mut self, k: usize, blk: &BlockPublic, ssh: &Shape) -> Result<Witness, String> {
        self.witness_inner(k, blk, ssh).map(super::super::protocol::SealedWitness::into_witness)
    }
    fn witness_sealed(&mut self, k: usize, blk: &BlockPublic, ssh: &Shape) -> Result<super::super::protocol::SealedWitness, String> {
        self.witness_inner(k, blk, ssh)
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
        if let Some(cached) = self.verified_outs.get(k) {
            record_classify_host_fast_hit(CHF_C3_SEQ_BOUNDARY);
            Ok(pad_plane(&self.p.sh, cached))
        } else {
            Ok(pad_plane(&self.p.sh, &self.seq.load(&self.p.ex, &self.p.sh, self.p.layers[k])?.1))
        }
    }
    fn stage_out(&mut self) -> Result<StageOutCWitness, String> {
        self.stage_out.take().ok_or_else(|| "classifier run: stage OUT-C asked twice".to_string())
    }
    fn seal_check(&mut self, k: usize, _blk: &BlockPublic, _ssh: &Shape, _check: &mut dyn FnMut(&Witness) -> Result<(), String>) -> Result<(), String> {
        if self.sealed {
            Ok(())
        } else {
            Err(format!("classifier run: block {k} was not sealed by the CLI's sealing pass"))
        }
    }
}

/// Out-of-line `HL_CLASSIFY_HOST_FAST=1` sealing chain (C3 retained verified outputs + C4 A33
/// `check_lookup_misses_after_public_check`, plus W2-2 `SealedHistograms` when resident and
/// `HL_HOST_FAST_W2=1`), keeping [`seal_chain_keeping`] verbatim when unset.
#[allow(clippy::type_complexity)]
#[inline(never)]
fn seal_chain_keeping_fast(p: &ExportPublic, seq: &SeqIn, blocks: &mut dyn TokenBlocks, x_in0: Vec<i16>, budget: u64) -> Result<(Vec<i16>, Vec<Option<KeptWitness>>, Vec<Vec<i16>>), String> {
    let sh = &p.sh;
    let is_resident = blocks.resident();
    let mut x = x_in0;
    let mut kept: Vec<Option<KeptWitness>> = Vec::with_capacity(if budget > 0 { p.model.layers.len() } else { 0 });
    let mut verified_outs: Vec<Vec<i16>> = Vec::with_capacity(p.model.layers.len());
    let mut used = 0u64;
    for (k, r) in p.model.layers.iter().enumerate() {
        let ssh = r.shape_at(sh).map_err(|e| format!("block {k}: {e} (the sealing pass, before any header)"))?;
        let ids = Ids::new(&ssh)?;
        let lay = super::super::layout::Layout::for_shape(&ssh)?;
        let blk = blocks.block(k)?;
        let w = super::super::witness::build_for_block(&ssh, &blk, &x).map_err(|e| format!("block {k}: the witness builder refuses: {e} (the sealing pass, before any header)"))?;
        let out: Vec<i16> = w.planes[ids.at(A_X2)].iter().map(|v| i16::try_from(*v).map_err(|_| format!("block {k}: an output outside int16 (the sealing pass, before any header)"))).collect::<Result<_, _>>()?;
        let next = unpad(sh, &out);
        let loaded = seq.load(&p.ex, sh, p.layers[k])?.1;
        if next != loaded {
            return Err(format!("block {k}: the builder's output is not the export's x_out_L{:02} (parity, in the sealing pass, before any header)", p.layers[k]));
        }
        let wb = if budget > 0 { witness_bytes(&w) } else { 0 };
        let keep_this = budget > 0 && used.saturating_add(wb) <= budget;
        // C4 (A33): `witness::build_for_block(&ssh, &blk, &x)` above always ran
        // `blk.check_for_shape(&ssh)` on this exact `&blk` and `&ssh`.
        record_classify_host_fast_hit(CHF_C4_CS3_SKIP);
        let sw = if keep_this && is_resident && crate::zk::host_fast_w2_on() {
            super::super::protocol::check_lookup_misses_sealed(&ssh, &lay, &blk, w, true)
                .map_err(|e| format!("block {k}: {e} (the sealing pass, before any header)"))?
        } else {
            super::super::protocol::check_lookup_misses_after_public_check(&ssh, &lay, &blk, &w)
                .map_err(|e| format!("block {k}: {e} (the sealing pass, before any header)"))?;
            super::super::protocol::SealedWitness::unsealed(w)
        };
        verified_outs.push(loaded);
        let x_in = std::mem::replace(&mut x, next);
        if budget > 0 {
            if keep_this {
                used += wb;
                kept.push(Some((ssh, x_in, sw)));
            } else {
                kept.push(None);
            }
        }
    }
    Ok((x, kept, verified_outs))
}

/// `zk60_classify prove ...` (see the module text)
pub fn classify_prove_command(args: &[String]) -> i32 {
    if args.iter().any(|a| a == "--content") {
        eprintln!("zk60_classify prove: {CONTENT_ON_COMMAND_LINE}");
        return 2;
    }
    let f = match flags(args, &["--export", "--tables", "--policy", "--content-file", "--chunk", "--seq", "--seq-dir", "--out", "--owner-dir", "--label"], &[w16r2::DEV_W16R2_SWITCH,w16r2::DEV_W16B6B_SWITCH,w16r2::DEV_W16B6B_V2_SWITCH,w16r2::DEV_W16B6J_SWITCH,w16r2::DEV_W16B6J_V2_SWITCH,w16r2::PROD_W16B6J_V2_SWITCH]) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("zk60_classify prove: {e}");
            return 2;
        }
    };
    match prove_inner(&f) {
        Ok(()) => 0,
        // D65(2): one constant external refusal; the detail goes to the owner's private log
        Err(e) => crate::private_block::trained_block::refusal::refuse("classify-prove", &e),
    }
}

/// TEST BUILDS ONLY: run [`classify_prove_command`] capturing this thread's JSON event lines.
#[cfg(test)]
pub(crate) fn classify_prove_capturing_for_test(args: &[String]) -> (i32, Vec<String>) {
    with_captured_events(|| classify_prove_command(args))
}

/// TEST BUILDS ONLY: run [`classify_prove_command`] under `catch_unwind` while still capturing
/// all JSON event lines emitted on this thread before a panic unwinds.
#[cfg(test)]
pub(crate) fn classify_prove_capturing_unwind_for_test(args: &[String]) -> (Result<i32, Box<dyn std::any::Any + Send>>, Vec<String>) {
    with_captured_events(|| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| classify_prove_command(args))))
}

#[path = "classify_batch.rs"]
mod batch;
pub use batch::classify_prove_batch_command;

// [A24] the resident classifier servers (`serve`, `check-serve`): process forms of `prove`
// and of `verify` + `input-owner` + `label`; no receipt or statement byte changes
#[path = "classify_serve.rs"]
mod serve;
pub use serve::{classify_check_serve_command, classify_serve_command, classify_serve_prepared_command};

// [A25] the W16R2 DEVELOPMENT classifier profile (unregistered; public development content only),
// behind every command's `--dev-w16r2-public-content-only` switch
#[path = "classify_w16r2.rs"]
pub(crate) mod w16r2;

#[path = "classify_j_config_export.rs"]
mod j_config_export;
pub use j_config_export::classify_export_j_config_command;

/// A5 (token round 18): what a `prove-batch` job borrows from its batch — the
/// one digest pass, the one tied table derivation and the whole content, all
/// immutable — and the batch's ONE claim, which the job's directories join
/// when it completes (REVIEW A5 finding 1)
struct SharedProve<'a> {
    p: &'a ExportPublic,
    bound: &'a super::classify_tied::BoundClassifierTables,
    whole: &'a [u64],
    /// a batch's claim (`prove-batch`); `None`: the job keeps its own directories once proved
    claim: Option<&'a mut batch::BatchClaim>,
    /// **[A24]** a resident server's blocks (`classify-serve`), each the digest pass's own
    /// object: the sealing pass and the run read them instead of reloading every block from
    /// the export twice; `None`: the export's digest-checked reloads, as before
    /// ([A26] each a `run::fork::KeptBlock`: the block with its startup digest and CS-1 / CS-4
    /// pass, which the prover takes only under `HL_A26_KEPT`)
    blocks: Option<&'a [std::sync::Arc<super::super::run::fork::KeptBlock>]>,
    /// [A24] with `blocks`: the bytes of sealing-pass witnesses the run may reuse (0: each
    /// block's witness rebuilt by the run, as `prove` does)
    witness_budget: u64,
    /// **[A28]** a resident server lane's run gate (`classify-serve` with `HL_A28_SEAL_AHEAD`): held
    /// from just before the run (`prove_classify_run_with`) to the end of the request, so the next
    /// request's sealing pass may run beside this request's run while at most one request of the
    /// lane runs at a time. Only WHEN the run starts changes; `None`: no gate, as before
    run_gate: Option<&'a std::sync::Mutex<()>>,
}

fn prove_inner(f: &[(String, String)]) -> Result<(), String> {
    prove_with_public(f, None)
}

/// [GPU-CLASSIFIER LANE, diagnostic only] one wall-clock line per CLI phase,
/// printed only under `HL_PB_TIMING=1`; durations only, never a value
fn cli_phase(side: &str, what: &str, t: &mut Instant) {
    if super::super::timing::enabled() {
        event(format!("PB-CLI {side} | {what} | {:.3} s", t.elapsed().as_secs_f64()));
    }
    *t = Instant::now();
}

fn prove_with_public(f: &[(String, String)], shared: Option<SharedProve<'_>>) -> Result<(), String> {
    prove_with_input(f, shared, None)
}

fn prove_with_input(
    f: &[(String, String)],
    shared: Option<SharedProve<'_>>,
    prepared: Option<PreparedProof>,
) -> Result<(), String> {
    crate::gpu::require_live()?;
    if classify_host_fast_on() {
        return prove_with_public_fast(f, shared, prepared);
    }
    let t_all = Instant::now();
    let mut tp = Instant::now();
    let (ProofDirectories { out, incomplete, unverified, owners_dir, claimed }, prepared) =
        proof_directories(f, prepared)?;
    let label = label_of(f)?;
    let seq = SeqIn::of(f)?;
    let export = PathBuf::from(need(f, "--export")?);
    let loaded_p;
    let p = match shared.as_ref() {
        Some(s) => s.p,
        None => { loaded_p = load_export_for(&export, f)?; &loaded_p }
    };
    cli_phase("prove", "args + directories + load_export (the digest pass)", &mut tp);
    let sh = &p.sh;
    // R-C2: the policy first (its yes / no ids and public margin scale), then
    // the tables RE-DERIVED from the pinned tied tensor and compared with the
    // files; the run's margin row is the recomputed one
    let policy = policy_by_id(need(f, "--policy")?)?;
    let loaded_bound;
    let bound = match shared.as_ref() {
        Some(s) => s.bound,
        None => {
            loaded_bound = super::classify_tied::load_tied_classifier_tables(p, &export, Path::new(need(f, "--tables")?), &policy)?;
            &loaded_bound
        }
    };
    bound.check_for(sh, p.profile, &p.model, &policy)?;
    cli_phase("prove", "tied classifier tables (re-derived from the pinned checkpoint)", &mut tp);
    let tables = bound.tables();
    let loaded_whole;
    let whole: &[u64] = match shared.as_ref() {
        Some(s) => s.whole,
        None => { loaded_whole = content_of(f)?; &loaded_whole }
    };
    let index: usize = flag(f, "--chunk").unwrap_or("0").parse().map_err(|_| "--chunk: a chunk index (0, 1, ...)")?;
    // round 14: a short content is one chunk of its true length
    let ch = ChunkRef::derive(whole.len(), index, chunk_plan(sh, &policy, p.profile)?)?;
    let content = whole[ch.a..ch.b].to_vec();
    let cp = ClassifierProfile::new(sh, tables, bound.bos(), bound.norm(), &policy, content.len(), Tier::R1_MVP)?;
    let tokens = cp.tokens_of(&content)?;
    event(format!("{{\"event\":\"loaded\",\"export_variant\":{},\"run_profile\":{},\"blocks\":{},\"trained_statement_identity\":{},\"policy\":{},\"chunk\":{},\"chunks\":{},\"content_length_n\":{}}}", js(&p.ex.variant), js(p.profile), p.layers.len(), js(&hex(&p.model.identity())), js(&policy.id), ch.index, ch.count, cp.n));
    // the honest pipeline's refusals (template, control ids, lengths) fire
    // here, before any header (H-1)
    let (wit_in, b_in, in_plane) = super::stage_in_c::honest_inputs(&cp, tables, &tokens)?;
    let x_in0 = seq.load(&p.ex, sh, p.layers[0])?.0;
    if unpad(sh, &b_in) != x_in0 {
        return Err("classifier run: the embedding table does not embed the item to the export's x_in_L00".into());
    }
    cli_phase("prove", "content, honest stage IN-C inputs, x_in load", &mut tp);
    // [A24] a resident server's kept blocks, else the export's digest-checked reloads
    let resident = shared.as_ref().and_then(|s| s.blocks);
    let budget = shared.as_ref().map_or(0, |s| s.witness_budget);
    let (x_last, seal_loads, kept_witnesses) = match resident {
        Some(kept) => {
            let (x_last, w) = seal_chain_keeping(p, &seq, &mut super::run::KeptResidentBlocks(kept), x_in0.clone(), budget)?;
            (x_last, 0, w)
        }
        None => {
            let mut seal_blocks = ExportTokenBlocks::new(p);
            let x_last = seal_chain(p, &seq, &mut seal_blocks, x_in0.clone())?;
            (x_last, seal_blocks.loads, Vec::new())
        }
    };
    cli_phase("prove", "seal_chain (every block: load, witness, int16, parity, CS-3)", &mut tp);
    // the public verdict row (T - 1, or P0 + n + S - 1 for a short item)
    let vr = cp.verdict_row();
    let mut row = vec![0i64; cp.d_pad];
    for (i, v) in x_last[vr * cp.d..(vr + 1) * cp.d].iter().enumerate() {
        row[i] = i64::from(*v);
    }
    let ov = super::stage_out_c::out_values(&cp, tables, &row, true)?;
    let wout = super::stage_out_c::witness_from_values(&cp, &ov)?;
    let ctx = stack_context(&p.ex.variant, &p.layers, label)?;
    let spec = input_endpoint_spec(sh, ctx, &cp)?;
    let (root, owner) = match prepared {
        Some(owner) => (owner.commitment().root, owner),
        None => seal_input(&spec, &in_plane, &sh.hash_tag())?,
    };
    let st = ClassifyRunStatement::new_chunk(RunShape::new(sh.clone(), p.layers.len(), p.profile)?, ctx, p.digests.clone(), &p.model, bound, &policy, content.len(), Tier::R1_MVP, root, ov.verdict, whole.len(), index)?;
    if st.chunk() != ch {
        return Err("classifier run: the statement's chunk is not the prover's slice".into());
    }
    let mut disk = run_sink::DirSink::create(&incomplete, p.layers.len() + 2)?;
    let mut src = CliSource { p, seq: &seq, ids: Ids::new(sh)?, stage_in: Some((wit_in, b_in)), stage_out: Some(wout), x: x_in0, parity: 0, sealed: true, kept: kept_witnesses };
    let mut blocks = ExportTokenBlocks::new(p);
    // [A24] the run reads the same block source as the sealing pass
    let mut kept = resident.map(super::run::KeptResidentBlocks);
    let run_blocks: &mut dyn TokenBlocks = match kept.as_mut() {
        Some(r) => r,
        None => &mut blocks,
    };
    cli_phase("prove", "stage OUT-C values, input endpoint seal, statement", &mut tp);
    // [A28] a server lane's run gate: wait here (every refusal of the sealing pass behind us, nothing
    // of the run begun) until the lane's previous request has finished, and hold it to the end
    let _run_turn = shared.as_ref().and_then(|s| s.run_gate).map(|g| g.lock().unwrap_or_else(|e| e.into_inner()));
    let t = Instant::now();
    // [A26] with a resident server's kept blocks, the prover may take their startup records
    // (`HL_A26_KEPT`); `None` for every other caller
    let (_, dec) = prove_classify_run_with(&st, run_blocks, resident, bound, &mut src, owner, None, &mut |k, bytes| {
        let n = bytes.len();
        SegmentSink::accept(&mut disk, k, bytes)?;
        event(format!("{{\"event\":\"segment\",\"index\":{k},\"bytes\":{n},\"elapsed_seconds\":{:.3}}}", t.elapsed().as_secs_f64()));
        Ok(())
    })?;
    let prove_s = t.elapsed().as_secs_f64();
    cli_phase("prove", "the run (prove_classify_run_with: sealing pass, IN-C, 26 blocks, OUT-C)", &mut tp);
    if super::super::timing::enabled() {
        let s = crate::gpu::dev_stats();
        event(format!(
            "PB-CLI prove | gpu | {} | declines {} | h2d {:.3} s {} B | ntt {:.3} s | hash {:.3} s | d2h {:.3} s {} B | reenc {:.3} s | chunked {} | fold {:.3} s | vram_peak {} B",
            crate::gpu::label(), crate::gpu::declines(), s.secs_h2d, s.bytes_h2d, s.secs_ntt, s.secs_hash, s.secs_d2h, s.bytes_d2h, s.secs_reenc, s.n_chunked, s.secs_fold, s.vram_peak
        ));
    }
    if src.parity != p.layers.len() {
        return Err(format!("classifier run: parity was checked at {} of {} layers", src.parity, p.layers.len()));
    }
    st.check_written_lengths(disk.lengths())?;
    if let Some(dir) = &owners_dir {
        write_private(&dir.join("input.dec"), &dec.to_bytes())?;
    }
    drop(dec);
    write_new(&unverified.join("statement.json"), render(p, &st, label, Writer::Prover)?.as_bytes())?;
    std::fs::rename(&incomplete, &out).map_err(|e| format!("{} -> {}: {e}", incomplete.display(), out.display()))?;
    cli_phase("prove", "owner file, unverified statement, rename", &mut tp);
    // A5 (REVIEW finding 1, token round 18): a batch job's three directories
    // join the batch's ONE claim BEFORE this job's own claim lets go of them;
    // the batch releases them only just before `batch-proved`
    if let (Some(claim), Some(dir)) = (shared.and_then(|s| s.claim), &owners_dir) {
        claim.hold([&out, &unverified, dir], (seal_loads, blocks.loads));
    }
    claimed.keep();
    event(format!(
        "{{\"event\":\"proved\",\"run\":{},\"owner_dir\":{},\"verdict\":{},\"policy\":{},\"chunk\":{},\"chunks\":{},\"segments\":{},\"receipt_bytes\":{},\"prove_seconds\":{prove_s:.3},\"whole_run_floor_bits\":{},\"total_seconds\":{:.3},\"statement\":\"UNVERIFIED until zk60_classify verify publishes <run>/statement/\"}}",
        js(&out.display().to_string()),
        owners_dir.as_ref().map_or_else(|| "null".into(), |dir| js(&dir.display().to_string())),
        js(verdict_text(st.verdict())),
        js(&policy.id),
        ch.index,
        ch.count,
        disk.lengths().len(),
        disk.total_bytes(),
        st.whole_run().floor_bits,
        t_all.elapsed().as_secs_f64()
    ));
    Ok(())
}

/// Out-of-line `HL_CLASSIFY_HOST_FAST=1` prover driver (C1..C5), keeping [`prove_with_public`]
/// verbatim on the unset path.
#[inline(never)]
fn prove_with_public_fast(
    f: &[(String, String)],
    shared: Option<SharedProve<'_>>,
    prepared: Option<PreparedProof>,
) -> Result<(), String> {
    let t_all = Instant::now();
    let mut tp = Instant::now();
    let fast_telemetry = classify_host_fast_timing_on();
    let (hits_before, fb_before) = if fast_telemetry {
        (classify_host_fast_hits_snapshot(), classify_host_fast_fallbacks_snapshot())
    } else {
        ([0; 5], [0; 5])
    };
    let (ProofDirectories { out, incomplete, unverified, owners_dir, claimed }, prepared) =
        proof_directories(f, prepared)?;
    let label = label_of(f)?;
    let seq = SeqIn::of(f)?;
    let export = PathBuf::from(need(f, "--export")?);
    let loaded_p;
    let p = match shared.as_ref() {
        Some(s) => s.p,
        None => { loaded_p = load_export_for(&export, f)?; &loaded_p }
    };
    cli_phase("prove", "args + directories + load_export (the digest pass)", &mut tp);
    let sh = &p.sh;
    let policy = policy_by_id(need(f, "--policy")?)?;
    let loaded_bound;
    let bound = match shared.as_ref() {
        Some(s) => s.bound,
        None => {
            loaded_bound = super::classify_tied::load_tied_classifier_tables(p, &export, Path::new(need(f, "--tables")?), &policy)?;
            &loaded_bound
        }
    };
    bound.check_for(sh, p.profile, &p.model, &policy)?;
    cli_phase("prove", "tied classifier tables (re-derived from the pinned checkpoint)", &mut tp);
    let tables = bound.tables();
    let loaded_whole;
    let whole: &[u64] = match shared.as_ref() {
        Some(s) => s.whole,
        None => { loaded_whole = content_of(f)?; &loaded_whole }
    };
    let index: usize = flag(f, "--chunk").unwrap_or("0").parse().map_err(|_| "--chunk: a chunk index (0, 1, ...)")?;
    let ch = ChunkRef::derive(whole.len(), index, chunk_plan(sh, &policy, p.profile)?)?;
    let content = whole[ch.a..ch.b].to_vec();
    let cp = ClassifierProfile::new_bound(sh, bound, &policy, content.len(), Tier::R1_MVP)?;
    let tokens = cp.tokens_of(&content)?;
    event(format!("{{\"event\":\"loaded\",\"export_variant\":{},\"run_profile\":{},\"blocks\":{},\"trained_statement_identity\":{},\"policy\":{},\"chunk\":{},\"chunks\":{},\"content_length_n\":{}}}", js(&p.ex.variant), js(p.profile), p.layers.len(), js(&hex(&p.model.identity())), js(&policy.id), ch.index, ch.count, cp.n));
    let (wit_in, b_in, in_plane) = super::stage_in_c::honest_inputs(&cp, tables, &tokens)?;
    let x_in0 = seq.load(&p.ex, sh, p.layers[0])?.0;
    if unpad(sh, &b_in) != x_in0 {
        return Err("classifier run: the embedding table does not embed the item to the export's x_in_L00".into());
    }
    cli_phase("prove", "content, honest stage IN-C inputs, x_in load", &mut tp);
    let resident = shared.as_ref().and_then(|s| s.blocks);
    let budget = shared.as_ref().map_or(0, |s| s.witness_budget);
    let (x_last, seal_loads, kept_witnesses, verified_outs) = match resident {
        Some(kept) => {
            let (x_last, w, outs) = seal_chain_keeping_fast(p, &seq, &mut super::run::KeptResidentBlocks(kept), x_in0.clone(), budget)?;
            (x_last, 0, w, outs)
        }
        None => {
            let mut seal_blocks = ExportTokenBlocks::new(p);
            let (x_last, _, outs) = seal_chain_keeping_fast(p, &seq, &mut seal_blocks, x_in0.clone(), 0)?;
            (x_last, seal_blocks.loads, Vec::new(), outs)
        }
    };
    cli_phase("prove", "seal_chain (every block: load, witness, int16, parity, CS-3)", &mut tp);
    let vr = cp.verdict_row();
    let mut row = vec![0i64; cp.d_pad];
    for (i, v) in x_last[vr * cp.d..(vr + 1) * cp.d].iter().enumerate() {
        row[i] = i64::from(*v);
    }
    let ov = super::stage_out_c::out_values(&cp, tables, &row, true)?;
    let wout = super::stage_out_c::witness_from_values(&cp, &ov)?;
    let ctx = stack_context(&p.ex.variant, &p.layers, label)?;
    let spec = input_endpoint_spec(sh, ctx, &cp)?;
    let (root, owner) = match prepared {
        Some(owner) => (owner.commitment().root, owner),
        None => seal_input(&spec, &in_plane, &sh.hash_tag())?,
    };
    let st = ClassifyRunStatement::new_chunk_prover(RunShape::new(sh.clone(), p.layers.len(), p.profile)?, ctx, p.digests.clone(), &p.model, bound, &policy, content.len(), Tier::R1_MVP, root, ov.verdict, whole.len(), index)?;
    if st.chunk() != ch {
        return Err("classifier run: the statement's chunk is not the prover's slice".into());
    }
    let disk = run_sink::DirSink::create(&incomplete, p.layers.len() + 2)?;
    let mut src = CliSourceFast { p, seq: &seq, ids: Ids::new(sh)?, stage_in: Some((wit_in, b_in)), stage_out: Some(wout), x: x_in0, parity: 0, sealed: true, kept: kept_witnesses, verified_outs };
    let mut blocks = ExportTokenBlocks::new(p);
    let mut kept = resident.map(super::run::KeptResidentBlocks);
    let run_blocks: &mut dyn TokenBlocks = match kept.as_mut() {
        Some(r) => r,
        None => &mut blocks,
    };
    cli_phase("prove", "stage OUT-C values, input endpoint seal, statement", &mut tp);
    let mut run_turn = shared.as_ref().and_then(|s| s.run_gate).map(|g| g.lock().unwrap_or_else(|e| e.into_inner()));
    let t = Instant::now();
    let (_, dec, disk) = prove_classify_run_with_dir_sink(&st, run_blocks, resident, bound, &mut src, owner, disk, &mut |k, n| {
        event(format!("{{\"event\":\"segment\",\"index\":{k},\"bytes\":{n},\"elapsed_seconds\":{:.3}}}", t.elapsed().as_secs_f64()));
    })?;
    let prove_s = t.elapsed().as_secs_f64();
    cli_phase("prove", "the run (prove_classify_run_with: sealing pass, IN-C, 26 blocks, OUT-C)", &mut tp);
    if super::super::timing::enabled() {
        let s = crate::gpu::dev_stats();
        event(format!(
            "PB-CLI prove | gpu | {} | declines {} | h2d {:.3} s {} B | ntt {:.3} s | hash {:.3} s | d2h {:.3} s {} B | reenc {:.3} s | chunked {} | fold {:.3} s | vram_peak {} B",
            crate::gpu::label(), crate::gpu::declines(), s.secs_h2d, s.bytes_h2d, s.secs_ntt, s.secs_hash, s.secs_d2h, s.bytes_d2h, s.secs_reenc, s.n_chunked, s.secs_fold, s.vram_peak
        ));
    }
    if src.parity != p.layers.len() {
        return Err(format!("classifier run: parity was checked at {} of {} layers", src.parity, p.layers.len()));
    }
    st.check_written_lengths(disk.lengths())?;
    // Release the lane's GPU run gate once the run and segment length check complete so the
    // final `input.dec` / `statement.json` / rename fsyncs don't block the next queued run
    // (`Claimed` continues to guard this request's directories).
    run_turn.take();
    if let Some(dir) = &owners_dir {
        write_private(&dir.join("input.dec"), &dec.to_bytes())?;
    }
    drop(dec);
    write_new(&unverified.join("statement.json"), render(p, &st, label, Writer::Prover)?.as_bytes())?;
    std::fs::rename(&incomplete, &out).map_err(|e| format!("{} -> {}: {e}", incomplete.display(), out.display()))?;
    cli_phase("prove", "owner file, unverified statement, rename", &mut tp);
    if let (Some(claim), Some(dir)) = (shared.and_then(|s| s.claim), &owners_dir) {
        claim.hold([&out, &unverified, dir], (seal_loads, blocks.loads));
    }
    claimed.keep();
    event(format!(
        "{{\"event\":\"proved\",\"run\":{},\"owner_dir\":{},\"verdict\":{},\"policy\":{},\"chunk\":{},\"chunks\":{},\"segments\":{},\"receipt_bytes\":{},\"prove_seconds\":{prove_s:.3},\"whole_run_floor_bits\":{},\"total_seconds\":{:.3},\"statement\":\"UNVERIFIED until zk60_classify verify publishes <run>/statement/\"}}",
        js(&out.display().to_string()),
        owners_dir.as_ref().map_or_else(|| "null".into(), |dir| js(&dir.display().to_string())),
        js(verdict_text(st.verdict())),
        js(&policy.id),
        ch.index,
        ch.count,
        disk.lengths().len(),
        disk.total_bytes(),
        st.whole_run().floor_bits,
        t_all.elapsed().as_secs_f64()
    ));
    // Note: CLASSIFY_HOST_FAST_HITS/FALLBACKS are process-wide atomics, so in multi-lane runs
    // `req_hits` deltas include concurrent lanes' hits; `total_hits`/`total_fallbacks` are exact process-wide totals.
    if fast_telemetry {
        let h_after = classify_host_fast_hits_snapshot();
        let f_after = classify_host_fast_fallbacks_snapshot();
        let dh: [u64; 5] = std::array::from_fn(|i| h_after[i].saturating_sub(hits_before[i]));
        let df: [u64; 5] = std::array::from_fn(|i| f_after[i].saturating_sub(fb_before[i]));
        eprintln!(
            "[ZK60-CLASSIFY-HOST-FAST] active=1 req_hits=C1:{},C2:{},C3:{},C4:{},C5:{} req_fallbacks=C1:{},C2:{},C3:{},C4:{},C5:{} total_hits=C1:{},C2:{},C3:{},C4:{},C5:{} total_fallbacks=C1:{},C2:{},C3:{},C4:{},C5:{}",
            dh[0], dh[1], dh[2], dh[3], dh[4],
            df[0], df[1], df[2], df[3], df[4],
            h_after[0], h_after[1], h_after[2], h_after[3], h_after[4],
            f_after[0], f_after[1], f_after[2], f_after[3], f_after[4],
        );
    }
    drop(run_turn);
    Ok(())
}

/// a run directory CHECKED IN FULL against the verifier's own inputs
struct Checked {
    st: ClassifyRunStatement,
    p: ExportPublic,
    label: String,
    verify_s: f64,
    published: bool,
}

/// **A run directory past the B-3 door**: the statement re-rendered from the
/// verifier's own inputs and found byte for byte, the segments read at their
/// counted lengths; NO segment verified yet. `check_run` verifies them; the
/// gate's CLI-path capture (P-18) verifies them with its recorder attached,
/// so the CLI carries no capture hook.
pub(super) struct DoorPassed {
    pub st: ClassifyRunStatement,
    pub p: ExportPublic,
    pub tables: super::classify_tied::BoundClassifierTables,
    pub segs: Vec<Vec<u8>>,
    pub label: String,
    pub min_bits: u32,
    pub published: bool,
}

/// **verify's check path** (shared with `input-owner`): the B-3 door (the
/// statement re-rendered from the verifier's own inputs, byte for byte),
/// then every segment verified
fn check_run(f: &[(String, String)], art: &Path) -> Result<Checked, String> {
    let d = door(f, art)?;
    let mut blocks = ExportTokenBlocks::new(&d.p);
    let t = Instant::now();
    verify_classify_run_with(&d.st, &mut blocks, &d.tables, &d.segs, VerifierPolicy { min_whole_run_bits: d.min_bits })?;
    let verify_s = t.elapsed().as_secs_f64();
    if super::super::timing::enabled() {
        println!("PB-CLI verify | the run (verify_classify_run_with) | {verify_s:.3} s");
    }
    drop(blocks);
    Ok(Checked { st: d.st, p: d.p, label: d.label, verify_s, published: d.published })
}

/// **the B-3 door and the segment reads** (see [`DoorPassed`])
pub(super) fn door(f: &[(String, String)], art: &Path) -> Result<DoorPassed, String> {
    let export = PathBuf::from(need(f, "--export")?);
    refuse_prover_private_entries(&export)?;
    let art = art.to_path_buf();
    let min_bits: u32 = flag(f, "--min-bits").unwrap_or("95").parse().map_err(|_| "--min-bits: an integer")?;
    let label = label_of(f)?;
    let mut tp = Instant::now();
    let p = load_export_for(&export, f)?;
    cli_phase("verify", "load_export (the digest pass)", &mut tp);
    // D27: 93 bits only at the development rung; 95 at every other profile
    let floor = super::classify_tied::min_bits_floor(p.profile);
    if min_bits < floor {
        return Err(format!("--min-bits {min_bits} is below the floor {floor} of the run profile {} (D27: production >= 95; 93 only at the development rung)", p.profile));
    }
    let want = unhex32(need(f, "--expect-statement")?)?;
    if p.model.identity() != want {
        return Err(format!("the export's trained statement identity (classifier run profile) is {}, not the pinned one", hex(&p.model.identity())));
    }
    // R-C2: the verifier re-derives the margin row and the embedding digest
    // from the pinned tied tensor with the REGISTERED policy's ids and scale,
    // and BOS / the final norm from the export's token_io_parameters; any
    // table file that disagrees is refused (never trusted)
    let policy = policy_by_id(need(f, "--policy")?)?;
    let tables = super::classify_tied::load_tied_classifier_tables(&p, &export, Path::new(need(f, "--tables")?), &policy)?;
    cli_phase("verify", "tied classifier tables (re-derived from the pinned checkpoint)", &mut tp);
    // clear stale writing dirs after export, bits and identity checks
    clear_stale_writing_dirs(&art)?;
    let (st, segs, published) = door_statement(&p, &tables, &policy, label, &art, &mut tp)?;
    Ok(DoorPassed { st, p, tables, segs, label: label.to_string(), min_bits, published })
}

/// **[A24] the B-3 door's statement half and the segment reads**, `door`'s steps after the
/// export, the floor, the pinned identity, the policy and the tables: the found statement
/// (published, else the prover's unverified one), its policy and context, the statement
/// re-derived and re-rendered byte for byte, then every segment at its counted length.
/// Returns the statement, the segments and whether the verifier had published it. A resident
/// verifier (`classify_serve.rs`) calls it with the export and tables it loaded at startup.
fn door_statement(p: &ExportPublic, tables: &super::classify_tied::BoundClassifierTables, policy: &Policy, label: &str, art: &Path, tp: &mut Instant) -> Result<(ClassifyRunStatement, Vec<Vec<u8>>, bool), String> {
    let published_dir = art.join(run_sink::STATEMENT_DIR);
    let (sdir, writer) = if std::fs::symlink_metadata(&published_dir).is_ok() { (published_dir.clone(), Writer::Verifier) } else { (sibling(&art, ".unverified-statement"), Writer::Prover) };
    check_statement_dir(&sdir, &["statement.json"])?;
    let sbytes = read_regular_file_bounded(&sdir.join("statement.json"), MAX_STATEMENT_BYTES, false)?;
    let found = found_statement(&sbytes)?;
    if found.policy != policy.id {
        return Err(format!("the statement's policy is {:?}, not the one this verifier was given", found.policy));
    }
    let ctx = stack_context(&p.ex.variant, &p.layers, label)?;
    if found.context != ctx {
        return Err("the statement's context is not this export's and label's".into());
    }
    // D41: the chunk's range is re-derived from (N, index, the profile's plan);
    // round 14: n must be its length (a short item's one chunk is [0, N))
    let st = ClassifyRunStatement::new_chunk(RunShape::new(p.sh.clone(), p.layers.len(), p.profile)?, ctx, p.digests.clone(), &p.model, tables, policy, found.n, Tier::R1_MVP, found.root, found.verdict, found.chunk_total, found.chunk_index)?;
    // B-3: every field the verifier can derive is derived and compared, by
    // re-rendering the whole canonical statement (margin vector, yes / no,
    // c, template, tokenizer, model, final norm, rulings, parameters)
    if render(p, &st, label, writer)?.as_bytes() != sbytes.as_slice() {
        return Err(format!("{}: not byte for byte the canonical statement of this run under the verifier's own inputs (B-3: the margin vector, ids, threshold, template and model are re-derived, never taken from the statement)", sdir.join("statement.json").display()));
    }
    let lens = st.segment_lens()?;
    let paths = run_sink::segment_paths(art, lens.len())?;
    let mut segs = Vec::with_capacity(lens.len());
    for (path, n) in paths.iter().zip(lens.iter()) {
        segs.push(read_regular_file_bounded(path, *n as u64, st.fixed_segment_lengths())?);
    }
    cli_phase("verify", "statement door (re-render, byte compare) + segment reads", tp);
    Ok((st, segs, writer == Writer::Verifier))
}

/// `zk60_classify verify ...`
pub fn classify_verify_command(args: &[String]) -> i32 {
    let f = match flags(args, &["--export", "--tables", "--policy", "--artifact", "--expect-statement", "--label", "--min-bits"], &[w16r2::DEV_W16R2_SWITCH,w16r2::DEV_W16B6B_SWITCH,w16r2::DEV_W16B6B_V2_SWITCH,w16r2::DEV_W16B6J_SWITCH,w16r2::DEV_W16B6J_V2_SWITCH,w16r2::PROD_W16B6J_V2_SWITCH]) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("zk60_classify verify: {e}");
            return 2;
        }
    };
    match verify_inner(&f) {
        Ok(()) => 0,
        Err(e) => refused("classify-verify", &e),
    }
}

fn verify_inner(f: &[(String, String)]) -> Result<(), String> {
    let art = PathBuf::from(need(f, "--artifact")?);
    let c = check_run(f, &art)?;
    if !c.published {
        // publish the verifier's own statement (written aside, renamed in),
        // then retire the prover's unverified one
        let stmt = render(&c.p, &c.st, &c.label, Writer::Verifier)?;
        publish_statement_dir(&art, &[("statement.json", stmt.as_bytes())])?;
        let unverified = sibling(&art, ".unverified-statement");
        check_statement_dir(&unverified, &["statement.json"])?;
        std::fs::remove_dir_all(&unverified).map_err(|e| format!("{}: {e}", unverified.display()))?;
    }
    println!(
        "{{\"event\":\"classified\",\"verdict\":{},\"chunk\":{},\"chunks\":{},\"policy\":{},\"trained_statement_identity\":{},\"input_token_endpoint_root\":{},\"verify_seconds\":{:.3},\"whole_run_floor_bits\":{},\"published_by\":{}}}",
        js(verdict_text(c.st.verdict())),
        c.st.chunk().index,
        c.st.chunk().count,
        js(&c.st.cp.policy.id),
        js(&hex(&c.st.model_identity())),
        js(&hex(&c.st.in_root())),
        c.verify_s,
        c.st.whole_run().floor_bits,
        js(if c.published { "a statement that was already there (re-checked byte for byte)" } else { "this verifier" })
    );
    Ok(())
}

/// `zk60_classify input-owner ...`: the full check, then the decommitment
/// against the verified input root with the owner's own content
pub fn classify_input_owner_command(args: &[String]) -> i32 {
    if args.iter().any(|a| a == "--content") {
        eprintln!("zk60_classify input-owner: {CONTENT_ON_COMMAND_LINE}");
        return 2;
    }
    let f = match flags(args, &["--export", "--tables", "--policy", "--artifact", "--expect-statement", "--label", "--min-bits", "--decommitment", "--content-file"], &[w16r2::DEV_W16R2_SWITCH,w16r2::DEV_W16B6B_SWITCH,w16r2::DEV_W16B6B_V2_SWITCH,w16r2::DEV_W16B6J_SWITCH,w16r2::DEV_W16B6J_V2_SWITCH,w16r2::PROD_W16B6J_V2_SWITCH]) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("zk60_classify input-owner: {e}");
            return 2;
        }
    };
    let run = || -> Result<(), String> {
        let c = check_run(&f, Path::new(need(&f, "--artifact")?))?;
        let dec = Decommitment::from_bytes(&read_regular_file_bounded(Path::new(need(&f, "--decommitment")?), MAX_DECOMMITMENT_BYTES, false)?)?;
        // D41: the WHOLE content; the chunk's slice at the re-derived range
        let whole = content_of(&f)?;
        let ch = c.st.chunk();
        if whole.len() != ch.total {
            return Err(format!("the content holds {} ids; the verified statement's item holds {}", whole.len(), ch.total));
        }
        owner_check_input(&c.st, &dec, &whole[ch.a..ch.b])?;
        println!("{{\"event\":\"content-checked\",\"content_total\":{},\"chunk\":{},\"range\":[{}, {}],\"verdict\":{},\"checked_against\":\"the verified statement's input root, re-verified against every segment in this process\"}}", ch.total, ch.index, ch.a, ch.b, js(verdict_text(c.st.verdict())));
        Ok(())
    };
    match run() {
        Ok(()) => 0,
        Err(e) => refused("classify-input-owner", &e),
    }
}

/// `zk60_classify label ...`: **D41's label of one item for one category**
/// (§13.4): every chunk run verified in full (`verify`'s check path, the B-3
/// door included), then the OR of the chunk verdicts. FAIL-CLOSED: a run
/// that does not verify, a chunk index missing or repeated, or chunks naming
/// different public fields (policy, model, N, plan) give `flagged` (exit 1,
/// with the reason). **ROUND 15 (N-r14-1):** `--expect-total N`, the post's
/// own token count, is required and is checked against the chunk runs
/// ([`aggregate_label`]) before any label is printed.
pub fn classify_label_command(args: &[String]) -> i32 {
    let f = match flags(args, &["--export", "--tables", "--policy", "--runs", "--expect-statement", "--expect-total", "--label", "--min-bits"], &[w16r2::DEV_W16R2_SWITCH,w16r2::DEV_W16B6B_SWITCH,w16r2::DEV_W16B6B_V2_SWITCH,w16r2::DEV_W16B6J_SWITCH,w16r2::DEV_W16B6J_V2_SWITCH,w16r2::PROD_W16B6J_V2_SWITCH]) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("zk60_classify label: {e}");
            return 2;
        }
    };
    match label_inner(&f) {
        Ok(()) => 0,
        Err(e) => refused("classify-label", &e),
    }
}

/// **ROUND 15 (N-r14-1): `--expect-total`**, the post's own token count
/// (required; at least 1)
fn expect_total_of(f: &[(String, String)]) -> Result<usize, String> {
    let raw = flag(f, "--expect-total").ok_or("--expect-total N is required: N is the post's own token count from the policy's pinned tokenizer, counted by the caller (REVIEW_R14 N-r14-1: the proofs cannot tell how long the post is, so a proof set of only its first ids would otherwise label)")?;
    let n: usize = raw.parse().map_err(|_| format!("--expect-total: the post's token count, a positive integer, not {raw:?}"))?;
    if n == 0 {
        return Err("--expect-total 0: an empty content has no chunk and no label (n >= 1)".into());
    }
    Ok(n)
}

fn label_inner(f: &[(String, String)]) -> Result<(), String> {
    // the post's own count first: no run is read without it
    let expect_total = expect_total_of(f)?;
    let runs_str = need(f, "--runs")?;
    if runs_str.is_empty() {
        return Err("--runs: no chunk run".into());
    }
    let runs: Vec<PathBuf> = runs_str.split(',').map(|x| {
        if x.is_empty() {
            Err("--runs: empty item in comma-separated list".to_string())
        } else {
            Ok(PathBuf::from(x))
        }
    }).collect::<Result<Vec<_>, _>>()?;
    let mut seen: Vec<(ChunkRef, u8, String, Digest)> = Vec::with_capacity(runs.len());
    for r in &runs {
        let c = check_run(f, r).map_err(|e| format!("chunk run {}: {e}", r.display()))?;
        println!("{{\"event\":\"chunk-verified\",\"run\":{},\"chunk\":{},\"range\":[{}, {}],\"verdict\":{}}}", js(&r.display().to_string()), c.st.chunk().index, c.st.chunk().a, c.st.chunk().b, js(verdict_text(c.st.verdict())));
        seen.push((c.st.chunk(), c.st.verdict(), c.st.cp.policy.id.clone(), c.st.model_identity()));
    }
    let label = aggregate_label(&seen, expect_total)?;
    let first = seen[0].0;
    let flagged: Vec<String> = seen.iter().filter(|s| s.1 == 1).map(|s| format!("[{}, {}]", s.0.a, s.0.b)).collect();
    println!(
        "{{\"event\":\"label\",\"policy\":{},\"label\":{},\"chunks\":{},\"content_total\":{},\"expect_total\":{},\"chunk_size\":{},\"overlap\":{},\"flagged_ranges\":[{}],\"note\":\"the per-chunk verdicts are public: a flagged label shows which ranges triggered it (DESIGN v2.2 13.4); the chunks cover exactly [0, expect_total), the post's own count (round 15, N-r14-1)\"}}",
        js(&seen[0].2),
        js(verdict_text(label)),
        first.count,
        first.total,
        expect_total,
        first.size,
        first.overlap,
        flagged.join(", ")
    );
    Ok(())
}

/// **THE AGGREGATION RULE (§13.4)** over verified chunk runs: the same
/// policy, model, N and plan in every run; every index of the split exactly
/// once; then the OR. Any other set is refused (the caller fails closed).
///
/// **ROUND 15 (REVIEW_R14 N-r14-1): `expect_total` is the POST's own token
/// count** (the caller's, from the pinned tokenizer; never taken from the
/// runs). Refused unless every run's `content_total` is `expect_total`, each
/// run's range is exactly its index's range in the split of
/// `[0, expect_total)` under the runs' plan, and the ranges together cover
/// `[0, expect_total)` with no gap and nothing beyond it. A proof set of only
/// the first k < N ids of an N-id post (a short item of k ids, or a k-id
/// item's full chunks) names `content_total` = k and is refused.
pub(crate) fn aggregate_label(seen: &[(ChunkRef, u8, String, Digest)], expect_total: usize) -> Result<u8, String> {
    let (c0, _, pol, model) = seen.first().ok_or("label: no chunk run")?;
    for (c, _, p, m) in seen {
        if p != pol || m != model || (c.total, c.count, c.size, c.overlap) != (c0.total, c0.count, c0.size, c0.overlap) {
            return Err("label: the chunk runs name different policies, models, totals or plans; they are not one item's chunks".into());
        }
    }
    // N-r14-1: the item is the post; its length is the caller's count
    if c0.total != expect_total {
        return Err(format!(
            "label: the chunk runs cover a content of {} ids, but the post has {expect_total} (--expect-total): a proof set of another length (e.g. only the post's first {} ids) is not the post's label (N-r14-1; fail-closed: handled as flagged)",
            c0.total, c0.total
        ));
    }
    let split = chunk_ranges(expect_total, ChunkPlan { size: c0.size, overlap: c0.overlap }).map_err(|e| format!("label: {e}"))?;
    if c0.count != split.len() {
        return Err(format!("label: the chunk runs name {} chunks; the split of [0, {expect_total}) has {}", c0.count, split.len()));
    }
    for (c, _, _, _) in seen {
        let want = *split.get(c.index).ok_or_else(|| format!("label: chunk {} of a {}-chunk split", c.index, split.len()))?;
        if (c.a, c.b) != want {
            return Err(format!("label: chunk {} names the range [{}, {}); the split of [0, {expect_total}) gives [{}, {})", c.index, c.a, c.b, want.0, want.1));
        }
    }
    let mut have = vec![false; c0.count];
    for (c, _, _, _) in seen {
        if std::mem::replace(&mut have[c.index], true) {
            return Err(format!("label: chunk {} appears twice", c.index));
        }
    }
    if let Some(j) = have.iter().position(|h| !h) {
        return Err(format!("label: chunk {j} of {} has no accepted proof (fail-closed: handled as flagged)", c0.count));
    }
    // and the ranges together cover [0, expect_total) exactly (no gap, nothing beyond)
    let mut ranges: Vec<(usize, usize)> = seen.iter().map(|s| (s.0.a, s.0.b)).collect();
    ranges.sort_unstable();
    let mut end = 0usize;
    for (a, b) in ranges {
        if a > end || b <= a || b > expect_total {
            return Err(format!("label: the chunk ranges leave [{end}, {a}) of [0, {expect_total}) uncovered or reach beyond it"));
        }
        end = end.max(b);
    }
    if end != expect_total {
        return Err(format!("label: the chunk ranges cover [0, {end}) of [0, {expect_total})"));
    }
    Ok(u8::from(seen.iter().any(|s| s.1 == 1)))
}

/// Check the same trained parameter line the prover and CPU door both render,
/// without producing a proof or reading a prover-supplied statement.
#[cfg(test)]
#[test]
#[ignore = "requires the registered Shieldstral guest export and original tied tensor"]
fn joint_trained_guest_renders_approved_52_token_parameters() -> Result<(), String> {
    use sha2::{Digest as _, Sha256};

    let export = PathBuf::from(std::env::var_os("ZK60_JOINT_TEST_GUEST_EXPORT")
        .ok_or("missing ZK60_JOINT_TEST_GUEST_EXPORT")?);
    refuse_prover_private_entries(&export)?;
    let flags = vec![(w16r2::DEV_W16B6J_SWITCH.to_owned(), "1".to_owned())];
    let p = load_export_for(&export, &flags)?;
    let policy = policy_by_id("shieldstral-1.0-3b-moderate-sexual/1")?;
    let tables = super::classify_tied::load_tied_classifier_tables(&p, &export, &export.join("token_io"), &policy)?;
    let ctx = stack_context(&p.ex.variant, &p.layers, "joint 52-token parameter fixture")?;
    let st = ClassifyRunStatement::new_chunk(
        RunShape::new(p.sh.clone(), p.layers.len(), p.profile)?, ctx, p.digests.clone(),
        &p.model, &tables, &policy, 52, Tier::R1_MVP, [7; 32], 0, 52, 0,
    )?;
    assert_eq!(p.profile, super::super::run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV);
    assert_eq!(st.whole_run().floor_bits, 97);
    assert_eq!(st.whole_run().openings, 60);
    let line = st.parameter_line()?;
    assert_eq!(line.len(), 2469);
    assert_eq!(format!("{:x}", Sha256::digest(line.as_bytes())),
        "286eaf560d5a88add0a06ae68f20bc952dff95e60ae733e44aa9cdb8c7ea72a9");
    Ok(())
}

/// **[D113]** on the registered Shieldstral guest export: the production switch loads the same
/// blocks (the same digests, the same V3 shape) as the dev v2 switch under its own run profile and
/// trained identity, and the statement a verifier renders differs from dev v2's only in the
/// profile string, the trained identity, the classifier profile digest over the profile string,
/// the parameter line's profile string and the scope.
#[cfg(test)]
#[test]
#[ignore = "requires the registered Shieldstral guest export and original tied tensor"]
fn d113_jv2_production_guest_renders_jv2s_statement_with_its_own_label() -> Result<(), String> {
    let export = PathBuf::from(std::env::var_os("ZK60_JOINT_TEST_GUEST_EXPORT")
        .ok_or("missing ZK60_JOINT_TEST_GUEST_EXPORT")?);
    refuse_prover_private_entries(&export)?;
    let (prod, dev) = (super::super::run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_PROD_JV2, super::super::run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV_V2);
    let pp = load_export_for(&export, &[(w16r2::PROD_W16B6J_V2_SWITCH.to_owned(), String::new())])?;
    let pd = load_export_for(&export, &[(w16r2::DEV_W16B6J_V2_SWITCH.to_owned(), String::new())])?;
    assert_eq!((pp.profile, pd.profile), (prod, dev));
    assert_eq!(pp.sh, pd.sh);
    assert_eq!(pp.layers, pd.layers);
    assert_eq!(pp.digests, pd.digests);
    assert_ne!(pp.model.identity(), pd.model.identity());
    let policy = policy_by_id("shieldstral-1.0-3b-moderate-sexual/1")?;
    let label = CLASSIFY_LABELS[0];
    let build = |p: &ExportPublic| -> Result<(ClassifyRunStatement, super::classify_tied::BoundClassifierTables), String> {
        let tables = super::classify_tied::load_tied_classifier_tables(p, &export, &export.join("token_io"), &policy)?;
        let ctx = stack_context(&p.ex.variant, &p.layers, label)?;
        let st = ClassifyRunStatement::new_chunk(
            RunShape::new(p.sh.clone(), p.layers.len(), p.profile)?, ctx, p.digests.clone(),
            &p.model, &tables, &policy, 55, Tier::R1_MVP, [7; 32], 0, 55, 0,
        )?;
        Ok((st, tables))
    };
    let ((sp, _), (sd, _)) = (build(&pp)?, build(&pd)?);
    assert!(sp.is_joint() && sd.is_joint());
    assert_eq!(sp.shape_bytes(), sd.shape_bytes());
    assert_eq!(sp.chunk().bytes(), sd.chunk().bytes());
    assert_eq!(sp.whole_run(), sd.whole_run());
    assert_eq!(sp.stage_lines()?, sd.stage_lines()?);
    assert_eq!(sp.public_statement(), sd.public_statement());
    assert_eq!(sp.parameter_line()?, sd.parameter_line()?.replacen(dev, prod, 1));
    assert_ne!(sp.transcript()?.state(), sd.transcript()?.state());
    let (rp, rd) = (render(&pp, &sp, label, Writer::Verifier)?, render(&pd, &sd, label, Writer::Verifier)?);
    let (lp, ld): (Vec<&str>, Vec<&str>) = (rp.lines().collect(), rd.lines().collect());
    assert_eq!(lp.len(), ld.len());
    let mut differ = Vec::new();
    for (a, b) in lp.iter().zip(ld.iter()) {
        if a != b {
            let key = a.trim_start().split('"').nth(1).unwrap_or("").to_string();
            differ.push(key);
        }
    }
    assert_eq!(differ, ["scope", "run_profile", "trained_statement_identity", "classifier_profile_digest", "parameter_line"]);
    assert!(rp.contains(&js(w16r2::JV2_PROD_SCOPE)));
    Ok(())
}
