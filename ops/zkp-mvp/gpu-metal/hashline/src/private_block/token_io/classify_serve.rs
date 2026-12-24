//! **[A24] THE RESIDENT CLASSIFIER SERVERS** (lane A24, 2026-11-07, the media app's speed lane;
//! `results/zk60_a24_app_20261107/README.md`): `zk60_classify serve` and
//! `zk60_classify check-serve`, the classifier's counterparts of `stack-serve` (A22/A23, D70).
//!
//! `prove` and `verify` each load the export (the digest pass: every layer loaded and its
//! arrays hashed, about 28 s for Shieldstral-3B on the M3 Ultra) and re-derive the tied tables
//! from the pinned checkpoint, then stream every block from disk once more (twice for `prove`).
//! A server does that ONCE and keeps the public model resident; each request then runs the
//! unchanged command path.
//!
//! * **`serve`** (the prover): startup = the digest pass with every block KEPT
//!   (`ExportPublic::load_keeping`; each kept object's digest re-computed and compared with the
//!   pass's record), the tied tables derived once and checked against every admitted policy
//!   (`--policies`, as `prove-batch` checks its three). Each request line names one `prove`'s
//!   private inputs; the request runs `prove_with_public` — `prove`'s own function, every
//!   refusal in its order with its string, its own two fresh OS draws, seal, transcript, run
//!   directory, unverified statement and owner file — over the resident blocks (the sealing
//!   pass and the run read the kept objects; the run's stage checks still re-hash each block
//!   against the statement, CS-6) and, within `--witness-cache-gib`, the sealing pass's own
//!   witnesses (each reused only at the stage shape and input plane it was built from). The
//!   receipt, statement and owner file are `prove`'s format; `verify` accepts them unchanged.
//! * **`check-serve`** (the verifier, its own process): startup = `verify`'s admission checks
//!   (no prover-private entry in the export, the D27 floor, the pinned trained statement
//!   identity) and the same resident load. Each request is ONE category of ONE post: every
//!   chunk run through `verify`'s B-3 door (`door_statement`: the statement re-derived and
//!   re-rendered byte for byte) and verified in full over the resident blocks (the verifier's
//!   CS-6 re-hashes every block it binds, as always), its statement published as `verify`
//!   publishes it, then `input-owner`'s check of the decommitment against the verified input
//!   root, then `label`'s aggregation rule over the chunks with the post's own count. It
//!   emits the same `classified`, `content-checked`, `chunk-verified` and `label` events as
//!   the three commands. Each chunk is verified ONCE in this process, where the three
//!   commands verify it three times in three processes.
//!
//! **Lanes.** `--lanes N` requests run at once, each on its own rayon pool of
//! `--lane-threads T` threads (A11's lesson: concurrent provers must not share one pool),
//! sharing the process's one Metal context as D55's forks do. Requests start in line order;
//! result lines come out as requests finish, one `served` line each, with the request's
//! `id`. A request's event lines go to its own `log` file (owner-only, created new) when the
//! line names one, else into its `served` line.
//!
//! **ONE DATA OWNER PER PROCESS (D73 (5)).** A request's latency shows how long other
//! requests held the machine, so all requests of one server must come from one data owner
//! (in the media app, the platform operator, who holds every post's private opening). The
//! server does not check this; the operator must keep to it. **What a receipt attests** is
//! D73 (3)'s cached-record binding: the model the process loaded and checked at startup.
//! **Fresh randomness per request**: every draw is made inside the request's own
//! `prove_with_public`, as in `prove`. A refused request creates nothing (`prove`'s `Claimed`
//! removes what it made) and the stream carries on. Its detail goes to the owner's private
//! refusal log only (D65(2)); its external line is the constant refusal.
//!
//! **[A25] `--dev-w16r2-public-content-only`** (both servers): the resident model loaded under
//! the UNREGISTERED W16R2 development classifier profile (`classify_w16r2.rs`; the same blocks
//! proved at W16R2, its own trained statement identity), for PUBLIC development content only.
//! Each request then runs the same `prove_with_public` / verifier path under that profile.
//!
//! **Scope.** No receipt byte, statement byte or protocol step changes: these servers are a
//! process form of the existing commands. NOT a privacy acceptance: D58 accepted the named
//! r16b CPU binary only; this binary and its GPU/server execution are not covered (pending).
//! Nothing here is production (D63).

use super::*;
use super::super::run::KeptResidentBlocks;
use super::super::super::run::fork::KeptBlock;
use std::io::Write as _;

#[path = "classify_serve_prepared.rs"]
mod prepared;
pub use prepared::classify_serve_prepared_command;
#[cfg(test)]
pub(crate) use prepared::serve_prepared_for_tests;

/// a request line's longest form (an argument error beyond it)
const MAX_REQUEST_LINE: usize = 64 * 1024;
const SERVE_FLAGS: [&str; 7] = ["--export", "--tables", "--label", "--policies", "--lanes", "--lane-threads", "--witness-cache-gib"];
const CHECK_FLAGS: [&str; 8] = ["--export", "--tables", "--label", "--policies", "--expect-statement", "--min-bits", "--lanes", "--lane-threads"];

/// the public model a server holds for its life: the digest pass, its blocks (each the object
/// whose digest the pass recorded) and the tied tables. Nothing changes it after startup.
pub(super) struct ResidentClassifier {
    pub export: PathBuf,
    pub tables_dir: PathBuf,
    pub label: String,
    pub p: ExportPublic,
    /// [A26] each block as a `run::fork::KeptBlock`: placed where it lives for the server's
    /// life, with the digest and the CS-1 / CS-4 pass at its own stage shape made on that very
    /// object at startup. Shared by `&` only. The verifier server never reads the records.
    blocks: Vec<std::sync::Arc<KeptBlock>>,
    pub bound: super::super::classify_tied::BoundClassifierTables,
    pub policies: Vec<String>,
    pub startup_s: f64,
}

fn policies_of(f: &[(String, String)]) -> Result<Vec<String>, String> {
    let raw = need(f, "--policies")?;
    let list: Vec<String> = raw.split(',').filter(|x| !x.is_empty()).map(str::to_string).collect();
    if list.is_empty() {
        return Err("--policies: no policy".into());
    }
    for (i, a) in list.iter().enumerate() {
        if list[..i].contains(a) {
            return Err(format!("--policies: {a} is named twice"));
        }
        policy_by_id(a)?;
    }
    Ok(list)
}

fn uint_flag(f: &[(String, String)], k: &str, default: usize, lo: usize, hi: usize) -> Result<usize, String> {
    let v: usize = match flag(f, k) {
        Some(s) => s.parse().map_err(|_| format!("{k}: a whole number"))?,
        None => default,
    };
    if v < lo || v > hi {
        return Err(format!("{k} {v} is outside {lo}..={hi}"));
    }
    Ok(v)
}

impl ResidentClassifier {
    /// the resident blocks, read-only: nothing outside this type can add, replace or mutate one.
    pub(super) fn blocks(&self) -> &[std::sync::Arc<KeptBlock>] {
        &self.blocks
    }

    /// **The startup**: the digest pass keeping every block, each kept object's digest checked
    /// against the pass's record, the tied tables derived once and bound to every admitted
    /// policy. A failure refuses the start.
    pub(super) fn start(f: &[(String, String)]) -> Result<ResidentClassifier, String> {
        let t0 = Instant::now();
        let export = PathBuf::from(need(f, "--export")?);
        let tables_dir = PathBuf::from(need(f, "--tables")?);
        let label = label_of(f)?.to_string();
        let policies = policies_of(f)?;
        // [A25] the W16R2 development classifier profile behind its switch (the same blocks,
        // proved at the export seed's W16R2 twin); without it, exactly as before
        let (p, loaded) = if super::w16r2::wants_joint_v2_prod(f) {
            super::w16r2::load_export_joint_v2_prod_keeping(&export, true)?
        } else if super::w16r2::wants_w16r2(f) {
            super::w16r2::load_export_w16r2(&export, true)?
        } else {
            ExportPublic::load_keeping(&export, classify_run_profile_of, true)?
        };
        if loaded.len() != p.layers.len() {
            return Err("classify server: the digest pass kept a different number of blocks".into());
        }
        // [A26] each kept object moved where it will live (`KeptBlock::new`: its digest computed
        // there, and its CS-1 / CS-4 check run there at its layer's own stage shape), then the
        // digest compared with the pass's record as before
        let mut blocks = Vec::with_capacity(loaded.len());
        for (k, b) in loaded.into_iter().enumerate() {
            let stage = p.model.layers.get(k).and_then(|r| r.shape_at(&p.sh).ok());
            let kb = KeptBlock::new(b, stage.as_slice());
            if kb.digest() != p.digests[k] {
                return Err(format!("classify server: kept block {k} is not the block the digest pass recorded (ruling CS-6)"));
            }
            blocks.push(kb);
        }
        let first = policy_by_id(&policies[0])?;
        let bound = super::super::classify_tied::load_tied_classifier_tables(&p, &export, &tables_dir, &first)?;
        for id in &policies {
            bound.check_for(&p.sh, p.profile, &p.model, &policy_by_id(id)?)?;
        }
        Ok(ResidentClassifier { export, tables_dir, label, p, blocks, bound, policies, startup_s: t0.elapsed().as_secs_f64() })
    }

    fn admitted(&self, policy: &str) -> Result<Policy, String> {
        if !self.policies.iter().any(|p| p == policy) {
            return Err(format!("the policy {policy:?} is not one this server admits ({:?})", self.policies));
        }
        let pol = policy_by_id(policy)?;
        self.bound.check_for(&self.p.sh, self.p.profile, &self.p.model, &pol)?;
        Ok(pol)
    }

    fn start_line(&self, command: &str, lanes: usize, threads: usize, extra: &str) -> String {
        // [A25] a W16R2 development server says so in its start line (an R13 server's line is
        // byte for byte what it was)
        let dev = if super::w16r2::is_dev(self.p.profile) { ",\"development_profile\":\"W16R2 (unregistered; PUBLIC development content only; not for real content: A10 awaits Victor's ruling)\"" } else { "" };
        let extra = format!("{dev}{extra}");
        format!(
            "{{\"event\":\"serve-start\",\"command\":{},\"gpu\":{},\"hl_gpu\":{},\"variant\":{},\"run_profile\":{},\"blocks\":{},\"trained_statement_identity\":{},\"policies\":[{}],\"lanes\":{lanes},\"lane_threads\":{threads},\"startup_seconds\":{:.3}{extra},\"scope\":\"a process form of the existing commands: no receipt or statement byte changes; NOT a privacy acceptance (D58 covers the named r16b CPU binary only); not production (D63); one data owner per process (D73)\"}}",
            js(command),
            js(&crate::gpu::label()),
            js(&std::env::var("HL_GPU").unwrap_or_else(|_| "unset".into())),
            js(&self.p.ex.variant),
            js(self.p.profile),
            self.blocks().len(),
            js(&hex(&self.p.model.identity())),
            self.policies.iter().map(|p| js(p)).collect::<Vec<_>>().join(","),
            self.startup_s
        )
    }
}

/// a request line: a JSON object with exactly the fields of `keys` (`optional` may be absent)
fn request_object(line: &str, keys: &[&str], optional: &[&str]) -> Result<J, String> {
    if line.len() > MAX_REQUEST_LINE {
        return Err(format!("the request line is longer than {MAX_REQUEST_LINE} bytes"));
    }
    let j = parse_json(line.as_bytes()).map_err(|e| format!("the request line is not JSON: {e}"))?;
    checked_request(j, keys, optional)
}

fn checked_request(j: J, keys: &[&str], optional: &[&str]) -> Result<J, String> {
    let kv = j.obj().map_err(|_| "the request line is not a JSON object".to_string())?;
    for (k, _) in kv {
        if !keys.contains(&k.as_str()) && !optional.contains(&k.as_str()) {
            return Err(format!("the request line has an unknown field {}", js(k)));
        }
    }
    for k in keys {
        j.get(k).map_err(|e| format!("{k}: {e}"))?;
    }
    Ok(j)
}

fn abs_path(j: &J, k: &str) -> Result<PathBuf, String> {
    let s = j.get(k).and_then(J::str).map_err(|e| format!("{k}: {e}"))?;
    let p = PathBuf::from(s);
    if !p.is_absolute() || s.contains('\0') {
        return Err(format!("{k}: an absolute path is required (never standard input: it carries the requests)"));
    }
    Ok(p)
}

fn id_of(j: &J) -> Result<Option<String>, String> {
    match j.opt("id") {
        None => Ok(None),
        Some(v) => {
            let s = v.str().map_err(|e| format!("id: {e}"))?;
            if s.len() > 256 {
                return Err("id is longer than 256 bytes".into());
            }
            Ok(Some(s.to_string()))
        }
    }
}

/// a request's event lines into its own new owner-only file
fn write_log(path: &Path, lines: &[String]) -> Result<(), String> {
    let mut body = String::new();
    for l in lines {
        body.push_str(l);
        body.push('\n');
    }
    write_private(path, body.as_bytes())
}

/// **The stream** (both servers): a reader takes the lines (blank lines skipped) in order;
/// `lanes` lane threads each take the next line and run `serve` on their own rayon pool; the
/// calling thread prints each result line as it arrives. This entry is the check server's: a panic
/// in `serve` is NOT caught here, in any build, and no line is made up for a request whose check
/// did not finish. In the release profile (`panic = "abort"` in `Cargo.toml`) a panic ends the
/// process at once. In a build that unwinds (tests, debug) it unwinds its lane's thread, the other
/// lanes go on, and the panic comes out of this function at the end of the stream; if every lane
/// is lost and more lines arrive than the request queue (capacity `lanes`) has room for, the
/// reader blocks on that queue.
fn serve_lines<F>(lanes: usize, threads: usize, lines: impl Iterator<Item = String> + Send, serve: F, emit: &mut dyn FnMut(&str)) -> Result<(usize, usize), String>
where
    F: Fn(usize, &str, f64, usize) -> (bool, String) + Sync,
{
    serve_lines_core(lanes, threads, 0, 1, false, lines, serve, emit)
}

/// **[A28] `HL_A28_STAGGER_MS`** (the prover server only; default 0, as before): no two requests start
/// less than this many milliseconds apart. The three categories of a post arrive together and start
/// on three lanes at once; they then run in lockstep, their host work and their command buffers at
/// the same moments. The stagger offsets them once (it persists while the lanes' requests take equal
/// time), so one lane's device work can fall in another's host work. Only when a request starts
/// changes: each request still runs `prove`'s own function, its own fresh draws and refusals.
fn a28_stagger() -> std::time::Duration {
    static MS: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    std::time::Duration::from_millis(*MS.get_or_init(|| std::env::var("HL_A28_STAGGER_MS").ok().and_then(|v| v.parse::<u64>().ok()).unwrap_or(0).min(10_000)))
}

/// **[A28] `HL_A28_SEAL_AHEAD`** (the prover server only; default OFF: one request per lane at a
/// time, as before; `1` turns it on): each lane takes a second request while its first one runs. Each of the lane's
/// two request threads has its own rayon pool of `--lane-threads` threads; the second request's
/// sealing pass (the activations read, every block's witness built and checked: about a fifth of a
/// request in the A28 profile) runs beside the first request's run, and its run waits at the lane's
/// run gate (`SharedProve::run_gate`) until the first request has finished, so at most `--lanes`
/// runs go at once (A22 overlapped `stack-serve`'s sealing with the last request's proof the same
/// way). Each request is still `prove_with_public` from its first step to its last on one thread:
/// its own fresh draws, refusals in their order, run directory and files. Only when its run starts
/// changes. A lane then holds up to two requests' sealing-pass witnesses at once. The reader sends
/// each request to the least loaded lane (an idle lane first, then the lane whose request in flight
/// began first; never a third to a lane): the A28 candidate without it let a lane's second thread
/// take a post's second category while other lanes sat idle (`results/zk60_a28_app_20261107`, m1b1).
///
/// **Why it is off by default** (the same README, measured on the 8-post stream at six lanes of five
/// threads, A B B A against A27): +1.3% (17.02 -> 17.25 proved tok/s) for about 60 GiB more memory
/// at the guarded job's peak (two requests' sealing-pass witnesses a lane) and about 11 CPU-seconds
/// more per proof. The sealing pass also uses the device (the witness products), and the stream
/// already runs near the device's bound. Both modes are tested (`classify_serve_tests.rs`, `a28_`).
pub(super) fn a28_seal_ahead_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("HL_A28_SEAL_AHEAD").map(|v| v == "1").unwrap_or(false))
}

/// [`serve_lines`] with a minimum interval between request starts (`stagger_ms`, 0: none) and
/// `per_lane` request threads per lane (1, or 2 with [`a28_seal_ahead_on`]); `serve` gets the lane
/// (the prover server's entry: in a build that unwinds, a panic in `serve` is caught and answered
/// with one fixed `internal-error` line, and the lane goes on to its next request. NOT in the
/// release profile: `Cargo.toml` sets `panic = "abort"` there, `catch_unwind` catches nothing, and
/// a panic ends the server process at once, as it did before this guard. Until the release
/// profile unwinds, the guard acts in test and debug builds only.)
fn serve_lines_with<F>(lanes: usize, threads: usize, stagger_ms: u64, per_lane: usize, lines: impl Iterator<Item = String> + Send, serve: F, emit: &mut dyn FnMut(&str)) -> Result<(usize, usize), String>
where
    F: Fn(usize, &str, f64, usize) -> (bool, String) + Sync,
{
    serve_lines_core(lanes, threads, stagger_ms, per_lane, true, lines, serve, emit)
}

/// The loop behind both entries. `catch_panics` is set by the prover server only
/// ([`serve_lines_with`]): a panic in `serve` becomes the fixed `internal-error` line. Unset (the
/// check server, [`serve_lines`]), `serve` is called with no guard, exactly as before: the check
/// server's own lines carry `command`, `id` and, on a refusal, the fail-closed line of D45(4); the
/// fixed line carries none of them, so the check server never emits it. Under `panic = "abort"`
/// (the release profile) the flag makes no difference: either way a panic ends the process.
#[allow(clippy::too_many_arguments)]
fn serve_lines_core<F>(lanes: usize, threads: usize, stagger_ms: u64, per_lane: usize, catch_panics: bool, lines: impl Iterator<Item = String> + Send, serve: F, emit: &mut dyn FnMut(&str)) -> Result<(usize, usize), String>
where
    F: Fn(usize, &str, f64, usize) -> (bool, String) + Sync,
{
    let per_lane = per_lane.clamp(1, 2);
    let pools: Vec<(usize, rayon::ThreadPool)> = (0..lanes * per_lane)
        .map(|j| {
            let (i, slot) = (j / per_lane, j % per_lane);
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .thread_name(move |t| if slot == 0 { format!("a24-lane{i}-{t}") } else { format!("a28-lane{i}b-{t}") })
                .build()
                .map(|p| (i, p))
                .map_err(|e| format!("lane pool: {e}"))
        })
        .collect::<Result<_, _>>()?;
    let stagger = std::time::Duration::from_millis(stagger_ms);
    let next_start: std::sync::Mutex<Option<Instant>> = std::sync::Mutex::new(None);
    let t0 = Instant::now();
    // (line number, line, read at, [A28] the dispatch instant counted against its lane)
    type Req = (usize, String, f64, Option<Instant>);
    let (req_tx, req_rx) = std::sync::mpsc::sync_channel::<Req>(lanes);
    let req_rx = std::sync::Mutex::new(req_rx);
    // [A28] with two request threads a lane: one queue a lane, filled by the reader with each request
    // sent to the least loaded lane (no request in flight first; then the lane whose request in flight
    // began first, so its run ends soonest), never more than two a lane
    let (lane_tx, lane_rx): (Vec<std::sync::mpsc::Sender<Req>>, Vec<std::sync::Mutex<std::sync::mpsc::Receiver<Req>>>) = if per_lane > 1 {
        (0..lanes)
            .map(|_| {
                let (tx, rx) = std::sync::mpsc::channel::<Req>();
                (tx, std::sync::Mutex::new(rx))
            })
            .unzip()
    } else {
        (Vec::new(), Vec::new())
    };
    let load: std::sync::Mutex<Vec<Vec<Instant>>> = std::sync::Mutex::new(vec![Vec::new(); lanes]);
    let freed = std::sync::Condvar::new();
    let (out_tx, out_rx) = std::sync::mpsc::channel::<(bool, String)>();
    let (mut n, mut ok) = (0usize, 0usize);
    std::thread::scope(|s| {
        let (load_r, freed_r) = (&load, &freed);
        s.spawn(move || {
            let mut q = 0usize;
            for line in lines {
                if line.trim().is_empty() {
                    continue;
                }
                let t_read = t0.elapsed().as_secs_f64();
                let sent = if lane_tx.is_empty() {
                    req_tx.send((q, line, t_read, None)).is_ok()
                } else {
                    let (lane, at) = {
                        let mut g = load_r.lock().unwrap_or_else(|e| e.into_inner());
                        loop {
                            let pick = (0..g.len()).filter(|&i| g[i].len() < per_lane).min_by_key(|&i| (g[i].len(), g[i].iter().min().copied(), i));
                            if let Some(i) = pick {
                                let at = Instant::now();
                                g[i].push(at);
                                break (i, at);
                            }
                            g = freed_r.wait(g).unwrap_or_else(|e| e.into_inner());
                        }
                    };
                    lane_tx[lane].send((q, line, t_read, Some(at))).is_ok()
                };
                if !sent {
                    break;
                }
                q += 1;
            }
        });
        struct DispatchGuard<'a> {
            load: &'a std::sync::Mutex<Vec<Vec<Instant>>>,
            freed: &'a std::sync::Condvar,
            lane: usize,
            at: Option<Instant>,
        }
        impl Drop for DispatchGuard<'_> {
            fn drop(&mut self) {
                if let Some(at) = self.at.take() {
                    // [A28] this request no longer counts against its lane
                    let mut g = self.load.lock().unwrap_or_else(|e| e.into_inner());
                    if let Some(k) = g[self.lane].iter().position(|t| *t == at) {
                        g[self.lane].remove(k);
                    }
                    self.freed.notify_all();
                }
            }
        }
        for (i, pool) in pools.iter().map(|(i, p)| (*i, p)) {
            let (out_tx, req_rx, serve, next_start, lane_rx, load_r, freed_r) = (out_tx.clone(), &req_rx, &serve, &next_start, &lane_rx, &load, &freed);
            s.spawn(move || loop {
                let next = match lane_rx.get(i) {
                    Some(rx) => rx.lock().unwrap_or_else(|e| e.into_inner()).recv(),
                    None => req_rx.lock().unwrap_or_else(|e| e.into_inner()).recv(),
                };
                let Ok((q, line, t_read, dispatched)) = next else { break };
                let dispatch_guard = DispatchGuard { load: load_r, freed: freed_r, lane: i, at: dispatched };
                if !stagger.is_zero() {
                    // [A28] this request's start: no earlier than the last start plus the stagger
                    let wait = {
                        let mut g = next_start.lock().unwrap_or_else(|e| e.into_inner());
                        let now = Instant::now();
                        let at = g.map_or(now, |t| t.max(now));
                        *g = Some(at + stagger);
                        at.saturating_duration_since(now)
                    };
                    if !wait.is_zero() {
                        std::thread::sleep(wait);
                    }
                }
                let queued = t0.elapsed().as_secs_f64() - t_read;
                let req_t0 = Instant::now();
                let (good, l) = if !catch_panics {
                    // the check server: no guard, the call as it was before the guard existed
                    pool.install(|| serve(q, &line, queued, i))
                } else {
                    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| pool.install(|| serve(q, &line, queued, i)))) {
                        Ok(res) => res,
                        Err(_panic) => {
                            // K-2 / D65(2): never downcast, format, or echo the panic payload or input
                            // line; emit only public framing fields with a fixed constant error reason.
                            let secs = req_t0.elapsed().as_secs_f64();
                            (
                                false,
                                format!(
                                    "{{\"event\":\"served\",\"request\":{q},\"status\":\"internal-error\",\"error\":\"internal-error\",\"lane\":{i},\"queued_seconds\":{queued:.3},\"seconds\":{secs:.3}}}"
                                ),
                            )
                        }
                    }
                };
                drop(dispatch_guard);
                if out_tx.send((good, l)).is_err() {
                    break;
                }
            });
        }
        drop(out_tx);
        for (good, line) in out_rx {
            n += 1;
            ok += usize::from(good);
            emit(&line);
        }
    });
    Ok((n, ok))
}

fn end_line(command: &str, n: usize, ok: usize, seconds: f64) -> String {
    format!("{{\"event\":\"serve-end\",\"command\":{},\"requests\":{n},\"accepted\":{ok},\"other\":{},\"seconds\":{seconds:.3}}}", js(command), n - ok)
}

fn stdin_lines() -> impl Iterator<Item = String> + Send {
    use std::io::BufRead;
    std::io::BufReader::new(std::io::stdin()).lines().map_while(Result::ok)
}

fn emit_stdout(l: &str) {
    let mut o = std::io::stdout().lock();
    let _ = writeln!(o, "{l}");
    let _ = o.flush();
}

// ------------------------------------------------------------------ the prover server

/// **`zk60_classify serve --export DIR --tables DIR --policies ID,... [--label L] [--lanes N]
/// [--lane-threads T] [--witness-cache-gib G]`**: one request per stdin line,
/// `{"id": TEXT, "content_file": FILE, "policy": ID, "chunk": J, "seq_dir": DIR, "out": DIR,
/// "owner_dir": DIR, "log": FILE}` (`id` and `log` optional; every path absolute), each
/// exactly a `prove --content-file FILE --policy ID --chunk J --seq-dir DIR --out DIR
/// --owner-dir DIR`. Exit 0 at the end of stdin; 1 if the startup is refused; 2 for bad
/// arguments.
pub fn classify_serve_command(args: &[String]) -> i32 {
    if args.iter().any(|a| a == "--content") {
        eprintln!("zk60_classify serve: {CONTENT_ON_COMMAND_LINE}");
        return 2;
    }
    let f = match flags(args, &SERVE_FLAGS, &[super::w16r2::DEV_W16R2_SWITCH]) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("zk60_classify serve: {e}");
            return 2;
        }
    };
    match serve_inner(&f, stdin_lines(), &mut |l: &str| emit_stdout(l)) {
        Ok(_) => 0,
        Err(e) => crate::private_block::trained_block::refusal::refuse("classify-serve", &e),
    }
}

/// the prover server's settings
struct ProveCfg {
    lanes: usize,
    threads: usize,
    witness_budget: u64,
}

fn prove_cfg_of(f: &[(String, String)]) -> Result<ProveCfg, String> {
    let cores = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8);
    let lanes = uint_flag(f, "--lanes", 3, 1, 8)?;
    let threads = uint_flag(f, "--lane-threads", (cores / lanes).max(1), 1, 256)?;
    let gib: f64 = match flag(f, "--witness-cache-gib") {
        Some(v) => v.parse().map_err(|_| "--witness-cache-gib is not a number")?,
        None => 0.0,
    };
    if !(0.0..=64.0).contains(&gib) {
        return Err("--witness-cache-gib is outside 0..=64".into());
    }
    Ok(ProveCfg { lanes, threads, witness_budget: (gib * (1u64 << 30) as f64) as u64 })
}

/// one prove request, as `prove`'s flags
struct ProveRequest {
    id: Option<String>,
    flags: Vec<(String, String)>,
    log: Option<PathBuf>,
}

fn prove_request_of(srv: &ResidentClassifier, line: &str) -> Result<ProveRequest, String> {
    let j = request_object(line, &["content_file", "policy", "chunk", "seq_dir", "out", "owner_dir"], &["id", "log"])?;
    let policy = j.get("policy").and_then(J::str).map_err(|e| format!("policy: {e}"))?.to_string();
    let chunk = usize::try_from(j.get("chunk").and_then(J::i64).map_err(|e| format!("chunk: {e}"))?).map_err(|_| "chunk: a chunk index (0, 1, ...)".to_string())?;
    let log = match j.opt("log") {
        None => None,
        Some(_) => Some(abs_path(&j, "log")?),
    };
    let s = |p: PathBuf| p.display().to_string();
    let flags: Vec<(String, String)> = vec![
        ("--export".into(), s(srv.export.clone())),
        ("--tables".into(), s(srv.tables_dir.clone())),
        ("--label".into(), srv.label.clone()),
        ("--policy".into(), policy),
        ("--content-file".into(), s(abs_path(&j, "content_file")?)),
        ("--chunk".into(), chunk.to_string()),
        ("--seq-dir".into(), s(abs_path(&j, "seq_dir")?)),
        ("--out".into(), s(abs_path(&j, "out")?)),
        ("--owner-dir".into(), s(abs_path(&j, "owner_dir")?)),
    ];
    Ok(ProveRequest { id: id_of(&j)?, flags, log })
}

/// **ONE prove request** on the calling thread: the admitted policy, the content (the CLI's
/// own reader: a 0600 regular file), then `prove_with_public` over the resident model; the
/// request's event lines captured
fn prove_one(srv: &ResidentClassifier, cfg: &ProveCfg, req: &ProveRequest, run_gate: Option<&std::sync::Mutex<()>>) -> (Result<(), String>, Vec<String>) {
    with_captured_events(|| -> Result<(), String> {
        srv.admitted(need(&req.flags, "--policy")?)?;
        let whole = content_of(&req.flags)?;
        prove_with_public(&req.flags, Some(SharedProve { p: &srv.p, bound: &srv.bound, whole: &whole, claim: None, blocks: Some(srv.blocks()), witness_budget: cfg.witness_budget, run_gate }))
    })
}

/// the result line of one request (`lines`: its events, when it names no log file)
fn served_line(command: &str, q: usize, id: Option<&str>, status: &str, lane: usize, queued: f64, seconds: f64, log: Option<&Path>, lines: &[String], extra: &str) -> String {
    let events = match log {
        Some(p) => format!("\"log\":{}", js(&p.display().to_string())),
        None => format!("\"events\":[{}]", lines.iter().map(|l| js(l)).collect::<Vec<_>>().join(",")),
    };
    format!(
        "{{\"event\":\"served\",\"command\":{},\"request\":{q},\"id\":{},\"status\":{},\"lane\":{lane},\"queued_seconds\":{queued:.3},\"seconds\":{seconds:.3}{extra},{events}}}",
        js(command),
        id.map_or_else(|| "null".to_string(), js),
        js(status)
    )
}

fn serve_inner(f: &[(String, String)], lines: impl Iterator<Item = String> + Send, emit: &mut dyn FnMut(&str)) -> Result<(usize, usize), String> {
    serve_inner_with(f, lines, emit, a28_seal_ahead_on())
}

/// [`serve_inner`] with the seal-ahead mode given (`ahead`: [`a28_seal_ahead_on`] in the server; the
/// tests run both)
fn serve_inner_with(f: &[(String, String)], lines: impl Iterator<Item = String> + Send, emit: &mut dyn FnMut(&str), ahead: bool) -> Result<(usize, usize), String> {
    let cfg = prove_cfg_of(f)?;
    let srv = ResidentClassifier::start(f)?;
    // Under `HL_CLASSIFY_HOST_FAST=1`, populate the cached table BLAKE3 digests once at
    // prover-server startup so even the first request pays zero table-hashing latency.
    if classify_host_fast_on() {
        let _ = srv.bound.emb_digest();
        let _ = srv.bound.w_digest();
    }
    emit(&srv.start_line("classify-serve", cfg.lanes, cfg.threads, &format!(",\"witness_cache_bytes\":{},\"seal_ahead\":{}", cfg.witness_budget, ahead)));
    let t = Instant::now();
    // [A28] seal ahead: two request threads a lane, one run at a time per lane (its gate)
    let gates: Vec<std::sync::Mutex<()>> = (0..cfg.lanes).map(|_| std::sync::Mutex::new(())).collect();
    let (n, ok) = serve_lines_with(
        cfg.lanes,
        cfg.threads,
        a28_stagger().as_millis() as u64,
        if ahead { 2 } else { 1 },
        lines,
        |q, line, queued, lane| {
            let t0 = Instant::now();
            let req = match prove_request_of(&srv, line) {
                Ok(r) => r,
                Err(e) => {
                    let l = format!("{{\"event\":\"served\",\"command\":\"classify-serve\",\"request\":{q},\"status\":\"bad-request\",\"error\":{}}}", js(&e));
                    return (false, l);
                }
            };
            let (r, mut events) = prove_one(&srv, &cfg, &req, if ahead { gates.get(lane) } else { None });
            let status = match &r {
                Ok(()) => "proved",
                Err(e) => {
                    // D65(2): one constant external refusal; the detail to the owner's private log
                    if let Some(dir) = crate::private_block::trained_block::refusal::private_log_dir() {
                        let _ = crate::private_block::trained_block::refusal::log_private_at(&dir, "classify-serve", e);
                    }
                    events.push(crate::private_block::trained_block::refusal::external_event("classify-prove"));
                    "refused"
                }
            };
            let logged = match &req.log {
                Some(p) => match write_log(p, &events) {
                    Ok(()) => Some(p.as_path()),
                    Err(_) => None,
                },
                None => None,
            };
            (r.is_ok(), served_line("classify-serve", q, req.id.as_deref(), status, lane, queued, t0.elapsed().as_secs_f64(), logged, &events, ""))
        },
        emit,
    )?;
    emit(&end_line("classify-serve", n, ok, t.elapsed().as_secs_f64()));
    Ok((n, ok))
}

// ------------------------------------------------------------------ the verifier server

/// **`zk60_classify check-serve --export DIR --tables DIR --policies ID,... --expect-statement
/// HEX [--label L] [--min-bits N] [--lanes N] [--lane-threads T]`**: one request per stdin line,
/// `{"id": TEXT, "policy": ID, "expect_total": N, "content_file": FILE, "chunks": [{"artifact":
/// DIR, "decommitment": FILE}, ...], "log": FILE}` (`id` and `log` optional): ONE category of
/// ONE post, `verify` + `input-owner` for every chunk and then `label --expect-total N`, each
/// chunk verified once. Exit 0 at the end of stdin; 1 if the startup is refused; 2 for bad
/// arguments.
pub fn classify_check_serve_command(args: &[String]) -> i32 {
    if args.iter().any(|a| a == "--content") {
        eprintln!("zk60_classify check-serve: {CONTENT_ON_COMMAND_LINE}");
        return 2;
    }
    let f = match flags(args, &CHECK_FLAGS, &[super::w16r2::DEV_W16R2_SWITCH]) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("zk60_classify check-serve: {e}");
            return 2;
        }
    };
    match check_serve_inner(&f, stdin_lines(), &mut |l: &str| emit_stdout(l)) {
        Ok(_) => 0,
        Err(e) => refused("classify-check-serve", &e),
    }
}

/// the verifier server: the resident model under `verify`'s admission checks
struct CheckServer {
    res: ResidentClassifier,
    min_bits: u32,
    /// the run directories requests of this server are checking now: a second request on a
    /// run in this set is refused (two lanes must never publish one statement at once)
    busy: std::sync::Mutex<std::collections::HashSet<PathBuf>>,
}

/// a request's hold on its run directories, released on every path
struct Busy<'a> {
    set: &'a std::sync::Mutex<std::collections::HashSet<PathBuf>>,
    held: Vec<PathBuf>,
}

impl<'a> Busy<'a> {
    fn take(set: &'a std::sync::Mutex<std::collections::HashSet<PathBuf>>, runs: &[PathBuf]) -> Result<Busy<'a>, String> {
        let mut g = set.lock().unwrap_or_else(|e| e.into_inner());
        let mut seen = std::collections::HashSet::new();
        for r in runs {
            if g.contains(r) || !seen.insert(r.clone()) {
                return Err(format!("{}: this run directory is named twice or is being checked by another request of this server", r.display()));
            }
        }
        g.extend(runs.iter().cloned());
        Ok(Busy { set, held: runs.to_vec() })
    }
}

impl Drop for Busy<'_> {
    fn drop(&mut self) {
        let mut g = self.set.lock().unwrap_or_else(|e| e.into_inner());
        for r in &self.held {
            g.remove(r);
        }
    }
}

fn check_server_start(f: &[(String, String)]) -> Result<CheckServer, String> {
    let export = PathBuf::from(need(f, "--export")?);
    refuse_prover_private_entries(&export)?;
    let min_bits: u32 = flag(f, "--min-bits").unwrap_or("95").parse().map_err(|_| "--min-bits: an integer")?;
    label_of(f)?;
    let want = unhex32(need(f, "--expect-statement")?)?;
    let res = ResidentClassifier::start(f)?;
    // D27: 93 bits only at the development rung; 95 at every other profile
    let floor = super::super::classify_tied::min_bits_floor(res.p.profile);
    if min_bits < floor {
        return Err(format!("--min-bits {min_bits} is below the floor {floor} of the run profile {} (D27: production >= 95; 93 only at the development rung)", res.p.profile));
    }
    if res.p.model.identity() != want {
        return Err(format!("the export's trained statement identity (classifier run profile) is {}, not the pinned one", hex(&res.p.model.identity())));
    }
    Ok(CheckServer { res, min_bits, busy: std::sync::Mutex::new(std::collections::HashSet::new()) })
}

struct CheckRequest {
    id: Option<String>,
    policy: String,
    expect_total: usize,
    content_file: PathBuf,
    chunks: Vec<(PathBuf, PathBuf)>,
    log: Option<PathBuf>,
    /// `label` (default true): end with `label`'s aggregation over the chunks; `false`: the
    /// chunks' `verify` + `input-owner` only (one chunk of a multi-chunk category, or a recheck)
    label: bool,
}

fn check_request_of(line: &str) -> Result<CheckRequest, String> {
    let j = request_object(line, &["policy", "expect_total", "content_file", "chunks"], &["id", "log", "label"])?;
    let label = match j.opt("label") {
        None => true,
        Some(J::Bool(b)) => *b,
        Some(_) => return Err("label: true or false".into()),
    };
    let policy = j.get("policy").and_then(J::str).map_err(|e| format!("policy: {e}"))?.to_string();
    let expect_total = usize::try_from(j.get("expect_total").and_then(J::i64).map_err(|e| format!("expect_total: {e}"))?).map_err(|_| "expect_total: the post's token count".to_string())?;
    if expect_total == 0 {
        return Err("expect_total 0: an empty content has no chunk and no label (n >= 1)".into());
    }
    let arr = j.get("chunks").and_then(J::arr).map_err(|e| format!("chunks: {e}"))?;
    if arr.is_empty() || arr.len() > 64 {
        return Err("chunks: one to 64 chunk runs".into());
    }
    let mut chunks = Vec::with_capacity(arr.len());
    for c in arr {
        let kv = c.obj().map_err(|_| "chunks: each entry is an object".to_string())?;
        if kv.len() != 2 {
            return Err("chunks: each entry has exactly artifact and decommitment".into());
        }
        chunks.push((abs_path(c, "artifact")?, abs_path(c, "decommitment")?));
    }
    let log = match j.opt("log") {
        None => None,
        Some(_) => Some(abs_path(&j, "log")?),
    };
    Ok(CheckRequest { id: id_of(&j)?, policy, expect_total, content_file: abs_path(&j, "content_file")?, chunks, log, label })
}

/// **ONE category of ONE post**: for every chunk run, `verify`'s check (the B-3 door, every
/// segment verified over the resident blocks) and its statement published as `verify` does,
/// then `input-owner`'s check; then `label`'s rule with the post's own count. Each event
/// line is the command's own text.
fn check_one(srv: &CheckServer, req: &CheckRequest) -> Result<f64, String> {
    let r = &srv.res;
    let policy = r.admitted(&req.policy)?;
    let runs: Vec<PathBuf> = req.chunks.iter().map(|(a, _)| a.clone()).collect();
    let _busy = Busy::take(&srv.busy, &runs)?;
    let content_flag = [("--content-file".to_string(), req.content_file.display().to_string())];
    let whole = content_of(&content_flag)?;
    let mut seen: Vec<(ChunkRef, u8, String, Digest)> = Vec::with_capacity(req.chunks.len());
    let mut verify_total = 0.0;
    for (art, decommitment) in &req.chunks {
        // a killed verifier's writing directory (verify's first step)
        clear_stale_writing_dirs(art)?;
        let mut tp = Instant::now();
        let (st, segs, published) = door_statement(&r.p, &r.bound, &policy, &r.label, art, &mut tp)?;
        let t = Instant::now();
        verify_classify_run_with(&st, &mut KeptResidentBlocks(r.blocks()), &r.bound, &segs, VerifierPolicy { min_whole_run_bits: srv.min_bits }).map_err(|e| format!("chunk run {}: {e}", art.display()))?;
        let verify_s = t.elapsed().as_secs_f64();
        verify_total += verify_s;
        drop(segs);
        if !published {
            // publish the verifier's own statement (written aside, renamed in), then retire
            // the prover's unverified one (verify's steps)
            let stmt = render(&r.p, &st, &r.label, Writer::Verifier)?;
            publish_statement_dir(art, &[("statement.json", stmt.as_bytes())])?;
            let unverified = sibling(art, ".unverified-statement");
            check_statement_dir(&unverified, &["statement.json"])?;
            std::fs::remove_dir_all(&unverified).map_err(|e| format!("{}: {e}", unverified.display()))?;
        }
        event(format!(
            "{{\"event\":\"classified\",\"verdict\":{},\"chunk\":{},\"chunks\":{},\"policy\":{},\"trained_statement_identity\":{},\"input_token_endpoint_root\":{},\"verify_seconds\":{:.3},\"whole_run_floor_bits\":{},\"published_by\":{}}}",
            js(verdict_text(st.verdict())),
            st.chunk().index,
            st.chunk().count,
            js(&st.cp.policy.id),
            js(&hex(&st.model_identity())),
            js(&hex(&st.in_root())),
            verify_s,
            st.whole_run().floor_bits,
            js(if published { "a statement that was already there (re-checked byte for byte)" } else { "this verifier" })
        ));
        // input-owner: the decommitment against the verified input root, the owner's content
        let dec = Decommitment::from_bytes(&read_regular_file_bounded(decommitment, MAX_DECOMMITMENT_BYTES, false)?)?;
        let ch = st.chunk();
        if whole.len() != ch.total {
            return Err(format!("the content holds {} ids; the verified statement's item holds {}", whole.len(), ch.total));
        }
        owner_check_input(&st, &dec, &whole[ch.a..ch.b])?;
        event(format!("{{\"event\":\"content-checked\",\"content_total\":{},\"chunk\":{},\"range\":[{}, {}],\"verdict\":{},\"checked_against\":\"the verified statement's input root, re-verified against every segment in this process\"}}", ch.total, ch.index, ch.a, ch.b, js(verdict_text(st.verdict()))));
        event(format!("{{\"event\":\"chunk-verified\",\"run\":{},\"chunk\":{},\"range\":[{}, {}],\"verdict\":{}}}", js(&art.display().to_string()), ch.index, ch.a, ch.b, js(verdict_text(st.verdict()))));
        seen.push((ch, st.verdict(), st.cp.policy.id.clone(), st.model_identity()));
    }
    if !req.label {
        // verify + input-owner only; still the post's own count for every chunk
        if let Some(c) = seen.iter().find(|s| s.0.total != req.expect_total) {
            return Err(format!("chunk {} covers a content of {} ids, but the post has {} (expect_total)", c.0.index, c.0.total, req.expect_total));
        }
        return Ok(verify_total);
    }
    let label = aggregate_label(&seen, req.expect_total)?;
    let first = seen[0].0;
    let flagged: Vec<String> = seen.iter().filter(|s| s.1 == 1).map(|s| format!("[{}, {}]", s.0.a, s.0.b)).collect();
    event(format!(
        "{{\"event\":\"label\",\"policy\":{},\"label\":{},\"chunks\":{},\"content_total\":{},\"expect_total\":{},\"chunk_size\":{},\"overlap\":{},\"flagged_ranges\":[{}],\"note\":\"the per-chunk verdicts are public: a flagged label shows which ranges triggered it (DESIGN v2.2 13.4); the chunks cover exactly [0, expect_total), the post's own count (round 15, N-r14-1)\"}}",
        js(&seen[0].2),
        js(verdict_text(label)),
        first.count,
        first.total,
        req.expect_total,
        first.size,
        first.overlap,
        flagged.join(", ")
    ));
    Ok(verify_total)
}

fn check_serve_inner(f: &[(String, String)], lines: impl Iterator<Item = String> + Send, emit: &mut dyn FnMut(&str)) -> Result<(usize, usize), String> {
    let cores = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8);
    let lanes = uint_flag(f, "--lanes", 2, 1, 8)?;
    let threads = uint_flag(f, "--lane-threads", (cores / lanes).max(1), 1, 256)?;
    let srv = check_server_start(f)?;
    emit(&srv.res.start_line("classify-check-serve", lanes, threads, &format!(",\"min_bits\":{}", srv.min_bits)));
    let t = Instant::now();
    let (n, ok) = serve_lines(
        lanes,
        threads,
        lines,
        |q, line, queued, lane| {
            let t0 = Instant::now();
            let req = match check_request_of(line) {
                Ok(r) => r,
                Err(e) => {
                    let l = format!("{{\"event\":\"served\",\"command\":\"classify-check-serve\",\"request\":{q},\"status\":\"bad-request\",\"error\":{}}}", js(&e));
                    return (false, l);
                }
            };
            let (r, mut events) = with_captured_events(|| check_one(&srv, &req));
            let (status, extra) = match &r {
                Ok(v) => ("checked", format!(",\"verify_seconds\":{v:.3}")),
                Err(e) => {
                    // verify's refusal: the reason, then the fail-closed line (D45(4))
                    events.push(format!("{{\"event\":\"refused\",\"command\":\"classify-check-serve\",\"error\":{}}}", js(e)));
                    events.push(FAIL_CLOSED_LINE.to_string());
                    ("refused", String::new())
                }
            };
            let logged = match &req.log {
                Some(p) => match write_log(p, &events) {
                    Ok(()) => Some(p.as_path()),
                    Err(_) => None,
                },
                None => None,
            };
            (r.is_ok(), served_line("classify-check-serve", q, req.id.as_deref(), status, lane, queued, t0.elapsed().as_secs_f64(), logged, &events, &extra))
        },
        emit,
    )?;
    emit(&end_line("classify-check-serve", n, ok, t.elapsed().as_secs_f64()));
    Ok((n, ok))
}

/// TEST BUILDS ONLY: the prover server in process over `lines` (every line it emits)
#[cfg(test)]
pub(crate) fn serve_for_tests(args: &[String], lines: Vec<String>) -> Result<Vec<String>, String> {
    let f = flags(args, &SERVE_FLAGS, &[super::w16r2::DEV_W16R2_SWITCH])?;
    let mut out = Vec::new();
    serve_inner(&f, lines.into_iter(), &mut |l: &str| out.push(l.to_string()))?;
    Ok(out)
}

/// TEST BUILDS ONLY: [`serve_for_tests`] with the seal-ahead mode given ([A28]: both modes are tested
/// whatever `HL_A28_SEAL_AHEAD` says in the test process)
#[cfg(test)]
pub(crate) fn serve_for_tests_ahead(args: &[String], lines: Vec<String>, ahead: bool) -> Result<Vec<String>, String> {
    let f = flags(args, &SERVE_FLAGS, &[super::w16r2::DEV_W16R2_SWITCH])?;
    let mut out = Vec::new();
    serve_inner_with(&f, lines.into_iter(), &mut |l: &str| out.push(l.to_string()), ahead)?;
    Ok(out)
}

/// TEST BUILDS ONLY: the verifier server in process over `lines` (every line it emits)
#[cfg(test)]
pub(crate) fn check_serve_for_tests(args: &[String], lines: Vec<String>) -> Result<Vec<String>, String> {
    let f = flags(args, &CHECK_FLAGS, &[super::w16r2::DEV_W16R2_SWITCH])?;
    let mut out = Vec::new();
    check_serve_inner(&f, lines.into_iter(), &mut |l: &str| out.push(l.to_string()))?;
    Ok(out)
}

// [A24] the servers' tests (test code only)
#[cfg(test)]
#[path = "classify_serve_tests.rs"]
mod tests;
