//! One owner process prepares a population before proving any piece.
//!
//! This mode reads one JSON object per line and processes requests in order.
//! Paths are absolute. The max piece count is set at process startup.
//!
//! - `{"op":"begin","pieces":N}` reserves slots and returns a fresh epoch.
//! - `{"op":"prepare","epoch":E,"policy":P,"content_file":FILE}` prepares a
//!   whole record. The reply gives its first slot and piece count.
//! - `{"op":"finish","epoch":E}` publishes a root for every slot, then
//!   `ready`. The entire sequence through `ready` is the publication.
//! - `{"op":"prove","epoch":E,"slot":I,"content_file":FILE,"seq_dir":DIR,"out":DIR}`
//!   uses slot I. Its content must equal the record passed to prepare. Once
//!   taken, a slot is consumed even if the proof fails.
//!
//! Preparation requests are serialized. Prove requests can complete out of
//! order across the configured lanes, with the slot echoed in each response.
//!
//! One epoch is supported per process. A lost process cannot serve an old
//! epoch. The caller retains the original request and observes that failure.
//! Owners and decommitments are never written by this mode.

use super::*;
use std::io::{BufRead, Read, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use zkp_core::rng::ZkRng;

const COMMAND: &str = "classify-serve-prepared";
const PREPARED_FLAGS: [&str; 8] = [
    "--export",
    "--tables",
    "--label",
    "--policies",
    "--max-prepared-pieces",
    "--lanes",
    "--lane-threads",
    "--witness-cache-gib",
];

struct Entry {
    whole: Arc<[u64]>,
    policy: Arc<str>,
    chunk: usize,
    count: usize,
    owner: CommittedZk,
}

enum Phase {
    Idle,
    Collecting(usize),
    Ready,
    Failed,
}

struct Epoch {
    id: String,
    phase: Phase,
    entries: Vec<Option<Entry>>,
}

impl Epoch {
    fn new() -> Result<Self, String> {
        let mut rng = ZkRng::from_os(b"hashline/classify-prepared-epoch/v1")
            .map_err(|_| "epoch entropy unavailable")?;
        let mut nonce = [0; 32];
        for word in nonce.chunks_exact_mut(8) {
            word.copy_from_slice(&rng.next_u64().to_le_bytes());
        }
        Ok(Self {
            id: hex(&nonce),
            phase: Phase::Idle,
            entries: Vec::new(),
        })
    }

    fn begin(&mut self, pieces: usize, max_pieces: usize) -> Result<(), &'static str> {
        if !matches!(self.phase, Phase::Idle) {
            return Err("epoch-already-started");
        }
        if pieces == 0 || pieces > max_pieces || self.entries.try_reserve_exact(pieces).is_err() {
            self.invalidate();
            return Err("capacity-refused");
        }
        self.phase = Phase::Collecting(pieces);
        Ok(())
    }

    fn invalidate(&mut self) {
        self.entries = Vec::new();
        self.phase = Phase::Failed;
    }

    fn check(&self, id: &str) -> Result<(), &'static str> {
        if self.id != id || matches!(self.phase, Phase::Idle) {
            return Err("stale-epoch");
        }
        if matches!(self.phase, Phase::Failed) {
            return Err("epoch-failed");
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), &'static str> {
        let Phase::Collecting(pieces) = self.phase else {
            return Err("not-collecting");
        };
        if self.entries.len() != pieces {
            self.invalidate();
            return Err("incomplete-epoch");
        }
        self.phase = Phase::Ready;
        Ok(())
    }

    fn take(&mut self, slot: usize, supplied: &[u64]) -> Result<Entry, &'static str> {
        if !matches!(self.phase, Phase::Ready) {
            return Err("epoch-not-ready");
        }
        let entry = self.entries.get_mut(slot).ok_or("unknown-slot")?;
        let Some(expected) = entry else {
            return Err("slot-consumed");
        };
        if supplied != expected.whole.as_ref() {
            return Err("input-changed");
        }
        Ok(entry
            .take()
            .expect("the entry was present and belongs to this request"))
    }
}

fn size_field(j: &J, field: &str) -> Result<usize, String> {
    usize::try_from(j.get(field)?.i64()?).map_err(|_| format!("{field} must be nonnegative"))
}

fn prepare_record(
    srv: &ResidentClassifier,
    epoch: &mut Epoch,
    j: &J,
    remaining: usize,
) -> Result<usize, &'static str> {
    let policy_id = j
        .get("policy")
        .and_then(J::str)
        .map_err(|_| "bad-request")?;
    let file = abs_path(j, "content_file").map_err(|_| "bad-request")?;
    let policy = srv.admitted(policy_id).map_err(|_| "prepare-refused")?;
    let whole: Arc<[u64]> = content_of(&[("--content-file".into(), file.display().to_string())])
        .map_err(|_| "prepare-refused")?
        .into();
    let plan = chunk_plan(&srv.p.sh, &policy, srv.p.profile).map_err(|_| "prepare-refused")?;
    let ranges = chunk_ranges(whole.len(), plan).map_err(|_| "prepare-refused")?;
    if ranges.len() > remaining {
        return Err("capacity-refused");
    }

    let policy_id: Arc<str> = policy_id.into();
    let sh = &srv.p.sh;
    let context = stack_context(&srv.p.ex.variant, &srv.p.layers, &srv.label)
        .map_err(|_| "prepare-refused")?;
    let tag = sh.hash_tag();
    let count = ranges.len();
    for (chunk, (start, end)) in ranges.into_iter().enumerate() {
        let profile =
            ClassifierProfile::new_bound_fast(sh, &srv.bound, &policy, end - start, Tier::R1_MVP)
                .map_err(|_| "prepare-refused")?;
        let tokens = profile
            .tokens_of(&whole[start..end])
            .map_err(|_| "prepare-refused")?;
        super::super::super::stage_in_c::validate_input_tokens(&profile, &tokens)
            .map_err(|_| "prepare-refused")?;
        let spec = input_endpoint_spec(sh, context, &profile).map_err(|_| "prepare-refused")?;
        let (_, owner) = seal_input(&spec, &input_plane(&profile, &tokens), &tag)
            .map_err(|_| "prepare-refused")?;
        epoch.entries.push(Some(Entry {
            whole: Arc::clone(&whole),
            policy: Arc::clone(&policy_id),
            chunk,
            count,
            owner,
        }));
    }
    Ok(count)
}

fn publish_roots<W: Write>(epoch: &Epoch, out: &mut W) -> std::io::Result<()> {
    for (slot, entry) in epoch.entries.iter().enumerate() {
        let entry = entry.as_ref().expect("a complete epoch has every owner");
        let root = entry.owner.commitment().root;
        writeln!(
            out,
            "{{\"event\":\"root\",\"epoch\":{},\"slot\":{slot},\"piece_index\":{},\"piece_count\":{},\"text_tokens\":{},\"root\":{}}}",
            js(&epoch.id), entry.chunk, entry.count, entry.whole.len(), js(&hex(&root)),
        )?;
    }
    writeln!(
        out,
        "{{\"event\":\"ready\",\"epoch\":{},\"pieces\":{}}}",
        js(&epoch.id),
        epoch.entries.len()
    )
}

struct ProofJob {
    epoch: String,
    slot: usize,
    entry: Entry,
    seq_dir: PathBuf,
    out: PathBuf,
}

impl ProofJob {
    fn take(epoch: &mut Epoch, slot: usize, j: &J) -> Result<Self, &'static str> {
        if !matches!(epoch.phase, Phase::Ready) {
            return Err("epoch-not-ready");
        }
        let file = abs_path(j, "content_file").map_err(|_| "bad-request")?;
        let seq_dir = abs_path(j, "seq_dir").map_err(|_| "bad-request")?;
        let out = abs_path(j, "out").map_err(|_| "bad-request")?;
        let supplied = content_of(&[("--content-file".into(), file.display().to_string())])
            .map_err(|_| "input-refused")?;
        let entry = epoch.take(slot, &supplied)?;
        Ok(Self {
            epoch: epoch.id.clone(),
            slot,
            entry,
            seq_dir,
            out,
        })
    }

    fn prove(self, srv: &ResidentClassifier, cfg: &ProveCfg) -> String {
        let Self {
            epoch,
            slot,
            entry,
            seq_dir,
            out,
        } = self;
        let Entry {
            whole,
            policy,
            chunk,
            owner,
            ..
        } = entry;
        let root = owner.commitment().root;
        let flags = [
            ("--export".into(), srv.export.display().to_string()),
            ("--label".into(), srv.label.clone()),
            ("--policy".into(), policy.to_string()),
            ("--chunk".into(), chunk.to_string()),
            ("--seq-dir".into(), seq_dir.display().to_string()),
            ("--out".into(), out.display().to_string()),
        ];
        let proof = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            with_captured_events(|| {
                prove_with_input(
                    &flags,
                    Some(SharedProve {
                        p: &srv.p,
                        bound: &srv.bound,
                        whole: &whole,
                        claim: None,
                        blocks: Some(srv.blocks()),
                        witness_budget: cfg.witness_budget,
                        run_gate: None,
                    }),
                    Some(owner),
                )
            })
            .0
        }));
        match proof {
            Ok(Ok(())) => format!(
                "{{\"event\":\"proved\",\"epoch\":{},\"slot\":{slot},\"root\":{}}}",
                js(&epoch),
                js(&hex(&root))
            ),
            Ok(Err(_)) => refusal("proof-refused", Some(slot)),
            Err(_) => refusal("internal-error", Some(slot)),
        }
    }
}

fn refusal(status: &str, slot: Option<usize>) -> String {
    let slot = slot.map_or_else(|| "null".into(), |slot| slot.to_string());
    format!(
        "{{\"event\":\"refused\",\"status\":{},\"slot\":{slot}}}",
        js(status)
    )
}

fn write_line<W: Write>(output: &Mutex<W>, line: &str) -> std::io::Result<()> {
    let mut output = output
        .lock()
        .map_err(|_| std::io::Error::other("owner output lock failed"))?;
    writeln!(output, "{line}")?;
    output.flush()
}

fn parse_request(line: &str) -> Result<(String, J), String> {
    let parsed = parse_json(line.as_bytes())?;
    let op = parsed.get("op")?.str()?.to_owned();
    let keys: &[&str] = match op.as_str() {
        "begin" => &["op", "pieces"],
        "prepare" => &["op", "epoch", "policy", "content_file"],
        "finish" => &["op", "epoch"],
        "prove" => &["op", "epoch", "slot", "content_file", "seq_dir", "out"],
        _ => return Err("unknown operation".into()),
    };
    checked_request(parsed, keys, &[]).map(|j| (op, j))
}

fn step<W: Write>(
    srv: &ResidentClassifier,
    epoch: &mut Epoch,
    max_pieces: usize,
    op: &str,
    j: &J,
    output: &Mutex<W>,
    jobs: &mpsc::SyncSender<ProofJob>,
) -> std::io::Result<Result<(), &'static str>> {
    if op == "begin" {
        let Ok(pieces) = size_field(j, "pieces") else {
            return Ok(Err("bad-request"));
        };
        if let Err(status) = epoch.begin(pieces, max_pieces) {
            return Ok(Err(status));
        }
        return write_line(
            output,
            &format!(
                "{{\"event\":\"begun\",\"epoch\":{},\"pieces\":{pieces}}}",
                js(&epoch.id)
            ),
        )
        .map(Ok);
    }
    let id = j.get("epoch").and_then(J::str).map_err(|_| "bad-request");
    if let Err(status) = id.and_then(|id| epoch.check(id)) {
        return Ok(Err(status));
    }

    match op {
        "prepare" => {
            let Phase::Collecting(pieces) = epoch.phase else {
                return Ok(Err("not-collecting"));
            };
            let first = epoch.entries.len();
            match prepare_record(srv, epoch, j, pieces - first) {
                Ok(count) => write_line(output, &format!("{{\"event\":\"prepared\",\"epoch\":{},\"first_slot\":{first},\"pieces\":{count}}}", js(&epoch.id))).map(Ok),
                Err(error) => {
                    epoch.invalidate();
                    Ok(Err(error))
                }
            }
        }
        "finish" => {
            if let Err(status) = epoch.finish() {
                return Ok(Err(status));
            }
            let mut output = output
                .lock()
                .map_err(|_| std::io::Error::other("owner output lock failed"))?;
            publish_roots(epoch, &mut *output)?;
            output.flush().map(Ok)
        }
        "prove" => {
            let Ok(slot) = size_field(j, "slot") else {
                return Ok(Err("bad-request"));
            };
            let job = match ProofJob::take(epoch, slot, j) {
                Ok(job) => job,
                Err(status) => return Ok(Err(status)),
            };
            jobs.send(job)
                .map_err(|_| std::io::Error::other("proof lanes closed"))
                .map(Ok)
        }
        _ => unreachable!("parse_request checked the operation"),
    }
}

fn read_commands<R: BufRead, W: Write>(
    srv: &ResidentClassifier,
    max_pieces: usize,
    mut input: R,
    output: &Mutex<W>,
    jobs: &mpsc::SyncSender<ProofJob>,
    epoch: &mut Epoch,
    output_failed: &AtomicBool,
) -> std::io::Result<bool> {
    let mut raw = Vec::new();
    loop {
        if output_failed.load(Ordering::Relaxed) {
            return Err(std::io::Error::other("owner output closed"));
        }
        raw.clear();
        let n = input
            .by_ref()
            .take((MAX_REQUEST_LINE + 1) as u64)
            .read_until(b'\n', &mut raw)?;
        if n == 0 {
            return Ok(!matches!(epoch.phase, Phase::Collecting(_) | Phase::Failed));
        }
        if n > MAX_REQUEST_LINE {
            write_line(output, &refusal("request-too-long", None))?;
            return Ok(false);
        }
        let request = std::str::from_utf8(&raw)
            .map_err(|_| "bad-request")
            .and_then(|line| parse_request(line).map_err(|_| "bad-request"));
        match request {
            Ok((op, j)) => {
                if let Err(status) = step(srv, epoch, max_pieces, &op, &j, output, jobs)? {
                    let slot = (op == "prove")
                        .then(|| size_field(&j, "slot").ok())
                        .flatten();
                    write_line(output, &refusal(status, slot))?;
                }
            }
            Err(status) => {
                if matches!(epoch.phase, Phase::Collecting(_)) {
                    epoch.invalidate();
                }
                write_line(output, &refusal(status, None))?;
            }
        }
    }
}

fn run<R: BufRead, W: Write + Send>(
    srv: &ResidentClassifier,
    cfg: &ProveCfg,
    max_pieces: usize,
    input: R,
    output: W,
    mut epoch: Epoch,
) -> std::io::Result<bool> {
    let pools = (0..cfg.lanes)
        .map(|lane| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(cfg.threads)
                .thread_name(move |worker| format!("prepared-lane{lane}-{worker}"))
                .build()
                .map_err(std::io::Error::other)
        })
        .collect::<std::io::Result<Vec<_>>>()?;
    let output = Mutex::new(output);
    let (requests, jobs) = mpsc::sync_channel::<ProofJob>(cfg.lanes);
    let jobs = Mutex::new(jobs);

    write_line(&output, &format!("{{\"event\":\"serve-start\",\"command\":{},\"max_prepared_pieces\":{max_pieces},\"lanes\":{}}}", js(COMMAND), cfg.lanes))?;
    let output_failed = AtomicBool::new(false);
    let completed = std::thread::scope(|scope| {
        let workers = pools
            .iter()
            .map(|pool| {
                let (jobs, output, output_failed) = (&jobs, &output, &output_failed);
                scope.spawn(move || -> std::io::Result<()> {
                    loop {
                        let next = jobs
                            .lock()
                            .map_err(|_| std::io::Error::other("proof queue lock failed"))?
                            .recv();
                        let Ok(job) = next else { return Ok(()) };
                        if output_failed.load(Ordering::Relaxed) {
                            continue;
                        }
                        let line = pool.install(|| job.prove(srv, cfg));
                        if write_line(output, &line).is_err() {
                            // Keep draining so the bounded queue cannot strand the reader.
                            output_failed.store(true, Ordering::Relaxed);
                        }
                    }
                })
            })
            .collect::<Vec<_>>();
        let complete = read_commands(
            srv,
            max_pieces,
            input,
            &output,
            &requests,
            &mut epoch,
            &output_failed,
        );
        drop(requests);
        for worker in workers {
            worker
                .join()
                .map_err(|_| std::io::Error::other("proof lane failed"))??;
        }
        complete
    })?;
    if output_failed.load(Ordering::Relaxed) {
        return Err(std::io::Error::other("owner output closed"));
    }
    write_line(
        &output,
        &format!(
            "{{\"event\":\"epoch-closed\",\"epoch\":{},\"incomplete\":{}}}",
            js(&epoch.id),
            !completed
        ),
    )?;
    Ok(completed)
}

pub fn classify_serve_prepared_command(args: &[String]) -> i32 {
    let args = match flags(
        args,
        &PREPARED_FLAGS,
        &[super::super::w16r2::PROD_W16B6J_V2_SWITCH],
    ) {
        Ok(args) => args,
        Err(error) => {
            eprintln!("{COMMAND}: {error}");
            return 2;
        }
    };
    let start = || -> Result<(usize, ProveCfg, ResidentClassifier), String> {
        let max_pieces = need(&args, "--max-prepared-pieces")?
            .parse::<usize>()
            .ok()
            .filter(|n| *n > 0)
            .ok_or("--max-prepared-pieces must be positive")?;
        let cfg = prove_cfg_of(&args)?;
        let srv = ResidentClassifier::start(&args)?;
        Ok((max_pieces, cfg, srv))
    };
    let (max_pieces, cfg, srv) = match start() {
        Ok(value) => value,
        Err(error) => return crate::private_block::trained_block::refusal::refuse(COMMAND, &error),
    };
    let epoch = match Epoch::new() {
        Ok(epoch) => epoch,
        Err(error) => return crate::private_block::trained_block::refusal::refuse(COMMAND, &error),
    };
    match run(
        &srv,
        &cfg,
        max_pieces,
        std::io::stdin().lock(),
        std::io::stdout(),
        epoch,
    ) {
        Ok(true) => 0,
        Ok(false) => 1,
        Err(_) => {
            crate::private_block::trained_block::refusal::refuse(COMMAND, "owner stream closed")
        }
    }
}

#[cfg(test)]
pub(crate) fn serve_prepared_for_tests(
    startup: &[(String, String)],
    max_pieces: usize,
    commands: impl FnOnce(&str) -> String,
) -> (bool, String, Vec<String>) {
    let srv = ResidentClassifier::start(startup).unwrap();
    let cfg = prove_cfg_of(startup).unwrap();
    let epoch = Epoch::new().unwrap();
    let id = epoch.id.clone();
    let input = commands(&id);
    let mut output = Vec::new();
    let completed = run(&srv, &cfg, max_pieces, input.as_bytes(), &mut output, epoch).unwrap();
    (
        completed,
        id,
        String::from_utf8(output)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect(),
    )
}
