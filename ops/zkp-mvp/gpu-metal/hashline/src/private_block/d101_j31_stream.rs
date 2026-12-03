//! D101 Target 2 adapter for D100's public synthetic 8B J31 two-lane stream.
//! Uses the exact D90 32-block T128 fixture, D100 event schema (compatible with
//! `read_j31.py`), and fresh OS coins, wired directly to the real Target 2
//! controls (`HL_D101_RELEASE_BEFORE_JOIN` and `HL_D101_FORK_SLOTS`).
use super::*;
use crate::private_block::{layout::Layout, shape, trained_block::js};
use std::cell::RefCell;
use std::path::Path;
use std::sync::{mpsc, Mutex, OnceLock};

const BLOCKS: usize = 32;
const CTX: Digest = [0xd9; 32];

#[derive(Clone, Copy)]
struct Stamp {
    host: f64,
    cpu: f64,
}

impl Stamp {
    fn now() -> Self {
        #[repr(C)]
        struct Timebase {
            numer: u32,
            denom: u32,
        }
        extern "C" {
            fn mach_absolute_time() -> u64;
            fn mach_timebase_info(info: *mut Timebase) -> i32;
        }
        static SCALE: OnceLock<f64> = OnceLock::new();
        let scale = SCALE.get_or_init(|| {
            let mut tb = Timebase { numer: 0, denom: 0 };
            // SAFETY: the pointer targets a writable Darwin mach_timebase_info_data_t.
            assert_eq!(unsafe { mach_timebase_info(&mut tb) }, 0);
            assert!(tb.numer > 0 && tb.denom > 0);
            f64::from(tb.numer) / f64::from(tb.denom) * 1e-9
        });
        // SAFETY: the Darwin monotonic clock takes no arguments.
        let host = (unsafe { mach_absolute_time() }) as f64 * *scale;
        let cpu = cpu_seconds();
        assert!(cpu.is_finite());
        Self { host, cpu }
    }
}

#[derive(Clone, Copy)]
struct Run {
    mode: &'static str,
    slots: usize,
    workers: usize,
}

#[derive(Clone, Copy)]
struct Request {
    run: Run,
    wave: &'static str,
    id: usize,
    slot: usize,
}

impl Request {
    fn event(&self, name: &str, at: Stamp, extra: std::fmt::Arguments<'_>) {
        let Run { mode, slots, workers } = self.run;
        eprintln!(
            "D100 {{\"event\":\"{name}\",\"mode\":\"{mode}\",\"wave\":\"{}\",\"request\":{},\"slot\":{},\"slots\":{slots},\"workers\":{workers},\"pid\":{},\"host_s\":{:.9},\"cpu_s\":{:.6}{extra}}}",
            self.wave,
            self.id,
            self.slot,
            std::process::id(),
            at.host,
            at.cpu
        );
    }

    fn mark(&self, name: &str) -> Stamp {
        let at = Stamp::now();
        self.event(name, at, format_args!(""));
        at
    }
}

struct SealedChain {
    witnesses: Vec<Option<protocol::SealedWitness>>,
    planes: Vec<Option<Vec<i16>>>,
}

impl RunWitnessSource for SealedChain {
    fn witness_sealed(&mut self, k: usize) -> Result<protocol::SealedWitness, String> {
        self.witnesses
            .get_mut(k)
            .and_then(Option::take)
            .ok_or_else(|| format!("missing sealed witness {k}"))
    }
    fn witness(&mut self, k: usize) -> Result<Witness, String> {
        self.witness_sealed(k).map(protocol::SealedWitness::into_witness)
    }
    fn boundary_plane(&mut self, k: usize) -> Result<Vec<i16>, String> {
        self.planes
            .get_mut(k)
            .and_then(Option::take)
            .ok_or_else(|| format!("missing boundary plane {k}"))
    }
}

struct Fixture {
    sh: Shape,
    blk: BlockPublic,
    base_input: Vec<i16>,
    lay: Layout,
    seal_pool: rayon::ThreadPool,
    seal_turn: Mutex<()>,
    fork_turn: ForkTurnGate,
}

impl Fixture {
    fn load(lanes: usize) -> Self {
        let (sh, blk, mut xs, _, _, _) = d90_synthetic_8b_stack(shape::W16B6B_8B_T128_H24_V2, 1);
        let lay = Layout::for_shape(&sh).unwrap();
        blk.check_for_shape(&sh).unwrap();
        Self {
            sh,
            blk,
            base_input: xs.swap_remove(0),
            lay,
            seal_pool: rayon::ThreadPoolBuilder::new().num_threads(8).build().unwrap(),
            seal_turn: Mutex::new(()),
            fork_turn: ForkTurnGate::for_stream(lanes),
        }
    }

    fn seal(&self, request: usize) -> (SealedChain, Vec<i16>, Vec<i16>) {
        let mut x = self.base_input.clone();
        if request > 0 {
            let word = x
                .iter_mut()
                .rev()
                .filter(|v| **v == 1)
                .nth(request - 1)
                .expect("distinct D90 input coordinate");
            *word = -1;
        }
        let mut chain = SealedChain {
            witnesses: Vec::with_capacity(BLOCKS),
            planes: Vec::with_capacity(BLOCKS - 1),
        };
        let ids = self.lay.ids();
        let mut first = Vec::new();
        for k in 0..BLOCKS {
            let w = witness::build_accuracy(
                &self.sh,
                self.blk.attention(),
                self.blk.feed_forward(),
                self.blk.accuracy().unwrap(),
                &x,
            )
            .unwrap_or_else(|e| panic!("D101 request {request} block {k} witness: {e}"));
            if k == 0 {
                first = w.planes[ids.at(A_X)]
                    .iter()
                    .map(|&v| i16::try_from(v).unwrap())
                    .collect();
            }
            let out = w.output().unwrap();
            let sealed = protocol::check_lookup_misses_sealed(&self.sh, &self.lay, &self.blk, w, true)
                .unwrap_or_else(|e| panic!("D101 request {request} block {k} sealing: {e}"));
            chain.witnesses.push(Some(sealed));
            if k + 1 == BLOCKS {
                return (chain, first, out);
            }
            x = unpad(&self.sh, &out);
            chain.planes.push(Some(out));
        }
        unreachable!()
    }

    fn statement(&self, expected: ExpectedIo) -> RunStatement {
        d90_build_statement(&self.sh, &self.blk, BLOCKS, run::RUN_PROFILE_W16B6J_8B_T128_DEV, CTX, expected)
    }
}

#[derive(Clone, Copy)]
struct Sizes {
    head: usize,
    forks: usize,
    tail: usize,
    frames: usize,
}

impl Sizes {
    fn of(rc: &ForkReceipt) -> Self {
        Self {
            head: rc.head.len(),
            forks: rc.forks.iter().map(Vec::len).sum(),
            tail: rc.tail.len(),
            frames: rc.forks.len() + 2,
        }
    }
    fn total(self) -> usize {
        self.head + self.forks + self.tail
    }
}

struct Published {
    req: Request,
    sizes: Sizes,
    completed: Stamp,
}

fn receipt_id(frames: &[(u64, String)]) -> String {
    let mut hash = blake3::Hasher::new();
    hash.update(b"D100 J31 public frame inventory v1");
    for (bytes, digest) in frames {
        hash.update(&bytes.to_le_bytes());
        hash.update(digest.as_bytes());
    }
    hash.finalize().to_hex().to_string()
}

fn prove(f: &Fixture, rep: &RepeatBlock<'_>, req: Request, dir: &Path) -> Published {
    req.mark("request_begin");
    let seal_turn = f.seal_turn.lock().unwrap();
    req.mark("seal_begin");
    let (mut src, input, output) = f.seal_pool.install(|| f.seal(req.id));
    req.mark("seal_end");
    let scales = crate::private_block::ENDPOINT_SCALES;
    let spec = IoSpec::new_shaped(&f.sh, CTX, scales.0, scales.1).unwrap();
    let (expected, owners) = prepare_endpoints(spec, &input, &output).unwrap();
    let policy_bytes = expected.to_bytes();
    let st = f.statement(expected);
    let fr = ForkRun::new(&st, D55OptIn::dev_8b_joint_j31()).unwrap();
    let floor = fr.whole_run_accounting().unwrap().floor_bits;
    assert!(floor >= 97);
    drop(seal_turn);
    req.mark("prepared");
    let turn = RefCell::new(None);
    let release_before_join = d101_release_before_join();
    let enter = || {
        req.mark("commit_end");
        *turn.borrow_mut() = Some(f.fork_turn.acquire());
        req.mark("fork_turn_begin");
    };
    let release = || {
        if let Some(permit) = turn.borrow_mut().take() {
            req.mark("fork_turn_end");
            drop(permit);
        }
    };
    assert!(seeded_generator(0).is_none());
    req.mark("prove_begin");
    let (rc, stats) = prove_forks_inner_with_hooks(
        &fr,
        rep,
        &mut src,
        owners,
        req.run.workers,
        Cheat::default(),
        None,
        Some(&enter),
        release_before_join.then_some(&release as &dyn Fn()),
    )
    .unwrap();
    let proved = Stamp::now();
    if let Some(permit) = turn.into_inner() {
        req.mark("fork_turn_end");
        drop(permit);
    }
    let sizes = Sizes::of(&rc);
    assert_eq!(sizes.frames, BLOCKS + 2);
    assert_eq!(stats.workers, req.run.workers);
    assert!(sizes.total() < 39_500_000);
    req.event(
        "prove_end",
        proved,
        format_args!(
            ",\"bytes\":{},\"head_bytes\":{},\"fork_bytes\":{},\"tail_bytes\":{},\"frames\":{},\"floor_bits\":{},\"preflight_s\":{:.9},\"commit_s\":{:.9},\"forks_s\":{:.9},\"join_s\":{:.9},\"turn_wait_s\":{:.9}",
            sizes.total(),
            sizes.head,
            sizes.forks,
            sizes.tail,
            sizes.frames,
            floor,
            stats.preflight_s,
            stats.commit_s,
            stats.forks_s,
            stats.join_s,
            stats.turn_wait_s
        ),
    );
    std::fs::create_dir(dir).unwrap();
    let frames = dir.join("frames");
    std::fs::create_dir(&frames).unwrap();
    std::fs::write(dir.join("expected.bin"), policy_bytes).unwrap();
    let written = write_fork_receipt(&frames, &rc).unwrap();
    assert_eq!(written.iter().map(|r| r.0).sum::<u64>(), sizes.total() as u64);
    let id = receipt_id(&written);
    std::fs::write(dir.join("receipt.id"), &id).unwrap();
    let completed = Stamp::now();
    req.event(
        "proof_complete",
        completed,
        format_args!(",\"bytes\":{},\"receipt_id\":\"{id}\"", sizes.total()),
    );
    Published { req, sizes, completed }
}

fn check(f: &Fixture, rep: &RepeatBlock<'_>, req: Request, dir: &Path, sizes: Option<Sizes>) -> (Sizes, Stamp) {
    req.mark("check_begin");
    let policy = ExpectedIo::from_bytes_at(&f.sh, &std::fs::read(dir.join("expected.bin")).unwrap()).unwrap();
    let st = f.statement(policy);
    let fr = ForkRun::new(&st, D55OptIn::dev_8b_joint_j31()).unwrap();
    let (rc, seen) = read_fork_receipt(&fr, &dir.join("frames")).unwrap();
    let id = receipt_id(&seen);
    assert_eq!(
        id,
        std::fs::read_to_string(dir.join("receipt.id")).unwrap(),
        "native frame readback differs from the producer"
    );
    req.mark("readback_end");
    let actual = Sizes::of(&rc);
    let result = verify_run_with_forks(&fr, rep, &rc, req.run.workers);
    let checked = Stamp::now();
    req.event(
        "check_end",
        checked,
        format_args!(
            ",\"accepted\":{},\"receipt_id\":\"{id}\",\"bytes\":{},\"head_bytes\":{},\"fork_bytes\":{},\"tail_bytes\":{},\"frames\":{}",
            result.is_ok(),
            actual.total(),
            actual.head,
            actual.forks,
            actual.tail,
            actual.frames
        ),
    );
    result.expect("D101 native verifier rejected the receipt");
    assert_eq!(seen.iter().map(|r| r.0).sum::<u64>(), actual.total() as u64);
    assert_eq!(actual.frames, BLOCKS + 2);
    if let Some(s) = sizes {
        assert_eq!((s.head, s.forks, s.tail, s.frames), (actual.head, actual.forks, actual.tail, actual.frames));
    }
    (actual, checked)
}

struct Lane {
    send: mpsc::Sender<Request>,
    done: mpsc::Receiver<Published>,
}

fn gpu_window(req: Request, start: Stamp, end: Stamp) {
    use std::io::{BufRead, BufReader};
    crate::gpu::metal_trace_flush();
    let mut path = std::env::var_os("HL_A27_GPU_TRACE").expect("stream requires HL_A27_GPU_TRACE prefix");
    path.push(format!(".{}.tsv", std::process::id()));
    let mut lines = BufReader::new(std::fs::File::open(path).expect("A27 trace file")).lines();
    assert_eq!(
        lines.next().unwrap().unwrap(),
        "tag\tdetail\tthread\tqueue\tbegin\tcommitted\tgpu_start\tgpu_end\tdone"
    );
    let mut intervals = Vec::new();
    let mut no_device_times = 0;
    for line in lines {
        let line = line.unwrap();
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 9, "A27 row shape");
        let time = |i: usize| fields[i].parse::<f64>().expect("A27 timestamp");
        let (a, b) = (time(6), time(7));
        if !(a.is_finite() && b.is_finite() && b > a && a > 0.0) {
            if time(4) <= end.host && time(8) >= start.host {
                no_device_times += 1;
            }
            continue;
        }
        let clipped = (a.max(start.host), b.min(end.host));
        if clipped.0 < clipped.1 {
            intervals.push(clipped);
        }
    }
    assert!(!intervals.is_empty(), "no A27 device intervals in the steady prover window");
    intervals.sort_by(|a, b| a.0.total_cmp(&b.0));
    let (mut covered, mut right) = (0.0, start.host);
    for &(a, b) in &intervals {
        covered += (b - right.max(a)).max(0.0);
        right = right.max(b);
    }
    req.event(
        "gpu_window",
        Stamp::now(),
        format_args!(
            ",\"start_host_s\":{:.9},\"end_host_s\":{:.9},\"process_cpu_s\":{:.6},\"device_union_s\":{covered:.9},\"device_union_fraction\":{:.9},\"overlapping_buffers\":{},\"missing_device_times\":{}",
            start.host,
            end.host,
            end.cpu - start.cpu,
            covered / (end.host - start.host),
            intervals.len(),
            no_device_times
        ),
    );
}

fn wave(
    f: &Fixture,
    rep: &RepeatBlock<'_>,
    lanes: &[Lane],
    run: Run,
    name: &'static str,
    per_slot: usize,
    out: &Path,
) -> Sizes {
    if name == "steady" {
        reset_d101_fork_slot_stats_for_test();
    }
    let count = per_slot * run.slots;
    let first = if name == "warm" { 0 } else { run.slots };
    let req = |i: usize| Request { run, wave: name, id: first + i, slot: i % run.slots };
    let start = Stamp::now();
    req(0).event("wave_begin", start, format_args!(",\"requests\":{count},\"positions\":{}", 128 * count));
    let mut completed = Vec::with_capacity(count);
    let mut last_check = start;
    let mut first_sizes = None;
    let batch = if run.slots == 1 { 1 } else { count };
    for begin in (0..count).step_by(batch) {
        for i in begin..begin + batch {
            lanes[i % run.slots].send.send(req(i)).unwrap();
        }
        let mut pending = Vec::with_capacity(batch);
        for i in begin..begin + batch {
            let p = lanes[i % run.slots]
                .done
                .recv()
                .expect("D101 stream lane exited before publishing");
            assert_eq!((p.req.id, p.req.slot), (first + i, i % run.slots));
            pending.push(p);
        }
        for p in pending {
            completed.push(p.completed);
            let (sizes, checked) = check(f, rep, p.req, &out.join(format!("q{}", p.req.id)), Some(p.sizes));
            first_sizes.get_or_insert(sizes);
            last_check = checked;
        }
    }
    completed.sort_by(|a, b| a.host.total_cmp(&b.host));
    let initial = completed[0];
    let last = completed[count - 1];
    let slot_stats = d101_fork_slot_stats();
    req(0).event(
        "wave_end",
        last_check,
        format_args!(
            ",\"accepted\":{count},\"positions\":{},\"start_host_s\":{:.9},\"start_cpu_s\":{:.6},\"first_proof_host_s\":{:.9},\"first_proof_cpu_s\":{:.6},\"last_proof_host_s\":{:.9},\"last_proof_cpu_s\":{:.6},\"queue_to_last_proof_s\":{:.9},\"queue_to_last_proof_cpu_s\":{:.6},\"proved_positions_per_s\":{:.6},\"through_check_s\":{:.9},\"through_check_cpu_s\":{:.6},\"d101_release_before_join\":{},\"d101_fork_slots\":{},\"d101_turn_width\":{},\"d101_slot_peak_active\":{},\"d101_slot_peak_lanes\":{},\"d101_slot_acquisitions\":{},\"d101_slot_overlap_acquisitions\":{}",
            128 * count,
            start.host,
            start.cpu,
            initial.host,
            initial.cpu,
            last.host,
            last.cpu,
            last.host - start.host,
            last.cpu - start.cpu,
            (128 * count) as f64 / (last.host - start.host),
            last_check.host - start.host,
            last_check.cpu - start.cpu,
            d101_release_before_join(),
            d101_fork_slots(),
            f.fork_turn.width(),
            slot_stats.peak_active,
            slot_stats.peak_lanes,
            slot_stats.acquisitions,
            slot_stats.overlap_acquisitions
        ),
    );
    if run.mode == "stream" && name == "steady" {
        gpu_window(req(0), start, last);
    }
    first_sizes.unwrap()
}

/// D101 Target 2 two-lane 8B J31 stream measurement adapter.
///
/// Selectors (same binary, A/B in both orders):
/// - OFF (baseline): `HL_D101_RELEASE_BEFORE_JOIN=0 HL_D101_FORK_SLOTS=0`
/// - Part A only:    `HL_D101_RELEASE_BEFORE_JOIN=1 HL_D101_FORK_SLOTS=0`
/// - Part A + B:     `HL_D101_RELEASE_BEFORE_JOIN=1 HL_D101_FORK_SLOTS=8`
///
/// Required env (matching D100): `HL_D100_MODE=stream`, `HL_D100_OUT=<fresh_dir>`,
/// `HL_A27_GPU_TRACE=<prefix>`, `HL_GPU=1`. Optional: `HL_D100_PER_SLOT` (default 3).
#[test]
#[ignore = "D101-T2 real 32-block D90 public synthetic J31 stream study; dedicated guarded process"]
fn d101_j31_stream_study() {
    let mode = std::env::var("HL_D100_MODE").unwrap_or_else(|_| "stream".to_string());
    let mode = match mode.as_str() {
        "stream" => "stream",
        "serial" => "serial",
        other => panic!("expected HL_D100_MODE=stream or serial, got {other}"),
    };
    let run = if mode == "stream" {
        Run { mode, slots: 2, workers: 6 }
    } else {
        Run { mode, slots: 1, workers: 1 }
    };
    let per_slot = std::env::var("HL_D100_PER_SLOT")
        .map(|v| v.parse::<usize>().expect("integer HL_D100_PER_SLOT"))
        .unwrap_or(3);
    assert!(per_slot >= 1);
    if mode == "stream" {
        assert!(
            std::env::var_os("HL_A27_GPU_TRACE").is_some_and(|p| !p.is_empty()),
            "stream requires an A27 trace prefix in an existing directory"
        );
    }
    let out = PathBuf::from(std::env::var_os("HL_D100_OUT").expect("fresh output directory HL_D100_OUT"));
    std::fs::create_dir(&out).expect("HL_D100_OUT must be new and its parent must exist");
    let gpu = std::env::var("HL_GPU").unwrap_or_default();
    let f = Fixture::load(run.slots);
    let rep = RepeatBlock::new(&f.blk, BLOCKS);
    let info = Request { run, wave: "setup", id: 0, slot: 0 };
    info.event(
        "config",
        Stamp::now(),
        format_args!(
            ",\"profile\":{},\"blocks\":32,\"tokens\":128,\"warm_per_slot\":1,\"measured_per_slot\":{per_slot},\"seal_threads\":8,\"coins\":\"os\",\"check_backend\":\"native_in_process_metal_build\",\"hl_gpu\":{},\"proof_completion\":\"frames_written\",\"d101_release_before_join\":{},\"d101_fork_slots\":{},\"d101_turn_width\":{}",
            js(run::RUN_PROFILE_D55_W16B6J_8B_T128_DEV),
            js(&gpu),
            d101_release_before_join(),
            d101_fork_slots(),
            f.fork_turn.width()
        ),
    );
    std::thread::scope(|scope| {
        let mut lanes = Vec::new();
        for _ in 0..run.slots {
            let (send, incoming) = mpsc::channel::<Request>();
            let (published, done) = mpsc::channel();
            let (f, rep, out) = (&f, &rep, &out);
            scope.spawn(move || {
                for req in incoming {
                    let p = prove(f, rep, req, &out.join(format!("q{}", req.id)));
                    if published.send(p).is_err() {
                        break;
                    }
                }
            });
            lanes.push(Lane { send, done });
        }
        wave(&f, &rep, &lanes, run, "warm", 1, &out);
        wave(&f, &rep, &lanes, run, "steady", per_slot, &out);
    });
    crate::gpu::metal_trace_flush();
}

/// Candidate-side two-lane 32-block 8B J31 stream verification, refusal-parity,
/// and overlap gate across OFF (0,0), Part A (1,0), and Part A+B (1,8).
#[test]
#[ignore = "D101-T2 candidate 2-lane 8B J31 stream refusal & overlap gate; run through guard"]
fn d101_j31_stream_refusal_and_overlap_gate() {
    let arms: &[(&str, bool, usize)] = &[
        ("off", false, 0),
        ("part_a", true, 0),
        ("part_a_b_w8", true, 8),
    ];
    let mut baseline_refusals: Option<Vec<(String, String)>> = None;
    for &(label, rel, slots) in arms {
        set_d101_release_before_join_for_test(Some(rel));
        set_d101_fork_slots_for_test(Some(slots));
        reset_d101_fork_slot_stats_for_test();

        let f = Fixture::load(2);
        let rep = RepeatBlock::new(&f.blk, BLOCKS);
        assert_eq!(f.fork_turn.width(), if slots > 0 { 2 } else { 1 });

        let raw_results: Vec<(usize, ForkReceipt, RunStatement, f64, f64)> = std::thread::scope(|scope| {
            let mut hs = Vec::new();
            for lane in 0..2usize {
                let (f, rep) = (&f, &rep);
                hs.push(scope.spawn(move || {
                    let (mut src, input, output) = {
                        let _seal = f.seal_turn.lock().unwrap();
                        f.seal_pool.install(|| f.seal(lane))
                    };
                    let scales = crate::private_block::ENDPOINT_SCALES;
                    let spec = IoSpec::new_shaped(&f.sh, CTX, scales.0, scales.1).unwrap();
                    let (expected, owners) = prepare_endpoints(spec, &input, &output).unwrap();
                    let st = f.statement(expected);
                    let fr = ForkRun::new(&st, D55OptIn::dev_8b_joint_j31()).unwrap();
                    let turn = RefCell::new(None);
                    let turn_end = RefCell::new(None);
                    let enter = || {
                        *turn.borrow_mut() = Some(f.fork_turn.acquire());
                    };
                    let release = || {
                        if let Some(permit) = turn.borrow_mut().take() {
                            *turn_end.borrow_mut() = Some(Stamp::now().host);
                            drop(permit);
                        }
                    };
                    let (rc, _stats) = prove_forks_inner_with_hooks(
                        &fr,
                        rep,
                        &mut src,
                        owners,
                        6,
                        Cheat::default(),
                        None,
                        Some(&enter),
                        rel.then_some(&release as &dyn Fn()),
                    )
                    .unwrap();
                    let proved_host = Stamp::now().host;
                    if let Some(permit) = turn.into_inner() {
                        *turn_end.borrow_mut() = Some(Stamp::now().host);
                        drop(permit);
                    }
                    let te = turn_end.into_inner().expect("fork turn released");
                    verify_run_with_forks(&fr, rep, &rc, 6).expect("intact J31 receipt verifies");
                    assert_eq!(rc.forks.len() + 2, BLOCKS + 2);
                    (lane, rc, st, te, proved_host)
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let results: Vec<(usize, usize, Vec<(String, String)>, f64, f64)> = raw_results
            .into_iter()
            .map(|(lane, rc, st, te, proved_host)| {
                let fr = ForkRun::new(&st, D55OptIn::dev_8b_joint_j31()).unwrap();
                if rel {
                    assert!(
                        te < proved_host,
                        "{label} lane {lane}: Part A must release turn before Phase 3 finishes ({te} vs {proved_host})"
                    );
                }
                let mut refusals = Vec::new();
                for kind in ["truncated_head", "damaged_block", "damaged_tail"] {
                    let mut damaged = rc.clone();
                    let frame = match kind {
                        "truncated_head" => &mut damaged.head,
                        "damaged_block" => &mut damaged.forks[0],
                        _ => &mut damaged.tail,
                    };
                    if kind == "truncated_head" {
                        frame.pop();
                    } else {
                        let pos = frame.len() / 2;
                        frame[pos] ^= 1;
                    }
                    let err = verify_run_with_forks(&fr, &rep, &damaged, 1)
                        .expect_err("damaged receipt must be refused");
                    // Under fresh OS coins, `damaged_tail` cites the randomly sampled PCS
                    // column index; normalize only the trailing column numbers so all
                    // arms assert the exact same refusal class.
                    let normalized = if kind == "damaged_tail" {
                        err.split("column index").next().unwrap_or(&err).to_string()
                    } else {
                        err
                    };
                    refusals.push((kind.to_string(), normalized));
                }
                (lane, rc.bytes(), refusals, te, proved_host)
            })
            .collect();

        for &(lane, bytes, ref refusals, te, proved_host) in &results {
            if let Some(ref expected) = baseline_refusals {
                assert_eq!(refusals, expected, "{label} lane {lane}: refusal error drifted");
            } else {
                baseline_refusals = Some(refusals.clone());
            }
            eprintln!(
                "D101-STREAM-GATE arm={label} lane={lane} bytes={bytes} turn_before_prove_s={:.4} refusals=3/3",
                proved_host - te
            );
        }
        if slots > 0 {
            let st = d101_fork_slot_stats();
            eprintln!(
                "D101-STREAM-GATE arm={label} slot_stats={st:?}"
            );
            assert_eq!(st.acquisitions, (2 * BLOCKS) as u64, "{label}: expected 2*32 block acquisitions");
            assert!(st.peak_active <= slots, "{label}: peak_active {} exceeded cap {slots}", st.peak_active);
            assert_eq!(st.peak_lanes, 2, "{label}: expected both lanes overlapping in Phase 2");
            assert!(st.overlap_acquisitions > 0, "{label}: expected overlapped block acquisitions");
        }
    }
    set_d101_release_before_join_for_test(None);
    set_d101_fork_slots_for_test(None);
}
