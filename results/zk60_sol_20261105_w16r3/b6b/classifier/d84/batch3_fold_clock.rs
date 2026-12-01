//! Test-only first-fold clocks for the one-block deterministic fixture.

use std::ffi::{c_int, c_long};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

#[cfg(target_os = "macos")]
const CLOCKS: (c_int, c_int) = (12, 16); // process, thread
#[cfg(target_os = "linux")]
const CLOCKS: (c_int, c_int) = (2, 3);

#[repr(C)]
struct Timespec {
    seconds: c_long,
    nanos: c_long,
}

unsafe extern "C" {
    fn clock_gettime(clock: c_int, value: *mut Timespec) -> c_int;
}

fn clock_ns(clock: c_int) -> u64 {
    let mut ts = Timespec { seconds: 0, nanos: 0 };
    // `ts` has the OS timespec layout and stays writable for the call.
    assert_eq!(unsafe { clock_gettime(clock, &mut ts) }, 0);
    u64::try_from(ts.seconds).unwrap() * 1_000_000_000 + u64::try_from(ts.nanos).unwrap()
}

pub(super) struct Stamp(Instant, u64);

impl Stamp {
    pub(super) fn now() -> Self {
        Self(Instant::now(), clock_ns(CLOCKS.0))
    }

    fn elapsed(self) -> (u64, u64) {
        let cpu = clock_ns(CLOCKS.0).checked_sub(self.1).expect("monotone CPU clock");
        (u64::try_from(self.0.elapsed().as_nanos()).unwrap(), cpu)
    }
}

static TILES: AtomicU64 = AtomicU64::new(0);
static TILE_CPU_NS: AtomicU64 = AtomicU64::new(0);

pub(super) fn tile<T>(body: impl FnOnce() -> T) -> T {
    let start = clock_ns(CLOCKS.1);
    let value = body();
    let elapsed = clock_ns(CLOCKS.1).checked_sub(start).expect("monotone thread CPU clock");
    TILE_CPU_NS.fetch_add(elapsed, Ordering::Relaxed);
    TILES.fetch_add(1, Ordering::Relaxed);
    value
}

#[derive(Clone, Copy, Default)]
struct Phase {
    calls: usize,
    wall_ns: u64,
    process_cpu_ns: u64,
}

impl Phase {
    fn extend(&mut self, stamp: Stamp) {
        let (wall, cpu) = stamp.elapsed();
        self.calls += 1;
        self.wall_ns += wall;
        self.process_cpu_ns += cpu;
    }

    fn emit(self, label: &str) {
        eprintln!("D84-FOLD-CPU|{label}|{}|{}|{}", self.calls, self.wall_ns, self.process_cpu_ns);
    }
}

pub(super) struct Probe {
    start: Stamp,
    sample: bool,
    scan: Phase,
    sparse: Phase,
    dense: Phase,
    terminal_pads: Phase,
}

fn sample_marker(label: &str) {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    eprintln!("D84-FOLD-STACK|{label}|{now}");
}

impl Probe {
    pub(super) fn start() -> Self {
        TILES.store(0, Ordering::Relaxed);
        TILE_CPU_NS.store(0, Ordering::Relaxed);
        let sample = std::env::var_os("ZK60_D84_PROFILE_STACKS").is_some();
        if sample { sample_marker("begin"); }
        Self { start: Stamp::now(), sample, scan: Phase::default(), sparse: Phase::default(),
               dense: Phase::default(), terminal_pads: Phase::default() }
    }

    pub(super) fn scan(&mut self, stamp: Stamp) { self.scan.extend(stamp); }
    pub(super) fn sparse(&mut self, stamp: Stamp) { self.sparse.extend(stamp); }
    pub(super) fn dense(&mut self, stamp: Stamp) { self.dense.extend(stamp); }
    #[allow(dead_code)]
    pub(super) fn terminal_pads(&mut self, stamp: Stamp) { self.terminal_pads.extend(stamp); }

    pub(super) fn finish(self) {
        let (wall, cpu) = self.start.elapsed();
        if self.sample { sample_marker("end"); }
        Phase { calls: 1, wall_ns: wall, process_cpu_ns: cpu }.emit("total");
        self.scan.emit("scan");
        self.sparse.emit("sparse");
        self.dense.emit("dense");
        self.terminal_pads.emit("terminal-pads");
        eprintln!("D84-FOLD-TILE-CPU|{}|{}", TILES.load(Ordering::Relaxed), TILE_CPU_NS.load(Ordering::Relaxed));
    }
}
