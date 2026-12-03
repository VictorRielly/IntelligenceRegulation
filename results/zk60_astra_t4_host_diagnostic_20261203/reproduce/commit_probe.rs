//! Scratch-only serial commitment observer on the same Mach clock as D100.
//! Snapshots stay thread-local until the caller has closed its native A/H phase.
use std::cell::RefCell;
use std::fs::{File, OpenOptions};
use std::io::{BufWriter, Write};
use std::mem::MaybeUninit;
use std::sync::{Mutex, OnceLock};

struct Stamp {
    wall_s: f64,
    user_us: i64,
    system_us: i64,
    caller_ns: i64,
    minor: i64,
    major: i64,
    voluntary: i64,
    involuntary: i64,
}

fn snapshot() -> Stamp {
    static SCALE: OnceLock<f64> = OnceLock::new();
    let scale = SCALE.get_or_init(|| {
        let mut raw = MaybeUninit::<libc::mach_timebase_info>::uninit();
        // The ABI initializes the entire result on success.
        assert_eq!(unsafe { libc::mach_timebase_info(raw.as_mut_ptr()) }, 0);
        let tb = unsafe { raw.assume_init() };
        assert_ne!(tb.denom, 0);
        f64::from(tb.numer) / f64::from(tb.denom) * 1e-9
    });
    let wall_s = unsafe { libc::mach_absolute_time() } as f64 * scale;
    let mut usage = MaybeUninit::<libc::rusage>::uninit();
    let mut caller = MaybeUninit::<libc::timespec>::uninit();
    // Each output is read only after its corresponding system call succeeds.
    assert_eq!(
        unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) },
        0
    );
    assert_eq!(
        unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, caller.as_mut_ptr()) },
        0
    );
    let usage = unsafe { usage.assume_init() };
    let caller = unsafe { caller.assume_init() };
    let micros = |t: libc::timeval| t.tv_sec * 1_000_000 + i64::from(t.tv_usec);
    Stamp {
        wall_s,
        user_us: micros(usage.ru_utime),
        system_us: micros(usage.ru_stime),
        caller_ns: caller.tv_sec * 1_000_000_000 + caller.tv_nsec,
        minor: usage.ru_minflt,
        major: usage.ru_majflt,
        voluntary: usage.ru_nvcsw,
        involuntary: usage.ru_nivcsw,
    }
}

fn output() -> Option<&'static Mutex<BufWriter<File>>> {
    static FILE: OnceLock<Option<Mutex<BufWriter<File>>>> = OnceLock::new();
    FILE.get_or_init(|| {
        std::env::var_os("ASTRA_COMMIT_TRACE").map(|path| {
            let file = OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(path)
                .expect("new private commit trace");
            Mutex::new(BufWriter::new(file))
        })
    })
    .as_ref()
}

pub fn init() {
    if output().is_some() {
        let _ = snapshot();
    }
}

#[derive(Default)]
struct Call {
    side: Option<&'static str>,
    marks: Vec<(&'static str, Stamp)>,
}
thread_local! { static CALL: RefCell<Call> = RefCell::new(Call::default()); }

pub fn begin(is_h: bool) {
    if output().is_none() {
        return;
    }
    CALL.with_borrow_mut(|call| {
        assert!(call.side.is_none() && call.marks.is_empty());
        call.marks.reserve(24);
        call.side = Some(if is_h { "H" } else { "A" });
        call.marks.push(("begin", snapshot()));
        call.marks.push(("calibration", snapshot()));
    });
}

pub fn mark(name: &'static str) {
    CALL.with_borrow_mut(|call| {
        if call.side.is_some() {
            call.marks.push((name, snapshot()));
        }
    });
}

pub fn flush() {
    CALL.with_borrow_mut(|call| {
        let Some(side) = call.side.take() else {
            return;
        };
        let mut file = output().expect("active trace").lock().expect("trace mutex");
        for (name, s) in call.marks.drain(..) {
            writeln!(
                file,
                "{side}\t{name}\t{:.9}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                s.wall_s,
                s.user_us,
                s.system_us,
                s.caller_ns,
                s.minor,
                s.major,
                s.voluntary,
                s.involuntary
            )
            .expect("write trace");
        }
        file.flush().expect("flush trace");
    });
}
