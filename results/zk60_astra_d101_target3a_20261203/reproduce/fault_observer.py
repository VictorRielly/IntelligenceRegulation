"""Add Darwin process page-fault counters to the existing 3a timing-only observer."""
import argparse
import hashlib
from pathlib import Path


def overlay(source):
    def replace(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(f"Expected one timing anchor: {old.splitlines()[0]}")
        source = source.replace(old, new)

    replace("    #[derive(Default)]\n    struct HostOutputTrace", """    // Darwin TASK_EVENTS_INFO contains eight integer_t counters (mach/task_info.h).
    // Read task-wide faults, page-ins and copy-on-write faults at the source boundaries.
    fn t3a_vm_events(enabled: bool) -> [u32; 3] {
        if !enabled {
            return [0; 3];
        }
        extern "C" {
            static mach_task_self_: u32;
            fn task_info(task: u32, flavor: i32, data: *mut i32, count: *mut u32) -> i32;
        }
        let mut events = [0i32; 8];
        let mut count = events.len() as u32;
        // SAFETY: task_info writes up to count i32 values into the eight-entry array.
        let status = unsafe { task_info(mach_task_self_, 2, events.as_mut_ptr(), &mut count) };
        assert_eq!((status, count), (0, 8));
        [events[0] as u32, events[1] as u32, events[2] as u32]
    }

    #[derive(Default)]
    struct HostOutputTrace""")
    replace("            let mut encoded = Vec::new();",
            "            let fault_begin = t3a_vm_events(trace.enabled);\n            let mut encoded = Vec::new();")
    replace("            let stamp = trace.stamp();\n            let session = acquire_wide_ntt_session",
            "            let fault_pre_lock = t3a_vm_events(trace.enabled);\n            let stamp = trace.stamp();\n            let session = acquire_wide_ntt_session")
    replace("            let hold_stamp = trace.stamp();",
            "            let hold_stamp = trace.stamp();\n            let fault_locked = t3a_vm_events(trace.enabled);")
    replace("fn report(&self, input: &OracleCommitInput<'_>, rows: usize, domain: usize)", "fn report(&self, input: &OracleCommitInput<'_>, rows: usize, domain: usize, host_at: f64)")
    replace('"D101_T3A_HOST rows={} domain={} base_rows=', '"D101_T3A_HOST rows={} domain={} host_at={:.9} base_rows=')
    replace("), rows, domain, input.base_rows", "), rows, domain, host_at, input.base_rows")
    replace("            trace.report(input, rows, domain);", """            let host_at = if trace.enabled { crate::gpu::metal::host_time_s() } else { 0.0 };
            let fault_end = t3a_vm_events(trace.enabled);
            if trace.enabled {
                let delta = |a: [u32; 3], b: [u32; 3]| {
                    [b[0].wrapping_sub(a[0]), b[1].wrapping_sub(a[1]), b[2].wrapping_sub(a[2])]
                };
                let pre = delta(fault_begin, fault_pre_lock);
                let wait = delta(fault_pre_lock, fault_locked);
                let hold = delta(fault_locked, fault_end);
                eprintln!(concat!("D101_T3A_VM rows={} domain={} host_at={:.9}",
                    " pre_faults={} pre_pageins={} pre_cow={}",
                    " wait_faults={} wait_pageins={} wait_cow={}",
                    " hold_faults={} hold_pageins={} hold_cow={}"), rows, domain, host_at,
                    pre[0], pre[1], pre[2], wait[0], wait[1], wait[2], hold[0], hold[1], hold[2]);
            }
            trace.report(input, rows, domain, host_at);""")
    return source


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--expect-sha256", required=True)
    args = p.parse_args()
    raw = args.source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != args.expect_sha256:
        p.error("Source fingerprint differs from the recorded timing observer")
    data = overlay(raw.decode()).encode()
    with args.output.open("xb") as writer:
        writer.write(data)
    print(hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
