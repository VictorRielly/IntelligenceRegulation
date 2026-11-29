"""Add elapsed clocks to isolated, committed W16B6B/1 sources on the pilot Mac."""
import subprocess
import time
from pathlib import Path

from phase_overlay import HERE, clocks, edit


def change(path, old, new, count=1):
    edit(path, [(old, new, count)])


def before(path, anchor, lines, count=1):
    change(path, anchor, lines + "\n" + anchor, count)


def measured(path, expression, label, count=1):
    # A Rust block expression preserves the original value and the semantics of '?'.
    timed = ('{ let astra_timer = std::time::Instant::now(); let astra_value = ' + expression
             + '; eprintln!("B6B-DETAIL|'+label+'|{:.9}", astra_timer.elapsed().as_secs_f64()); astra_value }')
    change(path, expression, timed, count)


def instrument_tiled_oracle(path):
    loop = "launch_try_tiles(&mut encoded, size, |row, codeword| {"
    encode = "encode(codeword, shape, &coset, ntt, |i| message(row, i), |i| pads(row, i))"
    before(path, "let size = shape.domain();\n        let rows = shape.physical_rows()", "let phase_total = std::time::Instant::now();")
    before(path, loop, """use std::sync::atomic::{AtomicU64, Ordering};
        let ntt_ns = AtomicU64::new(0);
        let mask_ns = AtomicU64::new(0);
        let phase_rows = std::time::Instant::now();""")
    change(path, encode, """let row_time = std::time::Instant::now();
            let duration = """ + encode + """?;
            ntt_ns.fetch_add((duration * 1e9) as u64, Ordering::Relaxed);
            let mask = match shape.role { Role::H => row >= shape.rows, Role::W2 | Role::W3 => row >= 2 * shape.rows, _ => false };
            if mask { mask_ns.fetch_add(row_time.elapsed().as_nanos() as u64, Ordering::Relaxed); }
            Ok::<(), Error>(())""")
    before(path, "let tag = shape.role.tag();\n        let mut leaves = hash_columns_keyed", """let encode_ms = phase_rows.elapsed().as_secs_f64() * 1000.0;
        let phase_merkle = std::time::Instant::now();
        let ntt_s = ntt_ns.into_inner() as f64 * 1e-9;
        let mask_ms = mask_ns.into_inner() as f64 * 1e-6;""")
    change(path, "let tree = MerkleTree::build_keyed(leaves, tag.node_key());",
           """let tree = MerkleTree::build_keyed(leaves, tag.node_key());
        eprintln!("TREE {:?} {:.3} {:.3} {:.3} {:.3}", shape.role, phase_total.elapsed().as_secs_f64()*1000.0, encode_ms, mask_ms, phase_merkle.elapsed().as_secs_f64()*1000.0);""")


def instrument_workers(path):
    # The measured pools have eight workers. Record workers that execute a
    # body for each launch, independently of overlap with other launches.
    change(path, "use rayon::prelude::*;", """use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, Ordering};
fn timing_worker(mask: &AtomicU64) {
    // The high bit denotes execution on the calling thread outside the pool.
    let bit = 1u64 << rayon::current_thread_index().unwrap_or(63).min(63);
    if mask.load(Ordering::Relaxed) & bit == 0 { mask.fetch_or(bit, Ordering::Relaxed); }
}
#[track_caller]
fn timing_workers(mask: AtomicU64) {
    let at = std::panic::Location::caller();
    let file = at.file().rsplit('/').next().unwrap();
    eprintln!("B6B-WORKERS|{file}:{}|{}", at.line(), mask.into_inner());
}""")
    for name in ("launch_tiles", "launch_reduce"):
        before(path, "pub fn " + name + "<", "#[track_caller]")
    before(path, "let partials: Vec<A> =", "let workers = AtomicU64::new(0);")
    change(path, ".map(&body).collect();", ".map(|tile| { timing_worker(&workers); body(tile) }).collect();\n    timing_workers(workers);")
    if "pub fn launch_try_tiles<" in path.read_text():
        before(path, "pub fn launch_try_tiles<", "#[track_caller]")
        before(path, "let outcomes: Vec<_> =", "let workers = AtomicU64::new(0);")
        change(path, ".map(|(tile, out)| body(tile, out)).collect();",
               ".map(|(tile, out)| { timing_worker(&workers); body(tile, out) }).collect();\n    timing_workers(workers);")
    else:
        before(path, "out.par_chunks_mut(tile_len)", "let workers = AtomicU64::new(0);")
        change(path, ".for_each(|(tile, out)| body(tile, out));",
               ".for_each(|(tile, out)| { timing_worker(&workers); body(tile, out) });\n    timing_workers(workers);")


def apply(native):
    kernel = native / "zkp-core/src/kernel.rs"
    if kernel.is_file():
        instrument_workers(kernel)
    crate = native / "hashline"
    pb = crate / "src/private_block"
    clocks(crate)
    timing = pb / "timing.rs"
    cpu_clock = '''
fn astra_process_cpu() -> f64 {
    #[repr(C)]
    struct Timespec { sec: std::os::raw::c_long, nsec: std::os::raw::c_long }
    unsafe extern "C" { fn clock_gettime(id: i32, stamp: *mut Timespec) -> i32; }
    let mut stamp = Timespec { sec: 0, nsec: 0 };
    assert_eq!(unsafe { clock_gettime(CLOCK_ID, &mut stamp) }, 0);
    stamp.sec as f64 + stamp.nsec as f64 * 1e-9
}
'''
    before(timing, "struct Row {", cpu_clock.replace("CLOCK_ID", str(time.CLOCK_PROCESS_CPUTIME_ID)))
    before(timing, "    device_at: [u64; 6],", "    cpu_at: f64,")
    change(timing, "device_at: phase_devices()", "cpu_at: astra_process_cpu(), device_at: phase_devices()")
    before(timing, 'phase_sample(if slot.is_some()', '''let cpu_end = astra_process_cpu();
        eprintln!("B6B-CPU|{}|{label}|{:.9}", if slot.is_some() {"slot"} else {"block"}, cpu_end-self.cpu_at);
        self.cpu_at = cpu_end;''')
    change(timing, "pub(crate) fn phase_devices() -> [u64; 6] {",
           '#[cfg(not(feature="gpu-metal"))]\npub(crate) fn phase_devices() -> [u64; 6] { [0; 6] }\n'
           '#[cfg(feature="gpu-metal")]\npub(crate) fn phase_devices() -> [u64; 6] {')
    before(timing, "let end = phase_devices();", """#[cfg(feature="gpu-metal")]
    if kind == "stage" {
        eprintln!("B6B-A12|{name}|{:?}", crate::gpu::MetalTables::build_stats());
    }""")
    change(timing, 'println!("PB-SLOTSTEP slot {slot:02} | {label:<34} | {secs:>8.3} s', 'println!("PB-SLOTSTEP slot {slot:02} | {label:<34} | {secs:>10.6} s')
    argument = pb / "argument.rs"
    before(argument, "if !dev {\n                            build_tables_into_with",
           'eprintln!("B6B-TABLE|{s}|{}", if dev {"device"} else {"host_fallback"});')
    p = pb / "protocol.rs"
    before(p, "let wire = super::block_compact::wire(lay)?.encode",
           'ph.mark(Half::Open, "compact: attached tower", 1, "tower");')
    before(p, "(pcs::OpeningZk::default(), pcs::OpeningZk::default(), Some(wire))",
           'ph.mark(Half::Open, "compact: encode tower", 1, "tower");')
    before(p, "super::block_compact::verify(lay, v.a_root, v.h_root",
           'ph.mark(Half::Open, "compact: decode tower", 1, "tower");')
    change(p, "ntt, tr)?;\n        return Ok(([ic, oc], order));", 'ntt, tr)?;\n'
           '        ph.mark(Half::Open, "compact: verify tower", 1, "tower");\n        return Ok(([ic, oc], order));')
    c = pb / "block_compact.rs"
    measured(c, "schedules(lay)?[usize::from(is_h)].prepare_prover(&mut scratch, &mut coins).map_err(err)?",
             "pack_source_{}", 1)
    change(c, 'pack_source_{}|{:.9}", astra_timer', 'pack_source_{}|{:.9}", if is_h {"H"} else {"A"}, astra_timer')
    measured(c, "claims(lay,ac,hc)?", "make_claims", 2)
    p = pb / "token_io/classify_run.rs"
    measured(p, "wire::encode_segment(&seg, &lay, geom, &binding, &start, &end)", "pack_stage_frame", 2)
    measured(p, "wire::decode_segment_with_root(&segments[k + 1], &lay, st.block_geom(k)?, &binding, &start, Some(&prev.1))?", "unpack_stage_frame")
    measured(p, "st.in_geom(&in_lay).encode_classifier(st.sh(), &inp.seg, &binding, &start, &end)?", "pack_input_frame", 2)
    measured(p, "st.out_geom(&out_lay)?.encode_classifier(st.sh(), &outp.seg, &binding, &start, &end)?", "pack_output_frame", 2)
    for edge,index in (("IN-C","0"),("OUT-C","l+1")):
        before(p, f'println!("PB-CLI verify | stage {edge} |',
               f'timing::phase_sample("stage", &({index}).to_string(), [0;6], t_stage.elapsed().as_secs_f64());')
    change(p, "let mut ph = timing::Phases::start();\n        let blk = blocks.block(k)?;",
           "let astra_verify_block = Instant::now();\n        let mut ph = timing::Phases::start();\n        let blk = blocks.block(k)?;")
    before(p, 'ph.report("verify", st.profile());',
           'timing::phase_sample("stage", &(k+1).to_string(), [0;6], astra_verify_block.elapsed().as_secs_f64());')
    measured(p, "NttTables::new(st.ntt_log())", "ntt_tables", 2)
    out = pb / "token_io/stage_out_c.rs"
    before(out, "let mut claims = pending_b;\n    #[cfg(test)]", "let astra_verify_boundary = std::time::Instant::now();")
    before(out, "// B_out: the last block's outgoing equality slot's claims",
           'super::super::timing::phase_sample("edge", "boundary_open", [0;6], astra_verify_boundary.elapsed().as_secs_f64());')

    wide = native / "wide"
    n = wide / "row_fold/native.rs"
    tiled_oracle = "launch_try_tiles(&mut encoded, size," in n.read_text()
    patch = (HERE / "cpu_timing.patch").read_text()
    if tiled_oracle:
        # The first four hunks time the old Oracle::commit. Keep the frozen
        # first-fold and tower hunks, and time the candidate's actual row loop.
        first_fold = patch.index("@@ -700,6 +709,7 @@")
        patch = "\n".join(patch.splitlines()[:2]) + "\n" + patch[first_fold:]
    subprocess.run(["patch","-p4"],input=patch,text=True,cwd=wide,check=True,stdout=subprocess.DEVNULL)
    change(n, "pads: impl Fn(usize) -> Fp,\n) -> Result<(), Error> {",
           "pads: impl Fn(usize) -> Fp,\n) -> Result<f64, Error> {")
    change(n, "    ntt.forward(out);\n    Ok(())", "    let t = std::time::Instant::now();\n    ntt.forward(out);\n    Ok(t.elapsed().as_secs_f64())")
    if tiled_oracle:
        instrument_tiled_oracle(n)
    else:
        before(n, "let mut mask_ms = 0.0;", "let mut ntt_s = 0.0;")
        change(n, "            encode(\n                codeword,", "            ntt_s += encode(\n                codeword,")
    measured(n, "encoded.resize(len, Fp::ZERO)", "alloc_{}")
    measured(n, "coset_powers(Fp::new(GENERATOR), size)", "coset_{}")
    measured(n, "hash_columns_keyed(&encoded, rows, size, tag.column_key())", "hash_{}")
    measured(n, "MerkleTree::build_keyed(leaves, tag.node_key())", "merkle_{}")
    for part in ("alloc","coset","hash","merkle"):
        change(n, part+'_{}|{:.9}", astra_timer', part+'_{:?}|{:.9}", shape.role, astra_timer')
    salt_start = "salts.resize_with(size, || coins.salt());" if tiled_oracle else "for leaf in &mut leaves {"
    before(n, salt_start, "let astra_salt = std::time::Instant::now();")
    before(n, "let tree = { let astra_timer", 'eprintln!("B6B-DETAIL|salt_{:?}|{:.9}", shape.role, astra_salt.elapsed().as_secs_f64());\n'
           '        eprintln!("B6B-DETAIL|ntt_{:?}|{:.9}", shape.role, ntt_s);')
    measured(n,"self\n            .switch\n            .pack(folded_source, &h.mask, || coins.extension())?", "switch_pack")

    tower = wide / "row_fold/native/tower.rs"
    for roots in ("a.root(), h.root()", "a_root, h_root"):
        measured(tower, f"claims.bind(&mut trial, {roots})?", "bind_claims")
    measured(tower, "self\n            .first\n            .replay_first(batch, parent, a_root, h_root, &proof.first)?", "verify_first_replay")
    # Isolate the adjacent batch; the prover has its own w2_batch timer.
    change(tower, "astra_value }\n            .batch_next(ntt)?;", "astra_value };\n        let b2 = b2.batch_next(ntt)?;")
    measured(tower, "b2.batch_next(ntt)?", "verify_w2_batch")
    measured(tower, "self\n            .second\n            .replay(&proof.first.w2_root, &b2, &proof.second, ntt)?", "verify_w3_replay")
    measured(tower, "self\n            .third\n            .replay(&proof.second.next_root, &b3, &proof.third, ntt)?", "verify_w4_replay")
    measured(tower, "verify_base(self.third.next, &proof.third.next_root, &b4, &proof.base)", "verify_base")

    bat = wide / "row_fold/native/bat.rs"
    bat_kernel = bat.with_name("bat_kernel.rs")
    if bat_kernel.exists():
        # Lane NTT durations overlap in the tiled implementation. The outer call
        # measures elapsed wall time for both lanes and the coset writeback.
        measured(bat_kernel, "ntt.forward(tile)", "batch_generator_ntt")
        measured(bat, "bat_kernel::generator_message(&mut weights[..n], &mut scratch, &draws.pairs, ntt, coset)",
                 "batch_generator_message")
        measured(bat, "bat_kernel::add_terms(&mut weights[..g.a.width], &terms)", "w2_add_terms")
    else:
        measured(bat, "ntt.forward(&mut scratch)", "batch_generator_ntt")
    measured(bat, "generator_weights(g.a, g.mask_words, g.w2, &draws, ntt)?", "w2_generator_weights")
    folds = wide / "row_fold.rs"
    before(folds, "let half = self.extent >> (prefix.len() + 1);", "let astra_round = std::time::Instant::now();")
    marker = 'eprintln!("B6B-DETAIL|first_batch_round|{:.9}", astra_round.elapsed().as_secs_f64());'
    if "zkp_core::kernel::launch_reduce(n_tiles, body" in folds.read_text():
        call = "zkp_core::kernel::launch_reduce(n_tiles, body, add_partials, [Fp2::ZERO; 3])"
        change(folds, call, "let out = " + call + ";\n            " + marker + "\n            out")
    else:
        change(folds, "        out\n    }\n\n    /// Evaluate the terminal linear functional",
               "        " + marker + "\n        out\n    }\n\n    /// Evaluate the terminal linear functional")
