"""Add elapsed clocks and Metal dispatch counters to a local copy of the classifier."""

import argparse
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
GPU = HERE.parents[2] / "ops/zkp-mvp/gpu-metal"

COUNTERS = """
// Benchmark-only snapshot of successful backend calls. No transcript or proof data.
pub(crate) fn phase_devices() -> [u64; 6] {
    let (commits, _, _) = crate::gpu::metal_stats();
    let (batches, rounds) = crate::gpu::metal_batch_stats();
    let (_, round_seconds) = crate::gpu::metal_sumcheck_stats();
    [commits, crate::gpu::fused_rs_calls_for_test(),
     crate::gpu::metal_sparse_fold_calls_for_test(), batches, rounds,
     (round_seconds * 1e9).round() as u64]
}
pub(crate) fn phase_sample(kind: &str, name: &str, before: [u64; 6], seconds: f64) {
    let end = phase_devices();
    let d: [u64; 6] = std::array::from_fn(|i| end[i] - before[i]);
    eprintln!("ASTRA-PHASE|{kind}|{name}|{seconds:.9}|{}|{}|{}|{}|{}|{}",
              d[0], d[1], d[2], d[3], d[4], d[5]);
}
"""


def edit(path, changes):
    code = path.read_text()
    for old, new, count in changes:
        if code.count(old) != count:
            raise ValueError(f"{path}: expected {count} occurrences of {old[:75]!r}")
        code = code.replace(old, new)
    path.write_text(code)


def endpoint_clocks(crate):
    io = crate / "src/private_block/token_io"
    for source, start, stop, label in (
        ("stage_in_c.rs", "let b_words: Vec<Fp> = b_plane.iter()",
         'protocol::absorb_root(tr, b"B", &b_owner.root()', "boundary_commit"),
        ("stage_out_c.rs", "let mut claims = pending_b;\n    claims.extend(ic);\n    let b_open",
         "Ok(OutCProved { seg:", "boundary_open"),
    ):
        edit(io / source, [
            (start, "let astra_edge = (std::time::Instant::now(), super::super::timing::phase_devices());\n    " + start, 1),
            (stop, f'super::super::timing::phase_sample("edge", "{label}", astra_edge.1, astra_edge.0.elapsed().as_secs_f64());\n    ' + stop, 1),
        ])


def clocks(crate):
    endpoint_clocks(crate)
    pb = crate / "src/private_block"
    edit(pb / "timing.rs", [
        ("struct Row {", COUNTERS + "\nstruct Row {", 1),
        ("    rows: Vec<Row>,", "    rows: Vec<Row>,\n    device_at: [u64; 6],", 1),
        ("tick: now, rows: Vec::new()", "tick: now, rows: Vec::new(), device_at: phase_devices()", 1),
        ("let secs = self.tick.elapsed().as_secs_f64();",
         """let secs = self.tick.elapsed().as_secs_f64();
        phase_sample(if slot.is_some() { "slot" } else { "block" }, label, self.device_at, secs);
        self.device_at = phase_devices();""", 1),
    ])
    run = pb / "token_io/classify_run.rs"
    edit(run, [
        ("let t0 = Instant::now();", "let stage_devices = timing::phase_devices();\n"
         "            let t0 = Instant::now();", 6),
        ("stats.prove_s.push(t0.elapsed().as_secs_f64());",
         """let stage_s = t0.elapsed().as_secs_f64();
            timing::phase_sample("stage", &stats.prove_s.len().to_string(), stage_devices, stage_s);
            stats.prove_s.push(stage_s);""", 6),
    ])


def prepare(dest, profile):
    dest.mkdir()
    for name in ("zkp-core", "private-block-kernel", "private-block-kernel-shaped"):
        (dest / name).symlink_to(GPU / name, target_is_directory=True)
    crate = dest / "hashline"
    crate.mkdir()
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(GPU / "hashline" / name, crate / name)
    for name in ("src", "examples"):
        shutil.copytree(GPU / "hashline" / name, crate / name)
    if profile == "b1":
        with (HERE / "boundary_profile.patch").open("rb") as patch:
            subprocess.run(["patch", "--batch", "-p5"], cwd=crate, stdin=patch,
                           stdout=subprocess.DEVNULL, check=True)
    clocks(crate)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("profile", choices=("r2", "b1", "clocks-only"))
    args = parser.parse_args()
    if args.profile == "clocks-only":
        clocks(args.destination.resolve(strict=True))
    else:
        prepare(args.destination.resolve(), args.profile)
