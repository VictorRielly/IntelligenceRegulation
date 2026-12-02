//! `cargo zk cubecl`: the CubeCL spike's identity checks, `cargo run --release --manifest-path
//! ops/zkp-mvp/gpu-metal/cubecl-spike/Cargo.toml -- all` (builds first, then runs on the Apple GPU).
//! Needs about 12 GiB for the build and the Apple GPU for the run. The spike crate is standalone with its own target.

use zk60_checks::{cargo, finish, Expect, Run};

fn body(run: &mut Run) -> Result<(), String> {
    let manifest = run.repo.join("ops/zkp-mvp/gpu-metal/cubecl-spike/Cargo.toml");
    if !manifest.is_file() {
        return Err(format!("the CubeCL spike crate is not at {}", manifest.display()));
    }
    let manifest = manifest.to_string_lossy().into_owned();
    let cargo = cargo();
    run.step("build", "build", 12, 32, &[], &[&cargo, "build", "--release", "--manifest-path", &manifest], Expect::default())?;
    run.step("all", "gpu", 16, 32, &[], &[&cargo, "run", "--release", "--manifest-path", &manifest, "--", "all"], Expect::default())
}

fn main() {
    let mut run = Run::new("cubecl");
    let r = body(&mut run);
    finish(run, r)
}
