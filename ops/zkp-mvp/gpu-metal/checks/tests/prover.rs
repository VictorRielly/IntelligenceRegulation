//! `cargo zk prover`: the prover's full lib+bins suite with the GPU off, fixtures staged automatically.
//! Needs about 32 GiB of memory (guard class gpu, need 32, cap 64) and roughly 10 to 30 minutes after a first build.

use zk60_checks::{cargo, finish, Expect, Run};

fn body(run: &mut Run) -> Result<(), String> {
    let (manifest, fixtures, target) = run.stage_prover()?;
    let manifest = manifest.to_string_lossy().into_owned();
    let cargo = cargo();
    let target = target.to_string_lossy().into_owned();
    let tmp = run.dir.join("tmp").to_string_lossy().into_owned();
    let fixtures = fixtures.to_string_lossy().into_owned();
    let base = ["test", "--release", "--offline", "--locked", "-j", "8", "--manifest-path", &manifest, "--features", "gpu-metal", "--lib", "--bins"];

    let mut build: Vec<&str> = vec![&cargo];
    build.extend_from_slice(&base);
    build.push("--no-run");
    run.step("build", "build", 12, 32, &[("CARGO_TARGET_DIR", &target)], &build, Expect::default())?;

    let mut test: Vec<&str> = vec![&cargo];
    test.extend_from_slice(&base);
    test.extend_from_slice(&["--no-fail-fast", "--", "--test-threads=8"]);
    let env = [
        ("CARGO_TARGET_DIR", target.as_str()),
        ("HL_GPU", "0"),
        ("HL_GPU_REQUIRED", "0"),
        ("HL_PB_ORACLE", "0"),
        ("RAYON_NUM_THREADS", "8"),
        ("HL_R13_LOADER_FIXTURES", fixtures.as_str()),
        ("TMPDIR", tmp.as_str()),
    ];
    run.step("lib-bins", "gpu", 32, 64, &env, &test, Expect { min_passed: 1, text: None })
}

fn main() {
    let mut run = Run::new("prover");
    let r = body(&mut run);
    finish(run, r)
}
