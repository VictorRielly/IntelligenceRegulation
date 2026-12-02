//! `cargo zk gpu`: the GPU-on byte-identity tests. Needs the Apple GPU (Metal), about 16 GiB of memory and
//! 10 to 30 minutes. It runs, one process each, the five `#[ignore]`d `open_fast_*` / `sparse_fold_*` tests in the
//! `hashline` lib (they switch process-wide GPU hooks, so each runs alone by name), then `--test zk60_metal_commit`.

use zk60_checks::{cargo, finish, Expect, Run};

/// Full paths of the `hashline` lib tests (found by grepping `hashline/src`, all in `private_block/w16r2_tests.rs`).
const LIB_TESTS: [&str; 5] = [
    "private_block::w16r2_tests::open_fast_w16r2_rung_golden",
    "private_block::w16r2_tests::open_fast_all_call_sites_byte_identical",
    "private_block::w16r2_tests::sparse_fold_device_equals_per_term_fold_word_for_word",
    "private_block::w16r2_tests::sparse_fold_w16r2_rung_golden",
    "private_block::w16r2_tests::sparse_fold_reg8_matches_reference_all_shapes",
];

fn body(run: &mut Run) -> Result<(), String> {
    let (manifest, _fixtures, target) = run.stage_prover()?;
    let manifest = manifest.to_string_lossy().into_owned();
    let cargo = cargo();
    let target = target.to_string_lossy().into_owned();
    let tmp = run.dir.join("tmp").to_string_lossy().into_owned();
    let base = ["test", "--release", "--offline", "--locked", "-j", "8", "--manifest-path", &manifest, "--features", "gpu-metal"];

    let mut build: Vec<&str> = vec![&cargo];
    build.extend_from_slice(&base);
    build.extend_from_slice(&["--lib", "--test", "zk60_metal_commit", "--no-run"]);
    run.step("build", "build", 12, 32, &[("CARGO_TARGET_DIR", &target)], &build, Expect::default())?;

    let env = [
        ("CARGO_TARGET_DIR", target.as_str()),
        ("HL_GPU", "1"),
        ("HL_GPU_REQUIRED", "1"),
        ("RAYON_NUM_THREADS", "8"),
        ("TMPDIR", tmp.as_str()),
    ];
    for name in LIB_TESTS {
        let short = name.rsplit("::").next().unwrap_or(name);
        let mut c: Vec<&str> = vec![&cargo];
        c.extend_from_slice(&base);
        c.extend_from_slice(&["--lib", "--", "--ignored", "--exact", name, "--test-threads=1"]);
        run.step(short, "gpu", 16, 32, &env, &c, Expect { min_passed: 1, text: None })?;
    }

    let mut c: Vec<&str> = vec![&cargo];
    c.extend_from_slice(&base);
    c.extend_from_slice(&["--test", "zk60_metal_commit", "--", "--test-threads=1"]);
    run.step("zk60_metal_commit", "gpu", 16, 32, &env, &c, Expect { min_passed: 2, text: None })
}

fn main() {
    let mut run = Run::new("gpu");
    let r = body(&mut run);
    finish(run, r)
}
