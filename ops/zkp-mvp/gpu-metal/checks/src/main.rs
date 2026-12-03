//! `cargo zk`: lists the check suites. `cargo zk <suite>` runs one, `cargo zk all` runs them in table order and
//! stops at the first failure. See the "Testing" section of README.md.
//!
//! To add a suite: write a function like `cubecl` below and add one line to `SUITES`.

mod run;

use run::{cargo, Expect, Guard, Run, JOBS};
use std::fs;

struct Suite {
    name: &'static str,
    about: &'static str,
    /// Programs that must be on PATH (`python3` always must be), checked before anything is queued.
    needs: &'static [&'static str],
    /// Needs the Apple GPU, so macOS.
    metal: bool,
    run: fn(&mut Run) -> Result<(), String>,
}

const SUITES: &[Suite] = &[
    Suite { name: "prover", about: "the prover's full lib+bins suite, GPU off, fixtures staged (32 GiB, 10-30 min)", needs: &["rsync"], metal: false, run: prover },
    Suite { name: "gpu", about: "the GPU-on byte-identity tests on the Apple GPU (16 GiB, 10-30 min)", needs: &["rsync"], metal: true, run: gpu },
    Suite { name: "lean", about: "the Lean whole-tree build plus an axioms check on the J modules, the generic modules they build on and every module they import (24 GiB, minutes to an hour)", needs: &["lake"], metal: false, run: lean },
    Suite { name: "cubecl", about: "the CubeCL spike's identity checks on the Apple GPU (12 GiB to build)", needs: &[], metal: true, run: cubecl },
];

// Guard presets: class, memory the step needs free, memory cap.
const BUILD: Guard = Guard { class: "build", need_gib: 12, cap_gib: 32 };
const GPU: Guard = Guard { class: "gpu", need_gib: 16, cap_gib: 32 };
// The CPU suite is guarded as class `gpu`, as the project's own gates run it: it takes the heavy lock and 32 GiB.
const PROVER: Guard = Guard { class: "gpu", need_gib: 32, cap_gib: 64 };
const LEAN_BUILD: Guard = Guard { class: "build", need_gib: 24, cap_gib: 64 };
const LEAN_CHECK: Guard = Guard { class: "build", need_gib: 8, cap_gib: 32 };

/// `cargo test` result lines, for the suites that run cargo tests.
const TEST_RESULT: &[&str] = &["test result"];

fn prover(run: &mut Run) -> Result<(), String> {
    let tree = run.stage_prover(true)?;
    let cargo = cargo();
    run.step("build", BUILD, &tree.env(&[]), &tree.cargo_test(&cargo, &["--lib", "--bins", "--no-run"]), Expect::default())?;
    let threads = format!("--test-threads={JOBS}");
    let env = tree.env(&[("HL_GPU", "0"), ("HL_GPU_REQUIRED", "0"), ("HL_PB_ORACLE", "0"), ("HL_R13_LOADER_FIXTURES", &tree.fixtures)]);
    let cmd = tree.cargo_test(&cargo, &["--lib", "--bins", "--no-fail-fast", "--", &threads]);
    run.step("lib-bins", PROVER, &env, &cmd, Expect { min_passed: 1000, echo: TEST_RESULT, ..Expect::default() })
}

/// The `hashline` lib tests that switch process-wide GPU hooks, so each runs alone, by name (all in
/// `private_block/w16r2_tests.rs`).
const GPU_LIB_TESTS: [&str; 5] = [
    "private_block::w16r2_tests::open_fast_w16r2_rung_golden",
    "private_block::w16r2_tests::open_fast_all_call_sites_byte_identical",
    "private_block::w16r2_tests::sparse_fold_device_equals_per_term_fold_word_for_word",
    "private_block::w16r2_tests::sparse_fold_w16r2_rung_golden",
    "private_block::w16r2_tests::sparse_fold_reg8_matches_reference_all_shapes",
];

fn gpu(run: &mut Run) -> Result<(), String> {
    let tree = run.stage_prover(false)?;
    let cargo = cargo();
    run.step("build", BUILD, &tree.env(&[]), &tree.cargo_test(&cargo, &["--lib", "--test", "zk60_metal_commit", "--no-run"]), Expect::default())?;
    let env = tree.env(&[("HL_GPU", "1"), ("HL_GPU_REQUIRED", "1")]);
    let one = Expect { min_passed: 1, echo: TEST_RESULT, ..Expect::default() };
    for name in GPU_LIB_TESTS {
        let short = name.rsplit("::").next().unwrap_or(name);
        run.step(short, GPU, &env, &tree.cargo_test(&cargo, &["--lib", "--", "--ignored", "--exact", name, "--test-threads=1"]), one)?;
    }
    let many = Expect { min_passed: 8, ..one };
    run.step("zk60_metal_commit", GPU, &env, &tree.cargo_test(&cargo, &["--test", "zk60_metal_commit", "--", "--test-threads=1"]), many)
}

/// Lean: `lake build` of the whole tree plus every checked module by name, then a generated file that prints the axioms
/// each checked module (the J modules, the generic modules they build on, and the import closure) depends on (only `propext`, `Classical.choice`, `Quot.sound` are allowed). Modules that define
/// `main` (the corpus checkers) cannot be imported together, so each gets its own axioms file.
fn lean(run: &mut Run) -> Result<(), String> {
    let formal = run.repo.join("formal");
    let formal_s = formal.to_string_lossy().into_owned();

    // The modules whose axioms are checked: the J modules (B6b*.lean, J*.lean), the generic modules the J chain is built
    // on (FSPath*, CodeHandoff*, ExecCompose*, CountW16*), and every module they import under formal/ZK60Formal (the
    // import closure), so a lemma the J chain uses is checked wherever it lives.
    let dir = formal.join("ZK60Formal");
    let seed = |s: &str| {
        s.starts_with("B6b") || s.starts_with('J') || ["FSPath", "CodeHandoff", "ExecCompose", "CountW16"].iter().any(|p| s.starts_with(p))
    };
    let mut todo: Vec<String> = Vec::new();
    for e in fs::read_dir(&dir).map_err(|e| format!("read formal/ZK60Formal: {e}"))? {
        let name = e.map_err(|e| e.to_string())?.file_name().to_string_lossy().into_owned();
        if let Some(stem) = name.strip_suffix(".lean").filter(|s| seed(s)) {
            todo.push(stem.to_string());
        }
    }
    // The D102 component library (formal/ZK60Formal/Lib/, any depth): every module is checked.
    let mut lib_dirs = vec![(dir.join("Lib"), "Lib".to_string())];
    while let Some((d, prefix)) = lib_dirs.pop() {
        let Ok(rd) = fs::read_dir(&d) else { continue };
        for e in rd {
            let e = e.map_err(|e| e.to_string())?;
            let name = e.file_name().to_string_lossy().into_owned();
            if e.path().is_dir() {
                lib_dirs.push((e.path(), format!("{prefix}.{name}")));
            } else if let Some(stem) = name.strip_suffix(".lean") {
                todo.push(format!("{prefix}.{stem}"));
            }
        }
    }
    if todo.is_empty() {
        return Err("no B6b*.lean / J*.lean modules found under formal/ZK60Formal".into());
    }
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut with_main: Vec<String> = Vec::new();
    while let Some(stem) = todo.pop() {
        if !seen.insert(stem.clone()) {
            continue;
        }
        let path = dir.join(format!("{}.lean", stem.replace('.', "/")));
        let text = fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        if text.contains("\ndef main ") {
            with_main.push(format!("ZK60Formal.{stem}"));
        }
        // Every module an `import` line names (one line may name several).
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("import ") {
                for m in rest.split_whitespace().filter_map(|t| t.strip_prefix("ZK60Formal.")) {
                    if dir.join(format!("{}.lean", m.replace('.', "/"))).is_file() {
                        todo.push(m.to_string());
                    }
                }
            }
        }
    }
    let mods: Vec<String> = seen.iter().map(|s| format!("ZK60Formal.{s}")).collect();
    println!("zk lean: {} modules (the J modules, the generic modules they build on, and their imports)", mods.len());

    let mut build = vec!["lake", "-d", &formal_s, "build", "ZK60Formal"];
    build.extend(mods.iter().map(String::as_str));
    let env = [("LEAN_NUM_THREADS", JOBS)];
    let built = Expect { text: Some("Build completed successfully"), echo: &["Build completed successfully"], ..Expect::default() };
    run.step("build", LEAN_BUILD, &env, &build, built)?;

    let checked = Expect { text: Some("AXIOMS OK"), echo: &["AXIOMS OK"], ..Expect::default() };
    let plain: Vec<String> = mods.iter().filter(|m| !with_main.contains(m)).cloned().collect();
    let mut groups = vec![("axioms".to_string(), plain)];
    groups.extend(with_main.into_iter().map(|m| (format!("axioms-{}", m.rsplit('.').next().unwrap_or(&m)), vec![m])));
    for (label, group) in groups {
        let imports: String = group.iter().map(|m| format!("import {m}\n")).collect();
        let list: Vec<String> = group.iter().map(|m| format!("`{m}")).collect();
        let src = format!("import Lean\n{imports}\n{}\n#eval checkAxioms [{}]\n", include_str!("../lean/axioms_body.lean"), list.join(", "));
        let file = run.dir.join(format!("{label}.lean"));
        fs::write(&file, src).map_err(|e| format!("write {}: {e}", file.display()))?;
        let file_s = file.to_string_lossy().into_owned();
        run.step(&label, LEAN_CHECK, &env, &["lake", "-d", &formal_s, "env", "lean", &file_s], checked)?;
    }
    Ok(())
}

/// The CubeCL spike (a standalone crate with its own target): build, then `-- all` on the Apple GPU.
fn cubecl(run: &mut Run) -> Result<(), String> {
    let manifest = run.repo.join("ops/zkp-mvp/gpu-metal/cubecl-spike/Cargo.toml");
    if !manifest.is_file() {
        return Err(format!("the CubeCL spike crate is not at {}", manifest.display()));
    }
    let manifest = manifest.to_string_lossy().into_owned();
    let cargo = cargo();
    let flags = ["--release", "--locked", "--offline", "--manifest-path", &manifest];
    run.step("build", BUILD, &[], &[&[cargo.as_str(), "build"][..], &flags].concat(), Expect::default())?;
    // The spike ends with one `== all: probe PASS, identity PASS, ...` line.
    let passes = Expect { text: Some("identity: PASS"), echo: &["== all:"], ..Expect::default() };
    run.step("all", GPU, &[], &[&[cargo.as_str(), "run"][..], &flags, &["--", "all"]].concat(), passes)
}

fn list() {
    println!("usage: cargo zk <suite>   (from the repository root)\n");
    for s in SUITES {
        println!("  {:<8} {}", s.name, s.about);
    }
    println!("  {:<8} every suite above, in that order, stopping at the first failure", "all");
}

/// Check the tools before anything is queued, so a missing one fails now rather than after a long wait.
fn preflight(suites: &[&Suite]) -> Result<(), String> {
    let on_path = |tool: &str| std::env::var_os("PATH").is_some_and(|p| std::env::split_paths(&p).any(|d| d.join(tool).is_file()));
    let tools = suites.iter().flat_map(|s| s.needs.iter().copied()).chain(["python3"]);
    for tool in tools {
        if !on_path(tool) {
            return Err(format!("`{tool}` is not on PATH; install it first (see \"Testing\" in README.md)"));
        }
    }
    if !cfg!(target_os = "macos") && suites.iter().any(|s| s.metal) {
        return Err(format!("the {} suite needs macOS with Metal", suites.iter().find(|s| s.metal).map_or("", |s| s.name)));
    }
    Ok(())
}

fn main() {
    let arg = std::env::args().nth(1);
    let chosen: Vec<&Suite> = match arg.as_deref() {
        None | Some("list" | "-h" | "--help") => return list(),
        Some("all") => SUITES.iter().collect(),
        Some(name) => match SUITES.iter().find(|s| s.name == name) {
            Some(s) => vec![s],
            None => {
                eprintln!("zk: no suite named `{name}`\n");
                list();
                std::process::exit(2)
            }
        },
    };
    let name = arg.unwrap_or_default();
    if let Err(e) = preflight(&chosen) {
        eprintln!("zk {name}: {e}");
        std::process::exit(1)
    }
    let mut run = Run::new(&name);
    let result = chosen.iter().try_for_each(|s| {
        run.suite = s.name;
        (s.run)(&mut run)
    });
    run.summary();
    match result {
        Ok(()) => println!("\nzk {name}: PASSED"),
        Err(e) => {
            eprintln!("\nzk {name}: FAILED: {e}");
            std::process::exit(1)
        }
    }
}
