//! `cargo zk`: lists the check suites. `cargo zk <suite>` runs one, `cargo zk all` runs them in table order and
//! stops at the first failure. See the "Testing" section of README.md.
//!
//! To add a suite: write a function like `cubecl` below and add one line to `SUITES`.

mod run;
mod lean_corpus;
mod lean_gates;
mod lean_hypotheses;
mod lean_source;

use run::{cargo, Expect, Guard, Run, JOBS};
use std::{ffi::OsStr, fs};

/// Only the exact opt-out value disables the advisory scan.
fn lean_advisory_enabled(value: Option<&OsStr>) -> bool {
    value != Some(OsStr::new("0"))
}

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
    Suite { name: "lean", about: "the whole Lean build, placeholder and name scans, component witnesses, and axioms (24 GiB, minutes to an hour)", needs: &["lake"], metal: false, run: lean },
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

/// Lean source placeholders, independent declaration exports, owned typed
/// component witnesses, and the existing compiled axioms gate.
fn lean(run: &mut Run) -> Result<(), String> {
    let formal = run.repo.join("formal");
    let formal_s = formal.to_string_lossy().into_owned();
    let files = lean_source::check_and_discover(&formal.join("ZK60Formal"))?;
    println!("zk lean source: {} source modules (no Lean placeholders)", files.len());

    // Preserve the J/import-closure gate, and add all new Lib components.
    let mut todo: Vec<String> = files.keys().filter(|module| {
        let s = module.trim_start_matches("ZK60Formal.");
        s.starts_with("B6b") || s.starts_with('J') || s.starts_with("Lib.")
            || ["FSPath", "CodeHandoff", "ExecCompose", "CountW16"].iter().any(|p| s.starts_with(p))
    }).cloned().collect();
    if todo.is_empty() {
        return Err("no B6b*.lean / J*.lean modules found under formal/ZK60Formal".into());
    }
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    while let Some(module) = todo.pop() {
        if !seen.insert(module.clone()) {
            continue;
        }
        todo.extend(files[&module].imports.iter().filter(|m| files.contains_key(*m)).cloned());
    }
    let mods: Vec<String> = seen.into_iter().collect();
    let all_modules: Vec<String> = files.keys().cloned().collect();
    let corpora = lean_corpus::stage(&run.repo, &run.dir, &files)?;
    println!("zk lean: {} modules in the axioms scope (J, Lib, and their imports)", mods.len());

    let mut build = vec!["lake", "-d", &formal_s, "build"];
    // Include unimported modules too. The explicitly listed data-dependent
    // corpus has its own fresh build or declaration-only metadata build.
    build.extend(all_modules.iter().filter(|m| !corpora.contains_key(*m)).map(String::as_str));
    let env = [("LEAN_NUM_THREADS", JOBS)];
    let built = Expect { text: Some("Build completed successfully"), echo: &["Build completed successfully"], ..Expect::default() };
    run.step("build", LEAN_BUILD, &env, &build, built)?;
    for (module, corpus) in &corpora {
        let flavor = if corpus.declarations_only { "declarations" } else { "eval" };
        let label = format!("corpus-{module}-{flavor}");
        let root = format!("--root={}", corpus.root.display());
        let object = corpus.object.to_str().ok_or("Lean corpus object path is not UTF-8")?;
        let source = corpus.source.to_str().ok_or("Lean corpus source path is not UTF-8")?;
        let source_metadata = corpus.object.with_extension("ilean");
        let metadata = source_metadata.to_str().ok_or("Lean corpus source metadata path is not UTF-8")?;
        run.step(&label, LEAN_CHECK, &env, &[
            "lake", "-d", &formal_s, "env", "lean", &root, "-o", object, "-i", metadata, source,
        ], Expect::default())?;
        for output in [&corpus.object, &source_metadata] {
            if !output.is_file() {
                return Err(format!("Lean corpus did not produce {}", output.display()));
            }
        }
    }

    // Read each object's own exported name list, not an imported merged
    // environment. Batch the process to bound retained compacted mappings.
    let names_file = run.dir.join("lean-names.lean");
    fs::write(&names_file, include_str!("../lean/names.lean"))
        .map_err(|e| format!("write {}: {e}", names_file.display()))?;
    let names_s = names_file.to_string_lossy().into_owned();
    let names_ok = Expect { text: Some("ZKLEAN NAMES OK"), echo: &["ZKLEAN NAMES OK"], ..Expect::default() };
    let mut declarations = lean_gates::Declarations::default();
    for (n, batch) in all_modules.chunks(64).enumerate() {
        let label = format!("names-{:02}", n + 1);
        let mut command = vec!["lake", "-d", &formal_s, "env", "lean", "--run", &names_s];
        let args = batch.iter().map(|module| {
            if let Some(corpus) = corpora.get(module) {
                let path = corpus.object.to_str().filter(|s| !s.contains('\t')).ok_or("cannot encode Lean corpus object path")?;
                Ok(format!("{module}\t{path}"))
            } else {
                Ok(module.clone())
            }
        }).collect::<Result<Vec<_>, String>>()?;
        command.extend(args.iter().map(String::as_str));
        run.step(&label, LEAN_CHECK, &env, &command, names_ok)?;
        declarations.read_batch(&run.dir.join(format!("{label}.log")), batch)?;
    }
    let witnesses = declarations.check(&files, &run.dir.join("lean-base-name-collisions.tsv"))?;
    if witnesses.is_empty() {
        println!("zk lean non-vacuity: no Lib component modules yet");
    } else {
        let witness_file = run.dir.join("lean-witnesses.lean");
        fs::write(&witness_file, lean_gates::witness_driver(&witnesses))
            .map_err(|e| format!("write {}: {e}", witness_file.display()))?;
        let witness_s = witness_file.to_string_lossy().into_owned();
        let witness_ok = Expect { text: Some("ZKLEAN NONVACUITY OK"), echo: &["ZKLEAN NONVACUITY OK"], ..Expect::default() };
        run.step("nonvacuity", LEAN_CHECK, &env, &["lake", "-d", &formal_s, "env", "lean", &witness_s], witness_ok)?;
    }

    let checked = Expect { text: Some("AXIOMS OK"), echo: &["AXIOMS OK"], ..Expect::default() };
    let plain: Vec<String> = mods.iter().filter(|m| !files[*m].declares_main).cloned().collect();
    let mut groups = vec![("axioms".to_string(), plain)];
    groups.extend(mods.into_iter().filter(|m| files[m].declares_main).map(|m| {
        (format!("axioms-{}", m.trim_start_matches("ZK60Formal.").replace('.', "-")), vec![m])
    }));
    for (label, group) in groups {
        let imports: String = group.iter().map(|m| format!("import {m}\n")).collect();
        let list: Vec<String> = group.iter().map(|m| format!("`{m}")).collect();
        let src = format!("import Lean\n{imports}\n{}\n#eval checkAxioms [{}]\n", include_str!("../lean/axioms_body.lean"), list.join(", "));
        let file = run.dir.join(format!("{label}.lean"));
        fs::write(&file, src).map_err(|e| format!("write {}: {e}", file.display()))?;
        let file_s = file.to_string_lossy().into_owned();
        run.step(&label, LEAN_CHECK, &env, &["lake", "-d", &formal_s, "env", "lean", &file_s], checked)?;
    }
    if lean_advisory_enabled(std::env::var_os("ZK60_LEAN_ADVISORY").as_deref()) {
        lean_hypotheses::advisory(run, LEAN_CHECK, &formal_s, &files, &corpora);
    } else {
        println!("zk lean: hypothesis advisory skipped (ZK60_LEAN_ADVISORY=0)");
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_advisory_is_on_unless_value_is_exactly_zero() {
        assert!(lean_advisory_enabled(None));
        for value in ["", "1", "false", "00", " 0", "0 "] {
            assert!(lean_advisory_enabled(Some(OsStr::new(value))), "{value:?}");
        }
        assert!(!lean_advisory_enabled(Some(OsStr::new("0"))));
    }
}
