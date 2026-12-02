//! `cargo zk lean`: the Lean whole-tree build plus an axioms check on the J modules (`formal/ZK60Formal/B6b*.lean`,
//! `J*.lean`): only `propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`, no
//! `axiom` declared in the module). Needs `lake` on PATH (toolchain pinned in `formal/lean-toolchain`), about
//! 24 GiB of memory, and from a few minutes (warm `formal/.lake`) to about an hour (cold, Mathlib included).

use std::fs;
use zk60_checks::{finish, Expect, Run};

fn body(run: &mut Run) -> Result<(), String> {
    let formal = run.repo.join("formal");
    let formal_s = formal.to_string_lossy().into_owned();

    // The J modules: B6b*.lean and J*.lean under formal/ZK60Formal.
    let mut mods: Vec<String> = Vec::new();
    for e in fs::read_dir(formal.join("ZK60Formal")).map_err(|e| format!("read formal/ZK60Formal: {e}"))? {
        let name = e.map_err(|e| e.to_string())?.file_name().to_string_lossy().into_owned();
        if let Some(stem) = name.strip_suffix(".lean") {
            if stem.starts_with("B6b") || stem.starts_with('J') {
                mods.push(format!("ZK60Formal.{stem}"));
            }
        }
    }
    mods.sort();
    if mods.is_empty() {
        return Err("no B6b*.lean / J*.lean modules found under formal/ZK60Formal".into());
    }
    println!("zk lean: {} J modules: {}", mods.len(), mods.join(" "));

    // The whole tree, plus every J module by name (a module the root file does not import is built too).
    let mut build: Vec<&str> = vec!["lake", "-d", &formal_s, "build", "ZK60Formal"];
    build.extend(mods.iter().map(String::as_str));
    run.step("build", "build", 24, 64, &[("LEAN_NUM_THREADS", "8")], &build, Expect { min_passed: 0, text: Some("Build completed successfully") })?;

    // The axioms check: one Lean file, generated here, run by `lake env lean` against the built tree.
    let mut src = String::from("import Lean\n");
    for m in &mods {
        src.push_str(&format!("import {m}\n"));
    }
    src.push('\n');
    src.push_str(include_str!("../lean/axioms_body.lean"));
    let list: Vec<String> = mods.iter().map(|m| format!("`{m}")).collect();
    src.push_str(&format!("\n#eval checkAxioms [{}]\n", list.join(", ")));
    let file = run.dir.join("axioms_check.lean");
    fs::write(&file, src).map_err(|e| format!("write {}: {e}", file.display()))?;
    let file_s = file.to_string_lossy().into_owned();
    run.step("axioms", "build", 8, 32, &[("LEAN_NUM_THREADS", "8")], &["lake", "-d", &formal_s, "env", "lean", &file_s], Expect { min_passed: 0, text: Some("AXIOMS OK") })
}

fn main() {
    let mut run = Run::new("lean");
    let r = body(&mut run);
    finish(run, r)
}
