//! Shared plumbing for the check suites (std only).
//!
//! Every heavy step goes through `scripts/zk60_resource_guard.py run` (the leaf command is guarded; this crate
//! never wraps a script that guards its own steps). Logs and guard JSON go to a folder under the system temporary
//! directory, outside the repository; its path is printed first.
//!
//! Environment overrides (all optional):
//! - `ZK60_REPO`: the repository root (default: four levels above this crate). Use it, for example, to run the Lean
//!   suite from a checkout that already holds the built `formal/.lake`.
//! - `ZK60_CHECKS_TARGET_DIR`: the cargo target directory for the staged prover tree (default: a folder next to
//!   the logs, kept between runs so a second run is incremental).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

pub const GUARD_MAX_SECS: &str = "5400";
pub const GUARD_WAIT_SECS: &str = "3600";

/// The repository root.
pub fn repo_root() -> PathBuf {
    if let Some(p) = std::env::var_os("ZK60_REPO") {
        return PathBuf::from(p);
    }
    Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(4).expect("checks crate sits four levels below the repository root").to_path_buf()
}

/// The cargo that is running this suite (so nested builds use the same toolchain).
pub fn cargo() -> String {
    std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string())
}

fn tmp_root() -> PathBuf {
    std::env::temp_dir().join("zk60-checks")
}

/// What one guarded step must show in its log to count as a pass (the exit code is always required to be 0).
#[derive(Default, Clone, Copy)]
pub struct Expect<'a> {
    /// At least this many tests passed in total (sum of the `test result: ok. N passed` lines); guards against a
    /// filter that matches nothing and so "passes" with zero tests.
    pub min_passed: u32,
    /// A line containing this text must appear in the log.
    pub text: Option<&'a str>,
}

pub struct Outcome {
    pub label: String,
    pub run_id: String,
    pub passed: u32,
    /// lines the step printed as its own result (ending in "PASS" or containing "-> EQUAL"), for steps that are
    /// not cargo test runs (the CubeCL spike prints these instead of `test result:` lines)
    pub own_results: u32,
    pub log: PathBuf,
}

pub struct Run {
    pub suite: &'static str,
    pub repo: PathBuf,
    pub dir: PathBuf,
    pub outcomes: Vec<Outcome>,
}

impl Run {
    pub fn new(suite: &'static str) -> Run {
        let repo = repo_root();
        let secs = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
        let dir = tmp_root().join(format!("{suite}-{secs}-{}", std::process::id()));
        fs::create_dir_all(dir.join("tmp")).expect("create the run folder");
        println!("zk {suite}: repository {}", repo.display());
        println!("zk {suite}: logs and guard JSON in {}", dir.display());
        Run { suite, repo, dir, outcomes: Vec::new() }
    }

    pub fn guard_script(&self) -> PathBuf {
        self.repo.join("scripts/zk60_resource_guard.py")
    }

    /// Run one command through the guard. `env` is applied with `/usr/bin/env` inside the guard.
    pub fn step(&mut self, label: &str, class: &str, need_gib: u32, cap_gib: u32, env: &[(&str, &str)], cmd: &[&str], expect: Expect) -> Result<(), String> {
        let full = format!("zk-{}-{label}", self.suite);
        let json = self.dir.join(format!("{label}.guard.json"));
        let log = self.dir.join(format!("{label}.log"));
        let _ = fs::remove_file(&json);
        let _ = fs::remove_file(&log);
        println!("\n== {full} (class {class}, need {need_gib} GiB, cap {cap_gib} GiB) ==");
        let mut c = Command::new("python3");
        c.arg(self.guard_script())
            .args(["run", "--class", class, "--label", &full])
            .args(["--need-gib", &need_gib.to_string(), "--cap-gib", &cap_gib.to_string()])
            .args(["--max-secs", GUARD_MAX_SECS, "--wait-secs", GUARD_WAIT_SECS])
            .arg("--result-json")
            .arg(&json)
            .arg("--log")
            .arg(&log)
            .arg("--");
        if !env.is_empty() {
            c.arg("/usr/bin/env");
            for (k, v) in env {
                c.arg(format!("{k}={v}"));
            }
        }
        c.args(cmd).current_dir(&self.repo);
        let status = c.status().map_err(|e| format!("could not start the guard (python3 {}): {e}", self.guard_script().display()))?;
        let log_text = fs::read_to_string(&log).unwrap_or_default();
        let run_id = fs::read_to_string(&json).ok().and_then(|j| json_str(&j, "run_id")).unwrap_or_else(|| "none".to_string());
        let mut passed = 0u32;
        let mut own_results = 0u32;
        for line in log_text.lines() {
            if line.trim_end().ends_with("PASS") || line.contains("-> EQUAL") {
                own_results += 1;
            }
            if line.starts_with("test result") || line.contains("AXIOMS OK") || line.contains("Build completed successfully") {
                println!("   {line}");
            }
            if let Some(rest) = line.strip_prefix("test result: ok. ") {
                passed += rest.split_whitespace().next().and_then(|n| n.parse::<u32>().ok()).unwrap_or(0);
            }
        }
        let mut problem = None;
        if !status.success() {
            problem = Some(format!("the guard run exited with {status} (run id {run_id})"));
        } else if passed < expect.min_passed {
            problem = Some(format!("only {passed} tests passed in the log, expected at least {} (run id {run_id})", expect.min_passed));
        } else if let Some(t) = expect.text {
            if !log_text.lines().any(|l| l.contains(t)) {
                problem = Some(format!("the log does not contain \"{t}\" (run id {run_id})"));
            }
        }
        if let Some(p) = problem {
            println!("   last lines of {}:", log.display());
            let lines: Vec<&str> = log_text.lines().collect();
            for l in &lines[lines.len().saturating_sub(40)..] {
                println!("   | {l}");
            }
            self.summary();
            return Err(format!("step {full} FAILED: {p}"));
        }
        println!("   step {full} ok, guard run id {run_id}, {}", result_text(passed, own_results));
        self.outcomes.push(Outcome { label: full, run_id, passed, own_results, log });
        Ok(())
    }

    pub fn summary(&self) {
        println!("\nzk {}: steps run (logs in {})", self.suite, self.dir.display());
        for o in &self.outcomes {
            println!("   {:<28} guard run {}  {}", o.label, o.run_id, result_text(o.passed, o.own_results));
        }
    }

    /// Copy the native prover tree into a stable staging folder outside the repository (so staging the fixtures
    /// never adds untracked files to the checkout) and stage the suite fixtures there. Returns
    /// (hashline manifest in the staged tree, fixture folder, cargo target dir).
    pub fn stage_prover(&self) -> Result<(PathBuf, PathBuf, PathBuf), String> {
        let stage = tmp_root().join("stage");
        let native_src = self.repo.join("ops/zkp-mvp/gpu-metal");
        let native = stage.join("ops/zkp-mvp/gpu-metal");
        fs::create_dir_all(&native).map_err(|e| format!("create {}: {e}", native.display()))?;
        let mut src = native_src.into_os_string();
        src.push("/");
        let mut dst = native.clone().into_os_string();
        dst.push("/");
        println!("\n== staging the prover tree in {} ==", stage.display());
        let st = Command::new("rsync")
            .args(["-a", "--delete", "--exclude", "target/", "--exclude", "target-*/", "--exclude", ".DS_Store"])
            .arg(&src)
            .arg(&dst)
            .status()
            .map_err(|e| format!("could not run rsync: {e}"))?;
        if !st.success() {
            return Err(format!("rsync exited with {st}"));
        }
        let out = Command::new("python3")
            .arg("-I")
            .arg(self.repo.join("scripts/zk60_stage_suite_fixtures.py"))
            .arg(&self.repo)
            .arg(&native)
            .arg(self.dir.join("work"))
            .output()
            .map_err(|e| format!("could not run the fixture staging script: {e}"))?;
        if !out.status.success() {
            return Err(format!("fixture staging failed:\n{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)));
        }
        let text = String::from_utf8_lossy(&out.stdout);
        let fixtures = PathBuf::from(text.lines().last().unwrap_or("").trim());
        if !fixtures.is_dir() {
            return Err(format!("the staging script did not print a fixture folder: {text}"));
        }
        println!("   fixtures: {}", fixtures.display());
        let target = std::env::var_os("ZK60_CHECKS_TARGET_DIR").map(PathBuf::from).unwrap_or_else(|| tmp_root().join("target"));
        println!("   cargo target dir: {}", target.display());
        Ok((native.join("hashline/Cargo.toml"), fixtures, target))
    }
}

/// How a step's result reads: the cargo test count when there is one, else the step's own PASS / EQUAL lines,
/// else just "ok" (the exit code was already required to be 0).
fn result_text(passed: u32, own_results: u32) -> String {
    if passed > 0 {
        format!("{passed} tests passed")
    } else if own_results > 0 {
        format!("ok, {own_results} PASS/EQUAL result lines")
    } else {
        "ok".to_string()
    }
}

/// Plain-text lookup of a string field in the guard's JSON record (no JSON dependency).
fn json_str(json: &str, key: &str) -> Option<String> {
    let pat = format!("\"{key}\": \"");
    let start = json.find(&pat)? + pat.len();
    let end = json[start..].find('"')?;
    Some(json[start..start + end].to_string())
}

/// Run a suite body and exit with a non-zero status on error (the harness is `harness = false`).
pub fn finish(run: Run, result: Result<(), String>) -> ! {
    match result {
        Ok(()) => {
            run.summary();
            println!("\nzk {}: PASSED", run.suite);
            std::process::exit(0)
        }
        Err(e) => {
            eprintln!("\nzk {}: FAILED: {e}", run.suite);
            std::process::exit(1)
        }
    }
}
