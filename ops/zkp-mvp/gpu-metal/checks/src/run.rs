//! The plumbing the suites share (std only): run one command through the resource guard, check its result, stage
//! a copy of the prover tree.
//!
//! Every heavy step goes through `scripts/zk60_resource_guard.py run` (the leaf command is guarded). Logs and the
//! guard's JSON records go to a new folder under `$TMPDIR/zk60-checks/`, outside the repository; its path is printed.
//!
//! Environment overrides (all optional):
//! - `ZK60_REPO`: the repository root (default: four levels above this crate).
//! - `ZK60_CHECKS_TARGET_DIR`: cargo target directory of the staged prover tree (default `$TMPDIR/zk60-checks/target`).
//! - `ZK60_GUARD_WAIT_SECS` (default 3600) / `ZK60_GUARD_MAX_SECS` (default 5400): how long a step may queue for
//!   the guard's lock, and how long it may run before the guard kills it.

use std::fs::{self, File, TryLockError};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

/// Threads for builds and tests (cargo `-j`, rayon, `--test-threads`, Lean).
pub const JOBS: &str = "8";

/// The guard's admission numbers for one step: its class, the memory it must find free, the memory cap it runs under.
#[derive(Clone, Copy)]
pub struct Guard {
    pub class: &'static str,
    pub need_gib: u32,
    pub cap_gib: u32,
}

/// What a step must show to count as a pass (the exit code must always be 0).
#[derive(Default, Clone, Copy)]
pub struct Expect<'a> {
    /// At least this many tests passed (sum of the `test result: ok. N passed` lines).
    pub min_passed: u32,
    /// A log line containing this text must exist.
    pub text: Option<&'a str>,
    /// Log lines containing any of these are printed as they are the step's result lines.
    pub echo: &'a [&'a str],
}

struct Outcome {
    label: String,
    run_id: String,
    result: String,
}

pub struct Run {
    pub suite: &'static str,
    pub repo: PathBuf,
    pub dir: PathBuf,
    outcomes: Vec<Outcome>,
    stage_lock: Option<File>,
}

/// A staged copy of the prover tree and the cargo settings every step on it shares.
pub struct Staged {
    pub manifest: String,
    pub fixtures: String,
    target: String,
    tmp: String,
}

pub fn cargo() -> String {
    std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string())
}

fn tmp_root() -> PathBuf {
    std::env::temp_dir().join("zk60-checks")
}

fn env_or(name: &str, default: &str) -> String {
    std::env::var(name).unwrap_or_else(|_| default.to_string())
}

impl Run {
    pub fn new(name: &str) -> Run {
        let repo = match std::env::var_os("ZK60_REPO") {
            Some(p) => PathBuf::from(p),
            None => Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(4).expect("the checks crate is four levels below the repository root").to_path_buf(),
        };
        let secs = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
        let dir = tmp_root().join(format!("{name}-{secs}-{}", std::process::id()));
        fs::create_dir_all(dir.join("tmp")).expect("create the run folder");
        println!("zk {name}: repository {}", repo.display());
        println!("zk {name}: logs and guard JSON in {}", dir.display());
        Run { suite: "", repo, dir, outcomes: Vec::new(), stage_lock: None }
    }

    /// Run one command through the guard; `env` is set with `env` inside the guard.
    pub fn step(&mut self, label: &str, g: Guard, env: &[(&str, &str)], cmd: &[&str], expect: Expect) -> Result<(), String> {
        let full = format!("zk-{}-{label}", self.suite);
        let json = self.dir.join(format!("{label}.guard.json"));
        let log = self.dir.join(format!("{label}.log"));
        println!("\n== {full} (class {}, need {} GiB, cap {} GiB) ==", g.class, g.need_gib, g.cap_gib);
        let mut c = Command::new("python3");
        c.arg(self.repo.join("scripts/zk60_resource_guard.py"))
            .args(["run", "--class", g.class, "--label", &full, "--need-gib", &g.need_gib.to_string(), "--cap-gib", &g.cap_gib.to_string()])
            .args(["--max-secs", &env_or("ZK60_GUARD_MAX_SECS", "5400"), "--wait-secs", &env_or("ZK60_GUARD_WAIT_SECS", "3600")])
            .arg("--result-json")
            .arg(&json)
            .arg("--log")
            .arg(&log)
            .arg("--");
        if !env.is_empty() {
            c.arg("env");
            c.args(env.iter().map(|(k, v)| format!("{k}={v}")));
        }
        c.args(cmd).current_dir(&self.repo);
        let status = c.status().map_err(|e| format!("could not start python3 for the guard: {e}"))?;

        let record = fs::read_to_string(&json).unwrap_or_default();
        let log_text = fs::read_to_string(&log).unwrap_or_default();
        let run_id = json_str(&record, "run_id").unwrap_or_else(|| "none".to_string());
        let mut passed = 0u32;
        for line in log_text.lines() {
            if expect.echo.iter().any(|p| line.contains(p)) {
                println!("   {line}");
            }
            if let Some(rest) = line.strip_prefix("test result: ok. ") {
                passed += rest.split_whitespace().next().and_then(|n| n.parse::<u32>().ok()).unwrap_or(0);
            }
        }

        // The cause, if any, in the order the guard reports it: refused, error, killed, then the step's own result.
        let cause = if let Some(why) = json_str(&record, "refused") {
            Some(format!("the guard refused it: {why}; see what holds the lock with `python3 scripts/zk60_resource_guard.py status`"))
        } else if let Some(err) = json_str(&record, "guard_error") {
            Some(format!("guard error: {err}"))
        } else if let Some(why) = json_str(&record, "guard_killed") {
            Some(format!("the guard killed the job: {why}"))
        } else if !status.success() {
            Some(status.code().map_or("the command was killed by a signal".to_string(), |c| format!("the command exited with code {c}")))
        } else if passed < expect.min_passed {
            Some(format!("only {passed} tests passed, expected at least {}", expect.min_passed))
        } else if expect.text.is_some_and(|t| !log_text.contains(t)) {
            Some(format!("the log does not contain \"{}\"", expect.text.unwrap_or("")))
        } else {
            None
        };
        if let Some(cause) = cause {
            if !log_text.trim().is_empty() {
                println!("   last lines of {}:", log.display());
                let lines: Vec<&str> = log_text.lines().collect();
                for l in &lines[lines.len().saturating_sub(40)..] {
                    println!("   | {l}");
                }
            }
            return Err(format!("step {full} FAILED (guard run id {run_id}): {cause}"));
        }
        let result = if passed > 0 { format!("{passed} tests passed") } else { expect.text.unwrap_or("ok").to_string() };
        println!("   step {full} ok, guard run id {run_id}, {result}");
        self.outcomes.push(Outcome { label: full, run_id, result });
        Ok(())
    }

    pub fn summary(&self) {
        println!("\nzk: steps run (logs in {})", self.dir.display());
        for o in &self.outcomes {
            println!("   {:<56} guard run {}  {}", o.label, o.run_id, o.result);
        }
    }

    /// Copy the prover tree to `$TMPDIR/zk60-checks/stage` (so the checkout gains no untracked files) and, when
    /// `fixtures` is set, stage the suite fixtures there. The shared folder is held under a file lock until this
    /// process exits, so two runs never stage into it at once.
    pub fn stage_prover(&mut self, fixtures: bool) -> Result<Staged, String> {
        if self.stage_lock.is_none() {
            fs::create_dir_all(tmp_root()).map_err(|e| format!("create {}: {e}", tmp_root().display()))?;
            let lock = File::create(tmp_root().join("stage.lock")).map_err(|e| format!("open the stage lock: {e}"))?;
            match lock.try_lock() {
                Ok(()) => {}
                Err(TryLockError::WouldBlock) => {
                    println!("\nanother `cargo zk` run is using the staged tree; waiting for it to finish");
                    lock.lock().map_err(|e| format!("wait for the stage lock: {e}"))?;
                }
                Err(TryLockError::Error(e)) => return Err(format!("take the stage lock: {e}")),
            }
            self.stage_lock = Some(lock);
        }
        let stage = tmp_root().join("stage");
        let native = stage.join("ops/zkp-mvp/gpu-metal");
        fs::create_dir_all(&native).map_err(|e| format!("create {}: {e}", native.display()))?;
        println!("\n== staging the prover tree in {} ==", stage.display());
        let rsync = Command::new("rsync")
            .args(["-a", "--delete", "--delete-excluded", "--exclude=target/", "--exclude=target-*/", "--exclude=.DS_Store"])
            .args(["--exclude=/cubecl-spike/", "--exclude=/checks/"])
            .arg(format!("{}/", self.repo.join("ops/zkp-mvp/gpu-metal").display()))
            .arg(format!("{}/", native.display()))
            .status()
            .map_err(|e| format!("could not run rsync: {e}"))?;
        if !rsync.success() {
            return Err(format!("rsync exited with {rsync}"));
        }
        let mut fixture_dir = String::new();
        if fixtures {
            let out = Command::new("python3")
                .arg("-I")
                .arg(self.repo.join("scripts/zk60_stage_suite_fixtures.py"))
                .args([&self.repo, &native, &self.dir.join("work")])
                .output()
                .map_err(|e| format!("could not run python3 for the fixture staging: {e}"))?;
            if !out.status.success() {
                return Err(format!("fixture staging failed: {}", String::from_utf8_lossy(&out.stderr).trim()));
            }
            fixture_dir = String::from_utf8_lossy(&out.stdout).lines().last().unwrap_or("").trim().to_string();
            println!("   fixtures: {fixture_dir}");
        }
        let target = std::env::var_os("ZK60_CHECKS_TARGET_DIR").map(PathBuf::from).unwrap_or_else(|| tmp_root().join("target"));
        println!("   cargo target dir: {}", target.display());
        Ok(Staged {
            manifest: native.join("hashline/Cargo.toml").to_string_lossy().into_owned(),
            fixtures: fixture_dir,
            target: target.to_string_lossy().into_owned(),
            tmp: self.dir.join("tmp").to_string_lossy().into_owned(),
        })
    }
}

impl Staged {
    /// `cargo test --release ...` on the staged `hashline` crate, followed by `tail`. The Apple GPU feature
    /// (`--features gpu-metal`) is passed on macOS only.
    pub fn cargo_test<'a>(&'a self, cargo: &'a str, tail: &[&'a str]) -> Vec<&'a str> {
        let mut c = vec![cargo, "test", "--release", "--offline", "--locked", "-j", JOBS, "--manifest-path", &self.manifest];
        if cfg!(target_os = "macos") {
            c.extend_from_slice(&["--features", "gpu-metal"]);
        }
        c.extend_from_slice(tail);
        c
    }

    /// The environment every step on the staged tree runs with, plus `extra`.
    pub fn env<'a>(&'a self, extra: &[(&'a str, &'a str)]) -> Vec<(&'a str, &'a str)> {
        let mut e = vec![("CARGO_TARGET_DIR", self.target.as_str()), ("RAYON_NUM_THREADS", JOBS), ("TMPDIR", self.tmp.as_str())];
        e.extend_from_slice(extra);
        e
    }
}

/// A string field of the guard's JSON record (no JSON dependency); None when absent or null.
fn json_str(json: &str, key: &str) -> Option<String> {
    let pat = format!("\"{key}\": \"");
    let rest = &json[json.find(&pat)? + pat.len()..];
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        match c {
            '"' => return Some(out),
            '\\' => out.push(match chars.next()? {
                'n' => '\n',
                other => other,
            }),
            c => out.push(c),
        }
    }
    None
}
