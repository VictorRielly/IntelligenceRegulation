//! `cargo zk all`: prover, gpu, lean, cubecl in that order, stopping at the first failure. Each suite is this
//! crate's own test target, run as `cargo test --manifest-path ops/zkp-mvp/gpu-metal/checks/Cargo.toml --test <suite>`;
//! every heavy step inside them is guarded (this runner starts no heavy process itself).

use std::process::Command;
use zk60_checks::{cargo, repo_root};

fn main() {
    let repo = repo_root();
    let manifest = repo.join("ops/zkp-mvp/gpu-metal/checks/Cargo.toml");
    for suite in ["prover", "gpu", "lean", "cubecl"] {
        println!("\n######## zk all: suite {suite} ########");
        let st = Command::new(cargo()).arg("test").arg("--manifest-path").arg(&manifest).args(["--test", suite]).current_dir(&repo).status();
        match st {
            Ok(s) if s.success() => println!("######## zk all: suite {suite} passed ########"),
            Ok(s) => {
                eprintln!("zk all: suite {suite} FAILED ({s}); stopping");
                std::process::exit(1)
            }
            Err(e) => {
                eprintln!("zk all: could not start cargo for suite {suite}: {e}");
                std::process::exit(1)
            }
        }
    }
    println!("\nzk all: PASSED (prover, gpu, lean, cubecl)");
}
