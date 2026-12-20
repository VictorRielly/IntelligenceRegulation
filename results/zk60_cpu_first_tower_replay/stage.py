#!/usr/bin/env python3
"""Stage the checked first transition and its pinned dependencies."""

import json
import shutil
import subprocess
import sys
from pathlib import Path

record, repo, bundle, spike, scratch = map(Path, sys.argv[1:])
pins = json.loads((record / "PINS.json").read_text())
revision = pins["revision"]


def git_bytes(ref, path):
    return subprocess.check_output(["git", "show", f"{ref}:{path}"], cwd=repo)


def unpack(ref, path, dest):
    dest.mkdir(parents=True)
    archive = subprocess.check_output(["git", "archive", ref, path], cwd=repo)
    subprocess.run(["tar", "-xf", "-", "-C", str(dest)], input=archive, check=True)
    return dest / path


prior = unpack(revision, "results/zk60_cpu_first_tower_scalar", scratch / "prior-scalar")
subprocess.run(
    [sys.executable, str(prior / "stage.py"), str(prior), str(repo),
     str(bundle), str(spike), str(scratch)],
    check=True,
)

for target, source in pins["lean_sources"].items():
    path = scratch / "lean" / target
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(git_bytes(revision, source))
for file in (record / "lean").glob("*.lean"):
    shutil.copy2(file, scratch / "lean" / file.name)

for target, source in pins["rust_opening_sources"].items():
    (scratch / "rust/src" / target).write_bytes(git_bytes(revision, source))
for file in (record / "rust").glob("*.rs"):
    shutil.copy2(file, scratch / "rust/src" / file.name)

with (scratch / "rust/src/lib.rs").open("a") as library:
    library.write("""
pub mod generator_message;
#[cfg(test)]
mod generator_message_tests;
pub mod first_batch;
pub mod first_column;
#[cfg(test)]
mod first_batch_tests;
#[cfg(test)]
mod first_column_tests;
pub mod merged_terms;
#[cfg(test)]
mod merged_terms_tests;
pub mod opening_indices;
pub mod header;
pub mod position;
pub mod first_positions;
pub mod old_columns;
pub mod outgoing_weights;
pub mod first_bat;
pub mod replay_first;
#[cfg(test)]
mod first_bat_tests;
""")

dependencies = (
    ("merkle-authenticate", "cpu_merkle_authenticate", pins["authentication_revision"],
     "results/zk60_cpu_merkle_authenticate/rust", ("lib.rs",)),
    ("ntt-driver", "cpu_ntt_driver", pins["ntt_driver_revision"],
     "results/zk60_cpu_ntt_driver/rust", ("lib.rs", "driver.rs")),
)
with (scratch / "rust/Cargo.toml").open("a") as manifest:
    manifest.write("\n[dependencies]\n")
    for directory, package, ref, source, files in dependencies:
        target = scratch / directory
        (target / "src").mkdir(parents=True)
        (target / "Cargo.toml").write_bytes(git_bytes(ref, source + "/Cargo.toml"))
        for file in files:
            (target / "src" / file).write_bytes(git_bytes(ref, source + "/src/" + file))
        manifest.write(f'{package} = {{ path = "../{directory}" }}\n')

shutil.copy2(record / "rust/Cargo.lock", scratch / "rust/Cargo.lock")
