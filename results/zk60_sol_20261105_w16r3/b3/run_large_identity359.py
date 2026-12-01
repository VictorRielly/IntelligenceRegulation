#!/usr/bin/env python3
"""Fixed three-leaf follow-up;never competes with our original347batch.

Prepares while347is live. Execution requires347terminal and346success,then
guards cached standard-hash build,primitive qualification,and12identity checks.
"""
import argparse
import ast
import datetime
import json
import os
from pathlib import Path
import subprocess
import sys

from d78_public_transcript186 import require
from guard_launch_policy328 import guard_environment
from run_compact_batch329 import HERE, ROOT, GUARD_SHA, GAP_SHA, sha, write_new

OUT = HERE / "d78-large-identity359"
SPEC = HERE / "D78_LARGE_IDENTITY_BATCH_359_SPEC.json"
BINARY = HERE / "d78-blake3-356/worker"
SOURCE = HERE / "d78_blake3_worker356.rs"
RUSTC = Path("/opt/homebrew/Cellar/rust/1.96.0/bin/rustc")


def commands():
    return [(name, cls, need, cap, maximum, [sys.executable, "-B", "-O", str(HERE / "run_large_identity_leaf358.py"), "--case", name])
            for name, cls, need, cap, maximum in (("build", "build", 0.5, 1.5, 120), ("primitive", "cpu", 0.25, 1.0, 180), ("identities", "cpu", 0.5, 1.5, 240))]


def library():
    old = json.loads((HERE / "D78_BLAKE3_PRIMITIVE_183.json").read_text())
    libs = [(Path(name), value) for name, value in old["pins"].items() if name.endswith(".rlib")]
    require(len(libs) == 1 and libs[0][0].name.startswith("libblake3-"), "exact183qualified cached library")
    return libs[0]


def build_command():
    lib, _ = library()
    return [str(RUSTC), "--edition=2021", "-O", "-C", "codegen-units=1", "-C", "lto=fat",
            "--extern", "blake3=" + str(lib), "-L", "dependency=" + str(lib.parent), str(SOURCE), "-o", str(BINARY)]


def verify(spec):
    for name, expected in spec["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "larger identity fixed input changed: " + name)
    require(spec["commands"] == [list(row) for row in commands()] and spec["worker_build_command"] == build_command(), "fixed larger identity command scope")
    old = (HERE / "d78_blake3_worker183.rs").read_bytes()
    require(old.count(b"128*1024*1024") == 1 and SOURCE.read_bytes() == old.replace(b"128*1024*1024", b"256*1024*1024"), "new primitive differs beyond one request bound")
    require(sha(ROOT / "scripts/zk60_resource_guard.py") == GUARD_SHA and sha(HERE / "guard_gap_exec.py") == GAP_SHA, "common guard/gap changed")


def prepare():
    require(not SPEC.exists() and not OUT.exists() and not BINARY.parent.exists(), "new larger identity paths exist")
    lib, library_sha = library()
    require(sha(lib) == library_sha and RUSTC.is_file() and not RUSTC.is_symlink(), "existing qualified library/compiler required")
    version = subprocess.check_output([str(RUSTC), "--version", "--verbose"], text=True, timeout=10)
    require("rustc 1.96.0 (ac68faa20 2026-05-25)" in version and "host: aarch64-apple-darwin" in version, "original installed Rust toolchain")
    pins = {}

    def pin(path, expected=None):
        require(path.is_file() and not path.is_symlink(), "larger identity regular input")
        actual = sha(path)
        require(expected is None or expected == actual, "larger identity expected input")
        name = str(path.relative_to(HERE) if path.is_relative_to(HERE) else path)
        require(name not in pins or pins[name] == actual, "larger identity conflicting input")
        pins[name] = actual

    for name in ("D78_VALIDATION_BUNDLE_347_SPEC.json", "D78_THREE_SYNTHETIC_ADMISSION_IDENTITY_PREPARATION_355.json", "D78_BLAKE3_PRIMITIVE_183.json"):
        path = HERE / name
        pin(path)
        for relative, expected in json.loads(path.read_text())["pins"].items():
            pin(Path(relative) if Path(relative).is_absolute() else HERE / relative, expected)
    pin(SOURCE)
    pin(HERE / "d78_blake3_worker183.rs")
    pin(RUSTC)
    pin(ROOT / "scripts/zk60_resource_guard.py", GUARD_SHA)
    pin(HERE / "guard_gap_exec.py", GAP_SHA)
    # Pin regular Rust link inputs directly in the existing dependency
    # directory. Do not walk native source trees or mutable target subtrees.
    link_inputs = [path for path in lib.parent.iterdir() if path.suffix in (".rlib", ".rmeta", ".a")]
    require(0 < len(link_inputs) <= 2048, "bounded cached link input inventory")
    for path in link_inputs:
        pin(path)
    pending, visited = [Path(__file__).resolve(), HERE / "run_large_identity_leaf358.py", HERE / "d78_large_blake3_primitive357.py"], set()
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        pin(path)
        for node in ast.walk(ast.parse(path.read_text())):
            imports = [node.module] if isinstance(node, ast.ImportFrom) and node.module else [a.name for a in node.names] if isinstance(node, ast.Import) else []
            for name in imports:
                local = HERE / (name.split(".")[0] + ".py")
                if local.is_file():
                    pending.append(local)
    spec = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": "SEPARATE_BOUNDED_LARGE_FIXTURE_IDENTITY_FOLLOWUP_PREPARED_UNLAUNCHED",
            "commands": [list(row) for row in commands()], "worker_build_command": build_command(), "rustc_version": version,
            "blake3_library_sha256": library_sha, "cached_link_input_files": len(link_inputs),
            "scope": "Three fixed guarded leaves only after original347terminal(anyexit)and346terminal0:cachedsame183BLAKE3rlibworkerbuild withonly128to256MiBrequest bound,9officialknownanswers/30old-workercompatibleXOFcases/3above128MiBsegmentationcases/9nativeframingrefusals,then354independentthreepublicsynthetic301fixtureblock/modelidentities comparedto12actual346cases. No fullcraterebuild/reproof;qualifiedlive183/184/347inputs untouched. Workerbuffer64KiB/maxinput256MiB/output1KiB/no files/network/commands. Classbuild0.5/1.5GiB120s,CPUprimitive0.25/1GiB180s,CPUidentities0.5/1.5GiB240s;one thread/commonguardlocks/HOLD/10sgaps/fresh328policy. Exactpublicsyntheticfixtures/untiedtest-onlyShieldstralYaRN,notcheckpoint/general/tiedmodelauthorization,actualtrained8Bproof,wholeviewprivacy/formal/adoption/freeze. Preparedoesnotstartnativecode orrequirehost. Futureapproval mustname--run,not internal358--case.", "pins": pins}
    verify(spec)
    OUT.mkdir()
    BINARY.parent.mkdir()
    write_new(SPEC, spec)
    print(json.dumps({"status": spec["status"], "pins": len(pins), "guarded_leaves": 3, "cached_link_inputs": len(link_inputs), "new_host_requests": 0}))


def run():
    parent = HERE / "d78-validation-bundle347/attempt-000/terminal.json"
    require(parent.is_file() and json.loads(parent.read_text())["exit"] in (0, 1), "original347must be terminal before any follow-up job")
    terminal = HERE / "d78-native-admission346/attempt-000/terminal.json"
    require(terminal.is_file() and json.loads(terminal.read_text())["exit"] == 0, "actual346admissionmust pass for native modelIDcomparison")
    raw = SPEC.read_bytes()
    spec = json.loads(raw)
    verify(spec)
    require(not list(OUT.glob("attempt-*")), "larger identity follow-up already launched;observe original handle")
    attempt = OUT / "attempt-000"
    attempt.mkdir()
    write_new(attempt / "launch.json", {"pid": os.getpid(), "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "spec_sha256": sha(SPEC)})
    env = {key: value for key, value in os.environ.items() if not key.startswith("HL_") and key not in ("RUSTFLAGS", "CARGO_TARGET_DIR", "PYTHONOPTIMIZE", "ZK60_GUARD_POLL_SECS")}
    env.update(HL_GPU="0", HL_GPU_REQUIRED="0", RAYON_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", CARGO_BUILD_JOBS="1")
    exit_code = 1
    try:
        for label, cls, need, cap, maximum, command in commands():
            verify(spec)
            require(SPEC.read_bytes() == raw, "larger identity spec changed")
            result_path = attempt / (label + ".guard.json")
            guard = [sys.executable, str(ROOT / "scripts/zk60_resource_guard.py"), "run", "--class", cls, "--label", "sol-d78-large-identity359-" + label,
                     "--need-gib", str(need), "--cap-gib", str(cap), "--wait-secs", "7200", "--max-secs", str(maximum), "--log", str(attempt / (label + ".log")),
                     "--done", str(attempt / (label + ".done")), "--result-json", str(result_path), "--", sys.executable, str(HERE / "guard_gap_exec.py"), *command]
            leaf_env, policy = guard_environment(env)
            write_new(attempt / (label + ".poll-policy.json"), policy)
            with (attempt / (label + ".guard.out")).open("x") as stream:
                child = subprocess.Popen(guard, cwd=ROOT, env=leaf_env, stdout=stream, stderr=subprocess.STDOUT)
                write_new(attempt / (label + ".live.json"), {"guard_pid": child.pid, "stage": label})
                rc = child.wait()
            row = json.loads(result_path.read_text())
            require(rc == row["exit"] == row["child_rc"] == 0 and not row["guard_killed"] and not row.get("stragglers_killed"), "larger identity guarded stage failed: " + label)
            write_new(OUT / (label + ".guard.json"), row)
            print(json.dumps({"stage": label, "terminal": 0, "guard_run_id": row["run_id"]}), flush=True)
        exit_code = 0
    finally:
        write_new(attempt / "terminal.json", {"exit": exit_code, "utc": datetime.datetime.now(datetime.timezone.utc).isoformat()})
    print(json.dumps({"status": "LARGE_PUBLIC_SYNTHETIC_MODEL_IDENTITY_FOLLOWUP_TERMINAL_PASS"}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--prepare", action="store_true")
    modes.add_argument("--run", action="store_true")
    args = parser.parse_args()
    prepare() if args.prepare else run()
