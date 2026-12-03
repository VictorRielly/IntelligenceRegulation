"""Prepare native reference and timing executables for one exact Target 3a revision."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

from fault_observer import overlay as fault_overlay


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def add_clock_at_implementation(files, patch, fork):
    lines = files[fork].splitlines(keepends=True)
    signatures = [line for line in lines if line.startswith(b"fn prove_forks_inner_with_hooks(")]
    if not signatures:
        return patch
    actual, = signatures
    wrapper, = [line for line in lines if line.startswith(b"fn prove_forks_inner(")]
    assert lines[lines.index(actual) + 1].strip() == b"let t_all = Instant::now();"
    assert patch.count(b" " + wrapper) == 1
    return patch.replace(b" " + wrapper, b" " + actual)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("revision")
    p.add_argument("variant", choices=("parent", "candidate"))
    p.add_argument("sol_recipes", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--git-repo", type=Path, default=Path.cwd())
    p.add_argument("--expect-wide-sha256", required=True)
    args = p.parse_args()
    repo = Path.cwd()
    git = ["git", "-C", args.git_repo]
    root = args.out.resolve()
    root.mkdir(mode=0o700, parents=True, exist_ok=False)
    package = repo / "results/zk60_astra_d100_20261202/reproduce"
    d100 = load("d100_stage", package / "stage.py")
    commit = subprocess.check_output([*git, "rev-parse", "--verify", args.revision + "^{commit}"], text=True).strip()
    d100.PIN = commit
    tar = root / "native.tar"
    subprocess.run([*git, "archive", "-o", tar, commit, "--", *(d100.NATIVE + c for c in d100.CRATES)], check=True)
    native = d100.archive(tar)
    wide = d100.NATIVE + "hashline/src/gpu/metal_wide_commit.rs"
    fork = d100.NATIVE + "hashline/src/private_block/run_fork.rs"
    native_wide_sha = d100.sha(native[wide])
    assert native_wide_sha == args.expect_wide_sha256
    files = d100.resident(repo, native)
    record = dict(revision=commit, variant=args.variant, native_file_count=len(native), native_sha256=d100.inventory(native),
                  native_wide_sha256=native_wide_sha, resident_sha256=d100.inventory(files),
                  resident_patch_sha256=d100.RESIDENT_SHA,
                  native_git_tree=subprocess.check_output([*git, "rev-parse", commit + ":" + d100.NATIVE.rstrip("/")], text=True).strip())
    manifest = json.loads((package / "patches/manifest.json").read_bytes())["arms"]
    for arm in ("reference", "instrumented"):
        patch = (package / "patches" / (arm + ".patch")).read_bytes()
        original = d100.sha(patch)
        assert original == manifest[arm]["patch_sha256"]
        if arm == "instrumented":
            patch = add_clock_at_implementation(files, patch, fork)
        files = d100.overlay(files, patch)
        info = dict(patch_sha256=d100.sha(patch), frozen_patch_sha256=original, before_host_observer=d100.inventory(files))
        if arm == "instrumented":
            observer_script = args.sol_recipes / "timing_overlay.py"
            old = files[wide]
            timed = load("t3a", observer_script).overlay(old.decode(), args.variant == "candidate")
            files[wide] = fault_overlay(timed).encode()
            info.update(wide_before_observer=d100.sha(old), sol_timing_script_sha256=d100.sha(observer_script.read_bytes()),
                        sol_timing_wide_sha256=d100.sha(timed.encode()), final_wide_sha256=d100.sha(files[wide]),
                        fault_script_sha256=d100.sha(Path(__file__).with_name("fault_observer.py").read_bytes()))
        else:
            assert d100.sha(files[wide]) == native_wide_sha
        for name, data in files.items():
            path = root / arm / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        info.update(files=len(files), source_sha256=d100.inventory(files))
        assert d100.inventory(d100.snapshot(root / arm)) == info["source_sha256"]
        record[arm] = info
    for runner in (package / "runners").glob("*.py"):
        shutil.copyfile(runner, root / runner.name)
    guard = root / "run_window.py"
    raw = guard.read_text()
    anchor = "'--cap-gib','96'"
    assert raw.count(anchor) == 1
    guard.write_text(raw.replace(anchor, "'--cap-gib','64'"))
    record["guard_runner_sha256"] = d100.sha(guard.read_bytes())
    (root / "study").mkdir()
    (root / "source-manifest.json").write_text(json.dumps(record, indent=2) + "\n")
    print(commit, args.variant, record["instrumented"]["source_sha256"], flush=True)


if __name__ == "__main__":
    main()
