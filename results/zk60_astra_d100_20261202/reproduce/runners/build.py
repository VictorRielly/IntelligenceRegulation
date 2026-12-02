"""Guarded builds of the 3B release examples and the J31 test executable."""
import hashlib
import json
import os
from contextlib import ExitStack
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

NATIVE = Path("ops/zkp-mvp/gpu-metal")
PB = NATIVE / "hashline/src/private_block"
J31_REGISTRATION = b"""
#[cfg(all(target_os = "macos", feature = "gpu-metal", not(feature = "gpu-cuda")))]
#[path = "d100_j31.rs"]
mod d100_j31;
"""


def example_sources(work, arm, dest):
    """Reconstruct the six crates as they stood at the release example build."""
    shutil.copytree(work / arm / NATIVE, dest / NATIVE)
    tests = dest / PB / "run_fork_tests.rs"
    source = tests.read_bytes()
    if source.count(J31_REGISTRATION) != 1:
        raise ValueError("expected exactly one D100 J31 test registration")
    tests.write_bytes(source.replace(J31_REGISTRATION, b""))
    (dest / PB / "d100_j31.rs").unlink()
    if arm == "instrumented":
        shutil.copyfile(work / "reference" / PB / "run_fork.rs", dest / PB / "run_fork.rs")

    # Same path and byte convention as stage.py's six-crate inventory.
    inventory = hashlib.sha256()
    files = sorted(p.relative_to(dest).as_posix() for p in (dest / NATIVE).rglob("*") if p.is_file())
    for name in files:
        digest = hashlib.sha256((dest / name).read_bytes()).hexdigest()
        inventory.update(f"{digest}  {name}\n".encode())
    return dict(source_sha256=inventory.hexdigest(), source_files=len(files))


def build_leaf(work, arm, mode):
    assert os.environ["ZK60_GUARD_RUN_ID"]
    examples = mode == "examples"
    with ExitStack() as stack:
        tree = work / arm
        rows = {}
        if examples:
            tree = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="example-src-", dir=work)))
            provenance = example_sources(work, arm, tree)
        crate = tree / NATIVE / "hashline"
        env = {k:v for k,v in os.environ.items() if not k.startswith(("HL_", "RUSTFLAGS", "DYLD_"))}
        env.update(CARGO_NET_OFFLINE="true", CARGO_INCREMENTAL="0")
        for role in (("metal", "cpu") if examples else ("metal",)):
            target = work / f"target-{arm}-{role}"
            cmd = ["cargo", "build" if examples else "test", "--manifest-path", crate/"Cargo.toml",
                   "--release", "--offline", "--locked", "--no-default-features", "--target-dir", target, "-j", "3"]
            if role == "metal":
                cmd += ["--features", "gpu-metal"]
            if examples:
                sp.run(cmd + ["--example", "zk60_classify"], cwd=crate, env=env, check=True)
                binary = target / "release/examples/zk60_classify"
                with binary.open("rb") as f:
                    signature = hashlib.file_digest(f, "sha256").hexdigest()
                rows[f"{arm}-{role}"] = dict(bytes=binary.stat().st_size, sha256=signature, **provenance)
            else:
                data = sp.check_output(cmd + ["--lib", "--no-run", "--message-format=json-render-diagnostics"],
                                       cwd=crate, env=env, text=True)
                records = (json.loads(line) for line in data.splitlines() if line.startswith("{"))
                bins = [v["executable"] for v in records
                        if v.get("reason") == "compiler-artifact" and v.get("executable")
                        and v["target"]["name"] == "hashline" and v["profile"]["test"]]
                exe, = bins
                (work / f"{arm}-test-bin").write_text(exe)
        if examples:
            path = work / "study/example-binaries.json"
            recorded = json.loads(path.read_bytes()) if path.exists() else {}
            recorded.update(rows)
            path.write_text(json.dumps(recorded, indent=2) + "\n")


def main():
    work = Path(__file__).resolve().parent
    arm, mode = sys.argv[1:3]
    assert arm in ("reference", "instrumented") and mode in ("examples", "tests")
    if sys.argv[3:] == ["leaf"]:
        build_leaf(work, arm, mode)
        return
    assert len(sys.argv) == 3
    out = Path(tempfile.mkdtemp(prefix=f"build-{arm}-{mode}-", dir=work))
    print(out, flush=True)
    guard = Path(os.environ["D100_REPO"]).resolve(strict=True) / "scripts/zk60_resource_guard.py"
    sp.run([sys.executable, guard, "run", "--class", "build", "--label", f"d100-{arm}-{mode}",
            "--need-gib", "12", "--cap-gib", "32", "--wait-secs", "300", "--max-secs", "3600",
            "--result-json", out/"guard.json", "--log", out/"build.log", "--",
            sys.executable, "-B", __file__, arm, mode, "leaf"], check=True)


if __name__ == "__main__":
    main()
