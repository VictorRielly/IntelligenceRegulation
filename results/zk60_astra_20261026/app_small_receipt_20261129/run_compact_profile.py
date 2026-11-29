"""Build and run the trained /1 proving and CPU verification profiles on the pinned fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_integration import extract_sources
from compact_profile_overlay import apply
from boundary_run import require, sha
from qualify_trained import run_guard
from trained_receipt import inspect_receipt

COMMIT = "74a4be97fdfa41bf1005a577f79795d01967cc42"


def candidate_digest(native):
    # Match the full pre-instrumentation source manifest used by Sol's replay gate.
    files = {p.relative_to(native).as_posix(): sha(p) for p in native.rglob("*") if p.is_file()}
    encoded = json.dumps(files, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def assemble(root, preparer=None):
    root.mkdir(mode=0o700)
    candidate_trees = []
    if preparer:
        selected = []
        for role in ("prover", "guest"):
            native = root / (role + "-source/ops/zkp-mvp/gpu-metal")
            native.parent.mkdir(parents=True)
            subprocess.run([sys.executable, "-B", preparer, native], check=True)
            selected.append(native / "hashline/Cargo.toml")
    else:
        selected = extract_sources(COMMIT, root)
    modified = []
    for manifest in selected:
        native = manifest.parent.parent
        if preparer:
            candidate_trees.append(candidate_digest(native))
        apply(native)
        paths = sorted(p for crate in ("hashline", "wide", "zkp-core", "multiproof") for p in (native / crate).rglob("*.rs"))
        digest = hashlib.sha256()
        for p in paths:
            digest.update(p.relative_to(native).as_posix().encode() + b"\0" + bytes.fromhex(sha(p)))
        modified.append(digest.hexdigest())
    require(len(set(modified)) == 1, "identical timing sources")
    source = dict(commit=COMMIT, rust_sha256=modified[0])
    if preparer:
        require(len(set(candidate_trees)) == 1, "matching uninstrumented candidate trees")
        measured_trees = {candidate_digest(manifest.parent.parent) for manifest in selected}
        require(len(measured_trees) == 1, "matching instrumented candidate trees")
        source.update(preparer=preparer.name, preparer_sha256=sha(preparer), candidate_tree_sha256=candidate_trees[0],
                      instrumented_tree_sha256=measured_trees.pop(),
                      commit=subprocess.check_output(["git","rev-parse","w16b6b-dev-v1^{}"],text=True).strip())
    (root / "source.json").write_text(json.dumps(source, indent=2)+"\n")


def run(root, fixture):
    src = Path("ops/zkp-mvp/gpu-metal/hashline")
    runner = [sys.executable, "-IB", HERE / "phase_benchmark.py"]
    request = root / "b6b-request"
    request.mkdir(mode=0o700)
    for role, extra in (("prover", ["--features", "gpu-metal"]), ("guest", [])):
        crate = root / (role+"-source") / src
        run_guard(root, role+"-build", ["cargo","build","--offline","--locked","--release","-j","3",
                  "--manifest-path",crate/"Cargo.toml","--target-dir",crate/"target","--example","zk60_classify",*extra],
                  kind="build",need=8,cap=16,timeout=600)
    for step,role,kind,need,cap in (("prove","prover","gpu",64,100), ("verify","guest","cpu",12,18)):
        crate = root / (role+"-source") / src
        binary = crate / "target/release/examples/zk60_classify"
        run_guard(root,step,[*runner,step,"b6b",request,binary,fixture],kind=kind,need=need,cap=cap,timeout=2100)
    report,_ = inspect_receipt(request/"public/receipt")
    (root/"profile-census.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:report[k] for k in ("profile","proof_bytes","floor_bits","verdict")}))


if __name__ == "__main__":
    os.umask(0o077)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action",choices=["prepare","run"])
    ap.add_argument("work",type=Path)
    ap.add_argument("--fixture",type=Path)
    ap.add_argument("--prepare-batch",type=Path,help="D84 assembler for an isolated after-measurement")
    ap.add_argument("--expect-candidate-tree",help="Check the uninstrumented native tree against its qualification digest before a timed run")
    args=ap.parse_args()
    if args.action=="prepare":
        assemble(args.work.resolve(),args.prepare_batch.resolve(strict=True) if args.prepare_batch else None)
    else:
        require(args.fixture is not None,"pinned fixture directory required for run")
        if args.expect_candidate_tree:
            source = json.loads((args.work / "source.json").read_bytes())
            require(source.get("candidate_tree_sha256") == args.expect_candidate_tree, "qualified native candidate")
            for role in ("prover", "guest"):
                tree = args.work / (role + "-source/ops/zkp-mvp/gpu-metal")
                require(candidate_digest(tree) == source["instrumented_tree_sha256"], f"unchanged {role} timing sources")
        run(args.work.resolve(strict=True),args.fixture.resolve(strict=True))
