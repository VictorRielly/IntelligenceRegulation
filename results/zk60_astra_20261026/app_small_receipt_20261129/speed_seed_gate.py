"""Compare a detached speed commit's first trained block at one, three and eight workers."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from check_integration import NATIVE, SOL, git
from check_speed_integration import TAG

D84 = REPO / SOL / "classifier/d84"
sys.path.insert(0, str(D84))
from prepare_seeded_gate import seed_only_fixture
from run_seeded_gate import run

PB = Path("hashline/src/private_block")
COINS = Path("wide/row_fold/native.rs")
BLOCK = PB / "block_compact.rs"
INPUTS = (COINS, BLOCK, PB / "endpoint_g.rs", PB / "token_io/classify_run.rs",
          PB / "token_io/classify_cli.rs", PB / "wire.rs")
EXAMPLE = Path("hashline/examples/d84_first_block_fixture.rs")


def stage(root):
    # Derive the test edits from the same reference that produced the published golden block.
    with tempfile.TemporaryDirectory(dir=root.parent) as temp:
        baseline = Path(temp)
        originals = {}
        for rel in INPUTS:
            path = baseline / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            originals[rel] = git("show", f"{TAG}:{NATIVE / rel}").decode()
            path.write_text(originals[rel])
        (baseline / EXAMPLE.parent).mkdir(exist_ok=True)
        seed_only_fixture(baseline / "hashline")
        for rel in INPUTS:
            path = root / rel
            source = path.read_text()
            transformed = (baseline / rel).read_text()
            if source == originals[rel]:
                path.write_text(transformed)
            elif rel == COINS:
                header = "impl Coins {\n"
                start = transformed.index(header)
                end = transformed.index("    pub fn from_os()", start)
                require(source.count(header) == 1 and
                        transformed[:start] + header + transformed[end:] == originals[rel], "wide fixture constructor")
                path.write_text(source.replace(header, transformed[start:end]))
            elif rel == BLOCK:
                original = "let mut coins = Coins::from_os().map_err(err)?;"
                seeded = [line.strip() for line in transformed.splitlines() if "let mut coins = Coins::d84_scratch_fixture" in line]
                require(len(seeded) == 2 and all(transformed.count(line) == 1 for line in seeded)
                        and transformed.replace(seeded[0], original).replace(seeded[1], original) == originals[rel],
                        "reference changes only the two random sources")
                left, marker, right = source.partition("pub(super) fn prove(")
                require(marker and left.count(original) == right.count(original) == 1 and
                        "fn new(" in left and "if is_h" in left, "source and tower random calls")
                path.write_text(left.replace(original, seeded[0]) + marker + right.replace(original, seeded[1]))
            else:
                raise ValueError(f"Review the changed fixture site in {rel}")
        require(not (root / EXAMPLE).exists(), "seeded fixture is absent from production")
        shutil.copyfile(baseline / EXAMPLE, root / EXAMPLE)
    return {str(rel): sha(root / rel) for rel in (*INPUTS, EXAMPLE)}


def verify(root, work, fixture):
    require(root.resolve() == work.resolve() / "source" and not work.stat().st_mode & 0o077,
            "test-only source inside the private seeded fixture directory")
    inventory = stage(root)
    target = work / "target"
    subprocess.run(["cargo", "build", "--offline", "--locked", "--release", "-j", "3",
                    "--target-dir", target, "--manifest-path", root / "hashline/Cargo.toml",
                    "--example", EXAMPLE.stem], check=True)
    binary = target / "release/examples" / EXAMPLE.stem
    parity = json.loads((D84 / "ROUND1_SEEDED_PARITY.json").read_bytes())
    require(parity["fixture_source"]["reference_commit"] == TAG, "frozen control tag")
    samples = {}
    for workers in (1, 3, 8):
        frame, process = run(work, f"workers-{workers}", binary, fixture, workers)
        require(frame == parity["comparison"], "complete frozen frame and transcript at " + str(workers))
        samples[str(workers)] = {"comparison": frame, "process": process}
    result = {"reference_commit": TAG, "fixed_seed_source_edits": inventory, "worker_results": samples}
    (work / "SPEED_SEEDED_RESULT.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    os.umask(0o077)
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("detached_native_tree", type=Path)
    cli.add_argument("work", type=Path)
    cli.add_argument("fixture", type=Path)
    args = cli.parse_args()
    verify(args.detached_native_tree, args.work, args.fixture)
