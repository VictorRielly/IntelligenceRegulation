"""Pin both sides of the exact 3a integration and stage its controls and timing arms."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

NATIVE = "ops/zkp-mvp/gpu-metal"
WIDE = NATIVE + "/hashline/src/gpu/metal_wide_commit.rs"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("integration", "parent", "expected_candidate_wide"):
        parser.add_argument(field)
    for field in ("recipes", "out"):
        parser.add_argument(field, type=Path)
    parser.add_argument("--git-repo", type=Path, default=Path.cwd())
    args = parser.parse_args()
    git = ["git", "-C", args.git_repo]
    run = lambda sub: subprocess.check_output([*git, *sub])
    parent = run(["rev-parse", args.integration + "^1"]).decode().strip()
    candidate = run(["rev-parse", args.integration + "^{commit}"]).decode().strip()
    assert parent == args.parent
    assert run(["diff", "--name-only", parent, candidate, "--", NATIVE]).decode().splitlines() == [WIDE]
    actual_wide = {v:hashlib.sha256(run(["show", pin + ":" + WIDE])).hexdigest()
                   for v, pin in (("parent", parent), ("candidate", candidate))}
    assert actual_wide["candidate"] == args.expected_candidate_wide
    helpers = Path(__file__).resolve().parent
    out = args.out.resolve()
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    for variant, pin in (("parent", parent), ("candidate", candidate)):
        root = out / ("timing-" + variant)
        subprocess.run([sys.executable, "-B", helpers / "stage_timing.py", pin, variant, args.recipes, root,
                        "--git-repo", args.git_repo, "--expect-wide-sha256", actual_wide[variant]], check=True)
        subprocess.run([sys.executable, "-B", helpers / "stage_controls.py", root, out / ("parity-" + variant)], check=True)
        if variant == "candidate":
            subprocess.run([sys.executable, "-B", helpers / "stage_controls.py", root, out / "parity-sentinel",
                            "--sentinel-script", args.recipes / "sentinel_overlay.py",
                            "--expect-wide-sha256", actual_wide[variant]], check=True)
    pins = {v:json.loads((out / ("timing-" + v) / "source-manifest.json").read_bytes()) for v in actual_wide}
    (out / "SOURCE_PAIR.json").write_text(json.dumps(pins, indent=2) + "\n")


if __name__ == "__main__":
    main()
