"""Build the three fixed-coin arms or both measurement trees using the shared guard."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def read(p):
    return json.loads(p.read_bytes())


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def build_timing(runner, root, env):
    while True:
        previous = set(root.glob("build-*/guard.json"))
        job = subprocess.run([sys.executable, "-B", runner, root], env=env)
        if job.returncode == 0:
            return
        failures = [read(p) for p in set(root.glob("build-*/guard.json")) - previous if read(p)["exit"] != 0]
        if len(failures) != 1:
            job.check_returncode()
        refused = str(failures[0].get("refused") or "").lower()
        other_job = refused.startswith("after waiting: another heavy guarded job") and ";" not in refused
        lock_wait = refused.startswith("could not take ") and ".lock within " in refused
        if not (other_job or lock_wait):
            job.check_returncode()
        print("Build admission deferred by another guard, retrying", failures[0]["run_id"], flush=True)
        time.sleep(3)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("kind", choices=("controls", "timing"))
    p.add_argument("stage", type=Path)
    a = p.parse_args()
    repo = Path(os.environ.get("D100_REPO", Path.cwd())).resolve()
    helpers = repo / "results/zk60_astra_d101_20261202/reproduce"
    env = dict(os.environ, D100_REPO=str(repo))
    w = a.stage.resolve()
    if a.kind == "controls":
        for variant in ("parent", "candidate", "sentinel"):
            root = w / ("parity-" + variant)
            out = root / "positive-controls"
            guard = out / "build.guard.json"
            if not guard.exists() or read(guard)["exit"] != 0:
                subprocess.run([sys.executable, "-B", helpers / "positive_controls.py", "build", root], env=env, check=True)
            g = read(guard)
            assert g["exit"] == 0 and not any(g.get(k) for k in ("guard_killed", "refused", "guard_error", "stragglers_killed"))
            for size in (3, 8):
                b = read(out / f"bin-{size}.json")
                assert digest(Path(b["path"])) == b["sha256"]
            print(variant, g["run_id"], flush=True)
    else:
        for variant in ("parent", "candidate"):
            root = w / ("timing-" + variant)
            build_timing(helpers / "build_series.py", root, env)
            record = read(root / "study/example-binaries.json")
            assert set(record) == {arm + "-" + backend for arm in ("reference", "instrumented") for backend in ("cpu", "metal")}
            for arm in ("reference", "instrumented"):
                for backend in ("metal", "cpu"):
                    b = root / ("target-" + arm + "-" + backend) / "release/examples/zk60_classify"
                    assert digest(b) == record[arm + "-" + backend]["sha256"]
                b = Path((root / (arm + "-test-bin")).read_text().strip())
                record[arm + "-J31"] = dict(sha256=digest(b), bytes=b.stat().st_size)
            (root / "validated-binaries.json").write_text(json.dumps(record, indent=2) + "\n")
            print(variant, "validated six native binaries", flush=True)


if __name__ == "__main__":
    main()
