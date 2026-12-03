"""Capture and verify clean candidate and poisoned-candidate fixed-coin controls."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def read(p):
    return json.loads(p.read_bytes())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("parent", "candidate", "sentinel", "recipes", "out"):
        p.add_argument(name, type=Path)
    p.add_argument("--caller-geometry", required=True, type=Path)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(mode=0o700, parents=True, exist_ok=True)
    helpers = Path.cwd() / "results/zk60_astra_d101_20261202/reproduce"
    geometry = read(args.caller_geometry)
    assert geometry["native_sha256"] == read(args.parent / "source-manifest.json")["native_sha256"]
    assert set(geometry["profiles"]) == {"W16R2", "/1", "/2", "J", "J31"}
    for arm in (args.parent, args.candidate, args.sentinel):
        controls = arm / "positive-controls"
        if not (controls / "ordered-frames.json").exists():
            subprocess.run([sys.executable, "-B", helpers / "positive_controls.py", "compute", arm], check=True)
        verified = read(controls / "ordered-frames.json")
        for profile, tag in zip(("W16R2", "/1", "/2", "J", "J31"), ("legacy", "v1", "v2", "joint", "j31")):
            record = verified[profile]
            logs = [log for log in controls.glob(tag + "-*/native.log")
                    if hashlib.sha256(log.read_bytes()).hexdigest() == record["native_log_sha256"]]
            assert len(logs) == 1 and record["binary_sha256"] == read(controls / ("bin-8.json" if profile == "J31" else "bin-3.json"))["sha256"]
    for before, after, name in ((args.parent, args.candidate, "PARITY"), (args.candidate, args.sentinel, "SENTINEL_PARITY")):
        subprocess.run([sys.executable, "-B", helpers / "check_controls.py", before, after, out / (name + ".json")], check=True)
    sentinel_result = out / "SENTINEL_COVERAGE.json"
    if not sentinel_result.exists():
        subprocess.run([sys.executable, "-B", args.recipes / "check_sentinel.py", args.sentinel, sentinel_result], check=True)
    coverage = read(sentinel_result)
    assert set(coverage) == set(read(args.sentinel / "positive-controls/ordered-frames.json"))
    for profile, record in coverage.items():
        match = read(out / "SENTINEL_PARITY.json")["controls"][profile]
        assert record["native_log_sha256"] == match["log_sha256_after"]
        shapes = geometry["profiles"][profile]["caller_geometry"]
        pairs = {(r["base_rows"], r["extra_rows"], r["extra_prefix"], r["physical_rows"]): r["calls"]
                 for r in shapes if (r["width"], r["code_log"], r["pads_per_row"]) == (1 << 20, 21, 275)}
        expected = {"W16R2": 0, "/1": 26, "/2": 26, "J": 26, "J31": 32}[profile]
        assert pairs == ({(36, 0, 0, 36): expected, (40, 2, 15, 42): expected} if expected else {})
        assert record["a"] == record["h"] == expected
    (out / "PARENT_GEOMETRY.json").write_bytes(args.caller_geometry.read_bytes())
    print("Matched both five-profile runs and checked the sentinel's complete returned outputs", flush=True)


if __name__ == "__main__":
    main()
