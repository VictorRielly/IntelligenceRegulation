"""Assemble portable 3a source, correctness, serial, and two-lane records."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

from compare import compare_serial, compare_stream


def read(path):
    return json.loads(path.read_bytes())


def write(path, obj):
    raw = json.dumps(obj, indent=2) + "\n"
    if any(s in raw for s in ("/Users/", "/private/tmp/")):
        raise ValueError("Portable record contains a local path")
    path.write_text(raw)


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stage", "controls", "serial", "stream", "recipes", "out"):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    repo = Path(os.environ.get("D100_REPO", Path.cwd()))
    sys.path.insert(0, str(repo / "results/zk60_astra_d100_20261202/reproduce/runners"))
    from assemble import gdata
    sources = read(a.stage / "SOURCE_PAIR.json")
    local_gate = a.stage / "GATE.json"
    gate = read(local_gate if local_gate.exists() else Path(__file__).with_name("INTEGRATION_GATE.json"))
    assert gate["revision"] == sources["candidate"]["revision"]
    assert gate["first_parent"] == sources["parent"]["revision"]
    assert gate["failed"] == 0 and gate["passed"] > 0
    sources["coordinator_integration_gate"] = gate
    baseline = a.stage / "parity-parent/reuse.json"
    if baseline.exists():
        sources["ordinary_parent_reuse"] = read(baseline)
    sources["recipe_digests"] = read(a.recipes / "manifest.json")
    sources["fixture"] = read(a.stage / "timing-parent/fixture-pin.json")
    assert sources["fixture"] == read(a.stage / "timing-candidate/fixture-pin.json")
    for side in ("parent", "candidate"):
        root = a.stage / ("timing-" + side)
        record = sources[side]
        record["native_binaries"] = read(root / "validated-binaries.json")
        good = [gdata(p) for p in sorted(root.glob("build-*/guard.json")) if read(p)["exit"] == 0]
        assert len({g["label"] for g in good}) == 4
        record["timing_builds"] = good
    for filename in ("PARITY", "SENTINEL_PARITY", "SENTINEL_COVERAGE", "PARENT_GEOMETRY"):
        obj = read(a.controls / (filename + ".json"))
        write(out / (filename + ".json"), obj)
    decisions = {}
    for profile in ("J", "J31", "W16R2"):
        rows = read(a.serial / (profile + "-results.json"))
        decisions[profile] = compare_serial(rows)
        write(out / (profile + ".json"), rows)
    stream = read(a.stream / "stream-results.json")
    decisions["stream"] = compare_stream(stream)
    write(out / "STREAM.json", stream)
    decisions["source_threshold"] = {k: decisions[k]["both_orders_save_at_least_150ms"] and
                                     decisions[k]["both_orders_save_more_than_observed_order_spread"] for k in ("J", "J31")}
    decisions["whole_prove_outside_spread"] = {
        k: {metric: decisions[k]["sides"]["prove"][metric]["paired_regressions_beyond_spread"]
            for metric in ("request_wall_s", "reference_request_wall_s")}
        for k in ("J", "J31", "W16R2")}
    decisions["stream_regressions_outside_spread"] = decisions["stream"]["queue_to_last_proof"]["wall"]["paired_regressions_beyond_spread"]
    write(out / "SOURCE_EVIDENCE.json", sources)
    write(out / "COMPARISON.json", decisions)
    print("3a source threshold", decisions["source_threshold"], "two-lane outside-spread regressions",
          decisions["stream_regressions_outside_spread"], flush=True)


if __name__ == "__main__":
    main()
