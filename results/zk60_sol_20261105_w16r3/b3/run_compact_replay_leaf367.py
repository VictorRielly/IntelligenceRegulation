#!/usr/bin/env python3
"""Fixed per-mode full compact replay; run inside349's unchanged resource guard."""
import argparse
import datetime
import json
from pathlib import Path
import resource
import time

from d78_public_transcript186 import require
from d78_blake3_primitive184 import Blake3Primitive
from d78_token_bindings198 import load_token_capture
from d78_compact_token_adapter313 import compact_token_fixture
from d78_compact_profile309 import BLOCK, PROFILE
from d78_compact_identity308 import model_preimages
from d78_compact_replay319 import verify_compact
from run_census_validation365 import HERE, OUT as NATIVE, SPEC as NATIVE_SPEC, sha, verify

OUT = HERE / "d78-census-validation365/replay"
SPEC = HERE / "D78_CENSUS_VALIDATION_BATCH_365_SPEC.json"


def main(mode):
    started = time.monotonic()
    spec = json.loads(SPEC.read_text())
    for name, expected in spec["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "compact replay fixed pin: " + name)
    verify(json.loads(NATIVE_SPEC.read_text()))
    # This leaf is part of the still-running365parent;only its completed
    # predecessor guards,not its own future terminal,can be required here.
    require(not OUT.is_symlink(), "same-snapshot replay output symlink")
    OUT.mkdir(exist_ok=True)
    required = ("nometal", "build", "s24", "s25-kinds", "s25-keys", "s33", "full", "outer-produce", "outer-fresh", "scaled-produce", "scaled-fresh", "artifact")
    for name in required:
        row = json.loads((NATIVE / (name + ".guard.json")).read_text())
        require(row["exit"] == row["child_rc"] == 0 and not row["guard_killed"] and not row.get("stragglers_killed"), "actual365guarded stage pass required: " + name)
    artifact_path = NATIVE / "artifact.qualification.json"
    artifact = json.loads(artifact_path.read_text())
    require(artifact["status"] == "COMPLETE_NATIVE_COMPACT_TOKEN_ARTIFACT_AND_SOURCE_PREIMAGE_AUDIT_PASS", "actual365artifact audit required")
    for name, expected in artifact["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "actual365audited artifact changed: " + name)
    output = OUT / (mode + ".qualification.json")
    require(not output.exists(), "compact full replay result already exists")
    progress_path = OUT / (mode + ".progress.jsonl")
    root = NATIVE / (mode + "-receipt")
    source = HERE / "SOURCE-d78-363.json"
    with progress_path.open("x") as stream, Blake3Primitive() as primitive, compact_token_fixture():
        envelope, _, _, _ = load_token_capture(root / "capture", primitive, source_manifest=source, source_sha256=sha(source), profile=PROFILE, blocks=2, trusted_block_profile=BLOCK)
        fixture = model_preimages(primitive)

        def progress(event):
            line = json.dumps({**event, "mode": mode, "wall_seconds": time.monotonic() - started})
            stream.write(line + "\n")
            stream.flush()
            print(line, flush=True)

        result = verify_compact(envelope, primitive, fixture, mode=mode, receipt_root=root, progress=progress)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss + resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    require(peak < 2 * 1024**3, "compact full replay declared memory cap")
    result.update(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), wall_seconds=time.monotonic() - started,
                  combined_parent_child_peak_rss_upper_bound_bytes=peak, host_requests_inside_leaf=0,
                  pins={**spec["pins"], **artifact["pins"], str(SPEC.relative_to(HERE)): sha(SPEC),
                        str(artifact_path.relative_to(HERE)): sha(artifact_path), str(progress_path.relative_to(HERE)): sha(progress_path)})
    with output.open("x") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(json.dumps({key: result[key] for key in ("status", "composition_mode", "serialized_bytes_bound", "projected_claims", "terminal_counter", "wall_seconds", "combined_parent_child_peak_rss_upper_bound_bytes")}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("outer", "scaled"), required=True)
    main(parser.parse_args().mode)
