"""Run native BAT parity and the clean CPU replays under one shared guard.

`--prepare-only` checks the already prepared snapshots and local inputs. The
actual run keeps the parity result even if a later receipt replay fails.
"""

import argparse
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_unseeded_batch import PINNED_CANDIDATES, sha
from prepare_seeded_gate import HERE, source_digest
from run_seeded_gate import FIXTURE, local_export


def read(path):
    return json.loads(path.read_bytes())


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def preflight(seeded, replay, fixture, target):
    record = read(HERE / "BATCH_NEXT_PREFLIGHT.json")
    manifest = read(seeded / "SEED_GATE_INPUTS.json")
    require(manifest == record["seeded_stage_inputs"] and manifest["variant"] == "batch-next",
            "the prepared BAT comparison must match the recorded snapshots")
    require(not seeded.stat().st_mode & 0o077, "seeded snapshots must be owner-only")
    for role in ("frozen", "tiled"):
        require(source_digest(seeded / f"{role}-source") == manifest[f"{role}_tree_sha256"],
                f"{role} source must match the preflight digest")
    require(not replay.exists() and replay.parent.is_dir(), "fresh replay directory required")
    require(not replay.is_relative_to(seeded) and not target.is_relative_to(seeded),
            "replay and build output must be separate from seeded source")
    require(sha(fixture / "content.ids") == FIXTURE, "pinned public fixture")
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS
    require(bool(CONTEXT) and Path(NATIVE_MODELS).is_dir(), "installed model bundle")
    local_export("prove")
    local_export("verify")
    return manifest


def check(seeded, replay, fixture, target, prepare_only):
    manifest = preflight(seeded, replay, fixture, target)
    if prepare_only:
        print(json.dumps({"prepared": True, "seeded_tree": manifest["tiled_tree_sha256"],
                          "unseeded_tree": PINNED_CANDIDATES["batch-next"]}))
        return

    subprocess.run(["/bin/sh", HERE / "check_seeded_gate.sh", seeded, target, fixture,
                    sys.executable, HERE / "run_seeded_gate.py"], check=True)
    parity_path = seeded / "SEED_GATE_RESULT.json"
    parity = read(parity_path)
    require(parity["variant"] == "batch-next" and parity["comparison"] == manifest["previous_round_gate"]["comparison"],
            "BAT determinism must reproduce the first-round parity comparison")
    require(sorted(p["workers"] for p in parity["candidate"].values()) == [1, 3, 8], "all three native comparisons")

    subprocess.run([sys.executable, "-B", HERE / "check_unseeded_batch.py", replay,
                    "--target", target, "--variant", "batch-next"], check=True)
    receipts_path = replay / "UNSEEDED_RECEIPTS.json"
    receipts = read(receipts_path)
    require(receipts["source"]["candidate_tree_sha256"] == PINNED_CANDIDATES["batch-next"], "pinned replay build")
    result = {"scope": "D84 BAT first trained block and clean retained-receipt CPU replay",
              "parity_record_sha256": sha(parity_path), "replay_record_sha256": sha(receipts_path),
              "parity": parity, "replays": receipts}
    with (replay / "BATCH_NEXT_GATE.json").open("x") as out:
        json.dump(result, out, indent=2)
        out.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeded", type=Path)
    parser.add_argument("replay", type=Path)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("target", type=Path)
    parser.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    check(args.seeded.resolve(strict=True), args.replay.resolve(), args.fixture.resolve(strict=True),
          args.target.resolve(), args.prepare_only)
