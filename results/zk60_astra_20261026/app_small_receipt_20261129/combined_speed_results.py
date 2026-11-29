"""Collect the verified combined-run census, phase clocks and executed device work."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from compact_phase_results import A12
from phase_benchmark import fixture_files

sys.path.insert(0, str(REPO / "results/zk60_agy_b6b_speed_20261129"))
from parse_profile import parse_log


def results(root, fixture, reciprocal=None):
    def read(filename):
        return json.loads((root / filename).read_bytes())

    source = read("source.json")
    ids, planes = fixture_files(fixture)
    item, = json.loads((planes.parent / "complete.json").read_bytes())["items"]
    plane_list = json.dumps(item["files"], sort_keys=True, separators=(",", ":")).encode()
    fixture_pin = dict(content_ids_sha256=sha(ids), activation_manifest_sha256=sha256(plane_list).hexdigest(),
                       verified_planes=len(item["files"]))
    require(fixture_pin["content_ids_sha256"] == "cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136" and
            fixture_pin["activation_manifest_sha256"] == "ff56ea65b53f7d360100f9090e4e581f70fccf7509aff347439b0aacbd33011a",
            "same input and 52 plane hashes as the qualified baseline and independent Metal run")
    census = read("census.json")
    proof, guest = read("combined-prove.log"), read("retained-verify.log")
    guards = {}
    for step in ("combined-build", "combined-prove", "retained-verify"):
        guard = read(step + ".guard.json")
        require(guard["exit"] == 0 and guard["guard_killed"] is None, step)
        guards[step] = {k: guard[k] for k in ("run_id", "ts_end", "child_wall_seconds",
                                             "peak_rss_gib", "peak_vram_mib")}
    frozen = json.loads((HERE / "TRAINED_RESULT.json").read_bytes())
    require(guest["binary_sha256"] == frozen["guest_binary_sha256"] and
            guest["trained_statement_identity"] == frozen["trained_identity"] == census["trained_identity"],
            "retained guest and trained identity")
    require(guest["event"] == "classified" and proof["event"] == "proved" and
            proof["verdict"] == guest["verdict"] == census["verdict"] == "not-flagged" and
            proof["whole_run_floor_bits"] == guest["whole_run_floor_bits"] == census["floor_bits"] == 97,
            "accepted proof and verdict")
    require(len(census["segment_sha256"]) == proof["segments"] == 28 and
            sum(census["segment_bytes"]) == proof["receipt_bytes"] == census["proof_bytes"] and
            census["content_length"] == 52, "complete public receipt")
    log = root / "request/prove.native.log"
    phases = parse_log(log, None)
    require(phases["blocks_measured"] == 26 and
            sum(row["count"] for row in phases["pb_phases"] if row["phase"].startswith("slot ")) == 598 and
            phases["result_meta"]["prove_seconds"] == proof["prove_seconds"], "trained phase coverage")
    wide = phases["wide_stats"]
    require((wide["calls"], wide["rows"], wide["words"], wide["env"]) ==
            (78, 3796, 6106906624, "metal"), "all 78 A/H/W2 wide transforms executed on Metal")
    times, launcher_masks, a12 = [], [], []
    for line in log.read_text().splitlines():
        if line.startswith("B6B-DETAIL|first_batch_round|"):
            times.append(float(line.rsplit("|", 1)[1]))
        elif line.startswith("B6B-WORKERS|"):
            _, site, mask = line.split("|")
            require(site.startswith("row_fold.rs:"), "first-round launcher site")
            launcher_masks.append(int(mask))
        elif line.startswith("B6B-COMBINED|"):
            _, table, fallback = line.split("|")
            require(fallback == "wide_fallbacks=0", "no wide Metal fallback")
            a12.append(dict(zip(A12, json.loads(table.removeprefix("a12=")), strict=True)))
    require(len(times) == len(launcher_masks) == 182 and len(a12) == 1, "complete first-round and A12 telemetry")
    require(all((mask & ~((1 << 63) | 255)) == 0 for mask in launcher_masks), "eight-worker pool")
    histogram = Counter((mask & 255).bit_count() for mask in launcher_masks)
    compatibility = {}
    if reciprocal:
        replays = json.loads(reciprocal.read_bytes())
        require(replays["combined_tree_sha256"] == source["combined_tree_sha256"] and
                replays["cpu_guest_sha256"] == replays["compact"]["guest_binary_sha256"] == replays["legacy"]["verifier_sha256"],
                "reciprocal replays use the same combined source and CPU executable")
        require(replays["compact"]["accepted"] and replays["legacy"]["verified"] and
                replays["compact"]["frames"] == replays["legacy"]["legacy_frames_rehashed"] == 28 and
                replays["compact"]["archive_sha256"] == frozen["archive_sha256"] and
                replays["legacy"]["proof_bytes"] == 669_561_472, "both frozen controls")
        compatibility["combined_cpu_frozen_receipts"] = replays
    return dict(source=source, fixture=fixture_pin, guards=guards, census=census, proving=proof, retained_cpu_replay=guest,
                phase_totals=phases, round_calls=len(times), round_seconds=sum(times),
                launches_by_distinct_pool_workers=dict(sorted(histogram.items())),
                launches_with_external_caller=sum(mask >> 63 for mask in launcher_masks),
                a12_cumulative=a12[0], wide_fallbacks=0,
                input_log_sha256={"prove":sha(log),"verify":sha(root/"request/verify.native.log")}, **compatibility)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("--retained-results", type=Path, help="Completed CPU replays of both frozen receipts")
    args = parser.parse_args()
    print(json.dumps(results(args.work, args.fixture, args.retained_results), indent=2))
