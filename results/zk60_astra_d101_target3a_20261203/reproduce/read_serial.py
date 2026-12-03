"""Read trained or synthetic native serial windows with T3a host observations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import sys

from read_hosts import serial_observers


def read(p):
    return json.loads(p.read_bytes())


def digest(p):
    with p.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def summarize(run, profile, variant):
    repo = Path(os.environ.get("D100_REPO", Path.cwd())).resolve()
    base = repo / "results/zk60_astra_d100_20261202/reproduce/runners"
    helpers = repo / "results/zk60_astra_d101_20261202/reproduce"
    sys.path[:0] = [str(helpers), str(base)]
    from account import three
    from assemble import admission
    from read_j31 import serial
    from reduce_d101 import receipts_3b, receipts_j31
    a = admission(run)
    g = a["guard"]
    assert g["peak_rss_gib"] <= 64 and g["peak_vram_mib"] <= 32768
    synthetic = profile == "J31"
    proof_rows = (serial if synthetic else three)(run)
    receipts = (receipts_j31 if synthetic else receipts_3b)(run)
    if synthetic:
        inventory_ids = []
        for mode in ("reference", "serial"):
            events = read(run / (mode + ".events.json"))
            ids = [x["receipt_id"] for x in sorted(
                (v for v in events if v["event"] == "check_end"), key=lambda v: v["request"])]
            assert len(ids) == len(set(ids)) == 4
            receipts[mode]["verified_frame_inventory_ids"] = ids
            inventory_ids.extend(ids)
        assert len(set(inventory_ids)) == 8
    else:
        for mode in ("reference", "instrumented"):
            receipts[mode]["statement_sha256"] = {
                side: [r["statement_sha256"] for r in read(run / mode / (side + ".json"))]
                for side in ("prove", "check")}
    host = serial_observers(run, profile, variant)
    side_results = {}
    for side, rows in proof_rows.items():
        if side not in ("prove", "check"):
            continue
        reps = []
        for index, rec in enumerate(rows["repetitions"], 1):
            assert rec["accepted"] in (True, "proved", "checked")
            assert rec["frames"] == (34 if synthetic else 28)
            entry = dict(request_wall_s=rec["wall_s"], request_cpu_core_s=rec["process_cpu_s"],
                         missing_device_intervals=rec["invalid_device_intervals"],
                         complete_gpu_union_s=None if rec["invalid_device_intervals"] else rec["gpu_busy_s"],
                         frames=rec["frames"], verified_receipt_bytes=rec["receipt_bytes"])
            if side == "prove":
                phases = rec["phases"]
                if profile != "W16R2":
                    assert "Block A/H commitment" in phases
                if "Block A/H commitment" in phases:
                    wall, cpu, gpu = phases["Block A/H commitment"]
                    entry.update(source_commit_wall_s=wall, source_commit_cpu_core_s=cpu,
                                 source_commit_complete_gpu_union_s=None if rec["invalid_device_intervals"] else gpu)
                entry["host_outputs"] = host[index]
            reps.append(entry)
        refs = (rows["reference_repetitions"] if synthetic else
                [dict(wall_s=v["wall_s"], process_cpu_s=v["cpu_s"], receipt_bytes=v["receipt_bytes"])
                 for v in read(run / "reference" / (side + ".json"))[1:]])
        assert len(reps) == 3 and refs
        med = {k: median(e[k] for e in reps) for k in reps[0]
               if k.endswith(("_s", "_core_s")) and all(e[k] is not None for e in reps)}
        side_results[side] = dict(repetitions=reps, medians=med, reference_repetitions=refs,
                                  reference_wall_median_s=median(r["wall_s"] for r in refs))
    assert set(side_results) == {"prove", "check"}
    return dict(setting=variant, profile=profile, admission=a, receipts=receipts,
                warmup_host_outputs=host[0], sides=side_results,
                samples_sha256=digest(run / "samples.jsonl"))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("run", type=Path)
    p.add_argument("profile", choices=("J", "J31", "W16R2"))
    p.add_argument("variant", choices=("parent", "candidate"))
    p.add_argument("out", type=Path)
    args = p.parse_args()
    data = summarize(args.run, args.profile, args.variant)
    with args.out.open("x") as output:
        json.dump(data, output, indent=2)
        output.write("\n")
