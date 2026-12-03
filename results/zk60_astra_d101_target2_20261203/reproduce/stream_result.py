"""Read an admitted Target 2 two-lane stream without assuming that a turn spans the join."""
import argparse
from collections import Counter
import csv
import json
import os
from pathlib import Path
import sys

def read(path):
    return json.loads(path.read_bytes())

def stream_result(directory, repo):
    readers = repo / "results/zk60_astra_d100_20261202/reproduce/runners"
    sys.path.insert(0, str(readers))
    from account import Busy
    from assemble import admission
    from read_j31 import activity_window

    gate = admission(directory)
    events = read(directory / "stream.events.json")
    waves = {e["wave"]: e for e in events if e["event"] == "wave_end"}
    steady = waves["steady"]
    start, first, last = (steady[k] for k in
                         ("start_host_s", "first_proof_host_s", "last_proof_host_s"))
    assert waves["warm"]["host_s"] <= start < first < last < steady["host_s"]
    proofs = {e["request"]: e for e in events if e["event"] == "proof_complete"}
    checks = [e for e in events if e["event"] == "check_end"]
    assert Counter(v["wave"] for v in checks) == {"warm": 2, "steady": 6}
    assert len(proofs) == len(checks) == len({c["receipt_id"] for c in checks}) == 8
    assert len({c["request"] for c in checks}) == 8
    assert {c["slot"] for c in checks if c["wave"] == "warm"} == {0, 1}
    assert all(e["host_s"] >= last for e in events if e["wave"] == "steady" and e["event"] == "check_begin")
    for c in checks:
        p = proofs[c["request"]]
        assert c["accepted"] and c["frames"] == 34 and p["receipt_id"] == c["receipt_id"]
        assert p["bytes"] == c["bytes"] and p["wave"] == c["wave"] and p["slot"] == c["slot"]
    gpu, = (e for e in events if e["event"] == "gpu_window")
    assert abs(gpu["start_host_s"] - start) < 1e-6 and abs(gpu["end_host_s"] - last) < 1e-6
    busy = Busy(list(directory.glob("stream.device.*.tsv")))
    assert abs(busy.inside(start, last) - gpu["device_union_s"]) < .001
    kinds=Counter()
    for trace in directory.glob("stream.device.*.tsv"):
        with trace.open() as src:
            for r in csv.DictReader(src,delimiter="\t"):
                if float(r["gpu_start"]) < last and float(r["gpu_end"]) > start:
                    kinds[r["tag"]] += 1
    assert all(kinds[tag] for tag in ("wide_ntt","wide_first_fold","wide_commit")),kinds

    raw_activity = read(directory / "activity.json")
    windows = {}
    for key, a, b, n, cpu in (
        ("queue_to_last_proof", start, last, 6, steady["queue_to_last_proof_cpu_s"]),
        ("first_to_last_proof", first, last, 5, steady["last_proof_cpu_s"] - steady["first_proof_cpu_s"]),
        ("queue_through_last_check", start, steady["host_s"], 6, steady["through_check_cpu_s"]),
    ):
        host = activity_window(raw_activity, a, b)
        missing = sum(lo <= b and hi >= a for lo, hi in busy.invalid)
        windows[key] = dict(seconds=b-a, positions=128*n, positions_per_second=128*n/(b-a),
                           process_core_seconds=cpu, mean_cores=cpu/(b-a),
                           device_busy_fraction=host["device_gpu_busy_fraction"],
                           host_busy_fraction=host["host_cpu_busy_fraction"],
                           peak_sampled_gpu_mib=host["peak_sampled_gpu_mib"],
                           missing_device_times=missing,
                           observed_gpu_union_s=busy.inside(a,b),
                           complete_gpu_union_s=busy.inside(a,b) if missing == 0 else None)
    assert windows["queue_to_last_proof"]["missing_device_times"] == gpu["missing_device_times"]
    peak_vram = max(gate["guard"]["peak_vram_mib"], max(s[3] for s in raw_activity)/2**20)
    return dict(admission=gate, windows=windows, primary_buffer_counts=dict(kinds), peak_rss_gib=gate["guard"]["peak_rss_gib"],
                peak_gpu_gib=peak_vram/1024, verified=8, frames_per_request=34,
                receipt_ids=[c["receipt_id"] for c in sorted(checks,key=lambda c:c["request"])],
                selected_events=[e for e in events if e["event"] in
                                 {"fork_turn_begin","forks_done","fork_turn_end","join_begin","join_end","prove_end"}])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run",type=Path)
    parser.add_argument("out",type=Path)
    args = parser.parse_args()
    repo = Path(os.environ.get("D100_REPO",Path.cwd())).resolve()
    args.out.write_text(json.dumps(stream_result(args.run,repo),indent=2)+"\n")

if __name__ == "__main__":
    main()
