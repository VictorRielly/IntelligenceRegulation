"""Render before and after timings from two completed compact-profile measurements."""
import argparse
import json
from pathlib import Path


def validate(before, after):
    if before["settings"] != after["settings"]:
        raise ValueError("The prover settings differ")
    for key in ("profile", "policy", "content_length", "trained_identity", "floor_bits", "verdict",
                "tower_wire_limit", "canonical_wire_limit"):
        if before["receipt"][key] != after["receipt"][key]:
            raise ValueError(f"The receipts differ in {key}")
    for run in (before, after):
        if not (run["receipt"]["content_length"] == 52 and len(run["receipt"]["segment_bytes"]) == 28
                and sum(run["receipt"]["segment_bytes"]) == run["proof_bytes"]):
            raise ValueError("Expected the complete 52-token trained receipt")
        for kind in ("prove", "verify"):
            if run[kind]["groups"]["slots"]["intervals"] != 598:
                raise ValueError(f"Incomplete {kind} slot coverage")
    if not after["source"].get("candidate_tree_sha256"):
        raise ValueError("Missing candidate source digest")
    for kind in ("prove", "verify"):
        if before["guards"][kind]["run_id"] == after["guards"][kind]["run_id"]:
            raise ValueError(f"Expected distinct {kind} runs")


def timers(run):
    prove, guest = run["prove"], run["verify"]
    yield "Native proof generation", prove["native_seconds"]
    yield "Prover command including setup", run["native_prover_total"]
    yield "Guarded prover process", run["guards"]["prove"]["child_wall_seconds"]
    for name, key in (("Source A commitment", "source_A"), ("Source H commitment", "source_H"),
                      ("Slot arguments", "slots"), ("Mask commitment and opening", "M"),
                      ("Attached tower", "tower"), ("Tower wire encoding", "tower_wire")):
        yield name, prove["groups"][key]["seconds"]
    for label, key in (("First fold", "first_fold"), ("Claim-term rounds within first fold", "first_batch_round"),
                       ("W2 tree", "tree_W2"), ("Replay and batch W2 claims", "w2_batch"),
                       ("Second fold and W3 tree", "second"), ("Replay and batch W3 claims", "w3_batch"),
                       ("Third fold and W4 tree", "third"), ("Replay and batch W4 claims", "w4_batch"),
                       ("Final masked opening", "base")):
        yield label, prove["subphases"][key]["seconds"]
    yield "Native CPU verification", guest["native_seconds"]
    yield "Guarded CPU guest including setup", run["guards"]["verify"]["child_wall_seconds"]
    for label, key in (("Guest tower verification", "tower"), ("Guest slot checks", "slots")):
        yield label, guest["groups"][key]["seconds"]
    yield "Guest W2 claim batching", guest["subphases"]["verify_w2_batch"]["seconds"]


def report(before, after):
    validate(before, after)
    previous = dict(timers(before))
    print("| Measurement | Before, s | After, s | Seconds saved |")
    print("| --- | ---: | ---: | ---: |")
    for label, value in timers(after):
        old = previous[label]
        print(f"| {label} | {old:.3f} | {value:.3f} | {old - value:+.3f} |")
    print("\nPhase rows include their subphases. Each measurement uses a fresh proof and a separate CPU verification.")
    print("\n| Resource or receipt measurement | Before | After |")
    print("| --- | ---: | ---: |")
    for label, left, right in (
        ("Proof bytes", before["proof_bytes"], after["proof_bytes"]),
        ("Prover peak RSS, GiB", before["guards"]["prove"]["peak_rss_gib"], after["guards"]["prove"]["peak_rss_gib"]),
        ("Guest peak RSS, GiB", before["guards"]["verify"]["peak_rss_gib"], after["guards"]["verify"]["peak_rss_gib"]),
        ("Peak prover GPU memory, MiB", before["guards"]["prove"]["peak_vram_mib"], after["guards"]["prove"]["peak_vram_mib"]),
        ("Configured Rayon workers", int(before["settings"]["RAYON_NUM_THREADS"]), int(after["settings"]["RAYON_NUM_THREADS"])),
    ):
        print(f"| {label} | {left:,} | {right:,} |")
    for label, key in (("Metal commitments", "metal_commits"), ("Metal sparse folds", "metal_sparse_folds"),
                       ("Metal sumcheck batches", "metal_batches"), ("Device rounds", "metal_batched_rounds")):
        print(f"| {label} | {before['prove']['stage_counters'][key]:,} | {after['prove']['stage_counters'][key]:,} |")
    for label, key in (("A12 resident table hits", "resident_data_hits"), ("A12 host declines", "host_declines")):
        print(f"| {label} | {before['prove']['a12']['trained_blocks'][key]:,} | {after['prove']['a12']['trained_blocks'][key]:,} |")
    print("\n| Proving phase | Before process CPU, s | After process CPU, s |")
    print("| --- | ---: | ---: |")
    for key in ("source_A", "source_H", "slots", "M", "tower", "tower_wire"):
        left, right = (r["prove"]["groups"][key]["process_cpu_seconds"] for r in (before, after))
        print(f"| {key} | {left:.3f} | {right:.3f} |")
    for kind in ("prove", "verify"):
        counts = after[kind].get("kernel_workers", {})
        if counts:
            print(f"\n| {kind.capitalize()} launch site in instrumented source | Launches | Distinct pool workers per launch (workers × launches) | Launches with an external caller executing tiles |")
            print("| --- | ---: | --- | ---: |")
            for site, visits in sorted(counts.items()):
                splits = [f"{i} × {visits[f'with_{i}_pool_workers']}" for i in range(9) if visits.get(f"with_{i}_pool_workers")]
                print(f"| `{site}` | {visits['launches']} | {', '.join(splits)} | {visits['with_external_caller']} |")
            print("\nWorker counts record participation over each launch. Process CPU seconds sum time across threads.")
    print(f"\nCandidate source SHA-256 `{after['source']['candidate_tree_sha256']}`.")
    for label, run in (("Before", before), ("After", after)):
        print(f"\n{label} proving and CPU verification guards were `{run['guards']['prove']['run_id']}` and `{run['guards']['verify']['run_id']}`.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    report(json.loads(args.before.read_bytes()), json.loads(args.after.read_bytes()))
