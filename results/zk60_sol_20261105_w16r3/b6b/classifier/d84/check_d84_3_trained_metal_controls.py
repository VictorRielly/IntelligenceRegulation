#!/usr/bin/env python3
"""Recheck retained Batch 3 trained Metal controls. Never launches a job."""

import argparse
import hashlib
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
REFERENCE = ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129/D84_BATCH2_INTEGRATION_GATE.json"
CPU = HERE / "D84_3_CPU_MATRIX_RETAINED_READBACK.json"
IDS = "cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136"
FRAME = re.compile(rb"^BATCH2-FRAME\|(\d+)\|(\d+)\|([0-9a-f]{64})$", re.M)
STATE = re.compile(rb"^BATCH2-STATE\|(\d+)\|([0-9a-f]{64})\|(\d+)$", re.M)
TABLES = re.compile(rb"^BATCH2-TABLES\|(\[[0-9, ]+\])$", re.M)
FAULT = b"BATCH2-FAULT|after-first-upload"
STOP = b"batch2 fixture counted the final trained block"
REQUIRED = b"A12 compact slot sources: batch2 fixture declined the second compact source upload"
OPAQUE = dict(event="refused", command="classify-prove", error="refused", detail="owner-private")
COUNTERS = ("device_builds", "device_tables", "host_tables_beside_device", "no_copy_views", "copies",
            "resident_data", "deferred_builds", "builds_left_to_host")


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(p):
    return json.loads(p.read_bytes())


def case(controls, name, fixture_source, executable, *, fault, required):
    stamp_path = controls / (name + "-completed.json")
    stamp = read(stamp_path)
    key = stamp["key"]
    assert key == dict(workers=8, gpu=True, fault=fault, required=required,
                       executable=executable, source=fixture_source, input_ids=IDS)
    assert stamp["exit"] == 1
    scratch = controls / stamp["folder"]
    assert scratch.is_dir() and scratch.parent == controls and not scratch.is_symlink()
    raw = (scratch / "native.log").read_bytes()
    assert sha(raw) == stamp["log_sha256"]
    assert not any(x.is_file() or x.is_symlink() for d in ("public", "owner") for x in (scratch / d).rglob("*"))
    assert b'"event":"proved"' not in raw
    private = scratch / "diagnostics/refusals.log"
    private_bytes = private.read_bytes() if private.is_file() else b""
    rows = []
    for (i, n, h), (j, s, d) in zip(FRAME.findall(raw), STATE.findall(raw), strict=True):
        assert i == j
        rows.append(dict(index=int(i), frame_bytes=int(n), frame_sha256=h.decode(),
                         transcript_state=s.decode(), transcript_draws=int(d)))
    nums = [json.loads(x) for x in TABLES.findall(raw)]
    assert all(len(row) == len(COUNTERS) for row in nums)
    sampled = dict(log_sha256=sha(raw), stamp_sha256=sha(stamp_path.read_bytes()),
                   binary_sha256=executable, fixture_cli_exit=1, publication_or_owner_artifacts=0,
                   fault_reaches=raw.count(FAULT), matching_frame_candidates=len(rows),
                   table_counter_samples=len(nums),
                   table_counter_sums=dict(zip(COUNTERS, (sum(col) for col in zip(*nums))) if nums else {}))
    if required:
        assert not rows and not nums and sampled["fault_reaches"] == 1
        assert REQUIRED not in raw and REQUIRED in private_bytes
        assert private.stat().st_mode & 0o077 == 0 and not private.is_symlink()
        refusals = [json.loads(x) for x in raw.splitlines() if x.startswith(b'{"event":"refused"')]
        assert refusals == [OPAQUE]
        sampled["owner_refusal_sha256"] = sha(private_bytes)
    else:
        assert STOP in (raw + private_bytes) and len(rows) == len(nums) == 26
        assert sampled["fault_reaches"] == (26 if fault else 0)
    return sampled, rows


def verify(root, require_terminal):
    controls = root / "controls"
    source_record = (root / "source.json").read_bytes()
    source = json.loads(source_record)
    cpu = read(CPU)
    assert source["commit"] == cpu["candidate_commit"]
    assert source["native_sha256"] == cpu["native_sha256"]
    staged = read(controls / "controls-source.json")
    assert staged["baseline"] is False and staged["production_inventory"] == source["native_sha256"]
    assert sha(REFERENCE.read_bytes()) == cpu["clean_reference_sha256"]
    gold = read(REFERENCE)["all_26_trained_blocks"]
    assert gold == read(controls / "reference.json")["blocks"]
    assert [x["index"] for x in gold] == list(range(1, 27))
    frame_bytes = sum(x["frame_bytes"] for x in gold)
    final_draws = gold[-1]["transcript_draws"]
    assert (frame_bytes, final_draws) == (42398544, 34237)
    seeded = sha((controls / "seeded-target/release/examples/d84_first_block_fixture").read_bytes())
    assert seeded == cpu["seeded_test_only_binary_sha256"]
    cases = {}
    for name, fault in (("metal-8", False), ("metal-8-optional-decline", True)):
        item, rows = case(controls, name, staged["staged"]["seeded"], seeded, fault=fault, required=False)
        assert rows == gold
        item.update(all_26_blocks_exact=True, total_frame_bytes=frame_bytes, final_cumulative_draws=final_draws)
        cases[name] = item
    normal, optional = (cases[n]["table_counter_sums"] for n in ("metal-8", "metal-8-optional-decline"))
    assert tuple(normal[k] for k in COUNTERS) == (208, 3484, 910, 52, 0, 364, 208, 0)
    assert tuple(optional[k] for k in COUNTERS) == (0, 0, 0, 0, 0, 0, 0, 208)
    if (controls / "metal-required-decline-completed.json").exists():
        publisher = sha((controls / "publisher-target/release/examples/zk60_classify").read_bytes())
        assert publisher != seeded
        cases["metal-required-decline"], _ = case(controls, "metal-required-decline", staged["staged"]["publisher"],
                                                publisher, fault=True, required=True)
    phase = "batch3-trained-controls"
    outer = root / (phase + ".completed.json")
    terminal = None
    if outer.exists():
        stamp = read(outer)
        assert len(cases) == 3 and stamp["source"] == sha(source_record)
        assert stamp["log_sha256"] == sha((root / (phase + ".log")).read_bytes())
        result_path = controls / "controls-results.json"
        result = read(result_path)
        assert result["blocks"] == gold and set(result["modes"]) == (set(cases) | set(cpu["cases"]))
        for name, item in (cases | cpu["cases"]).items():
            mode = result["modes"][name]
            assert mode["native_log_sha256"] == item["log_sha256"]
            assert mode["exit"] == item["fixture_cli_exit"] and not mode["public_artifacts"]
            assert mode["binary_sha256"] == item.get("binary_sha256", seeded)
        guard = root / (phase + ".guard.json")
        g = read(guard)
        assert stamp["guard_sha256"] == sha(guard.read_bytes()) and g["class"] == "gpu" and g["exit"] == g["child_rc"] == 0
        assert not any(g.get(k) for k in ("guard_error", "guard_killed", "hard_killed", "refused"))
        terminal = dict(run_id=g["run_id"], guard_sha256=stamp["guard_sha256"],
                        controls_results_sha256=sha(result_path.read_bytes()),
                        duration_s=g["child_wall_seconds"], peak_rss_gib=g["peak_rss_gib"], peak_vram_mib=g["peak_vram_mib"])
    assert not require_terminal or terminal is not None
    return dict(scope="Retained Batch 3 trained Metal controls only. No new native work or integration approval.",
                commit=source["commit"], shipping_native_sha256=source["native_sha256"],
                cpu_readback_sha256=sha(CPU.read_bytes()), metal_matching_block_comparisons=52,
                cpu_and_metal_matching_block_comparisons=cpu["number_of_block_comparisons"] + 52,
                cases=cases, aggregate_trained_control_guard=terminal)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path)
    ap.add_argument("--require-terminal", action="store_true")
    args = ap.parse_args()
    print(json.dumps(verify(args.work.resolve(strict=True), args.require_terminal), sort_keys=True, indent=2))
