#!/usr/bin/env python3
"""Queue Item (4): One instrumented trained J (w16b6j-dev-only/1) request at HEAD.

Adapted in a copy in our folder from Astra's Nov 29 `profile_revision2.py`,
`compact_phase_results.py`, and `joint_trained_request.py`.

Measures BOTH wall seconds and process CPU-seconds (CLOCK_PROCESS_CPUTIME_ID)
for:
  1. First stage (26-block source A/H wide commitments, M mask, 598 slot arguments)
  2. Towers and W2 encoding (26 attached block towers + wire encoding, with
     per-subphase breakdown: first_fold, switch_pack, W2 commit/NTT/hash/salt/merkle,
     w2_batch + BAT NTT, W3/W4/base)
  3. Boundaries and J (joint boundary 27-plane commit at stage 0 + final J tower
     opening at stage 27, with full subphase breakdown)
  4. Everything else (sealing pass, NTT table init, IN-C/OUT-C endpoints, block
     prep/witness_sealed, frame encode/disk sink, and unmarked overhead)

Also replays the same receipt with an independently built no-Metal CPU guest.
Measurement only; zero repository source changes.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
ASTRA_SMALL = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
sys.path.insert(0, str(ASTRA_SMALL))

import boundary_run as base
import joint_receipt_census as jcensus
import joint_trained_request as jreq

COUNTERS = (
    "metal_commits",
    "fused_rs_calls",
    "sparse_fold_calls",
    "metal_batches",
    "metal_rounds",
    "metal_sumcheck_ns",
)
A12_NAMES = (
    "device_builds",
    "device_tables",
    "host_tables_alongside",
    "mapped_data_views",
    "data_copies",
    "resident_data_hits",
    "deferred_builds",
    "host_declines",
)
TREE_COLS = ("total", "alloc", "coset", "prepare", "ntt", "hash", "salt", "merkle")
J_FLAG = "--dev-w16b6j-public-content-only"
J_PROFILE = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/1"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def bucket_block_mark(kind: str, name: str) -> str:
    if kind == "slot":
        return "slots"
    for prefix, tag in (
        ("run: block prep + witness_sealed", "block_prep"),
        ("run: block load + statement check", "block_prep"),
        ("A: commit (", "source_A"),
        ("H: commit (", "source_H"),
        ("M: mask commit (", "M"),
        ("open M (", "M"),
        ("verify M (", "M"),
        ("compact: attached tower", "tower"),
        ("compact: verify tower", "tower"),
        ("compact: encode tower", "tower_wire"),
        ("compact: decode tower", "tower_wire"),
        ("frame:", "stage_wire"),
        ("sink:", "stage_wire"),
        ("frame+sink:", "stage_wire"),
    ):
        if name.startswith(prefix):
            return tag
    return "other"


def run_fixture(work: Path) -> dict:
    kit = base.local_export("prove")
    req_dir = work / "j-request"
    req_dir.mkdir(mode=0o700, exist_ok=True)
    t0 = time.monotonic()
    base.fixture(req_dir, kit)
    wall = time.monotonic() - t0
    ids = req_dir / "content.ids"
    planes = req_dir / "activations/chunk"
    names = [f"x_{side}_L{k:02}.bin" for k in range(26) for side in ("in", "out")]
    hashes = {name: base.sha(planes / name) for name in names}
    inv = hashlib.sha256(
        json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    info = {
        "fixture_wall_seconds": wall,
        "content_ids_sha256": base.sha(ids),
        "activation_inventory_sha256": inv,
        "activation_files": len(hashes),
    }
    (work / "fixture.json").write_text(json.dumps(info, indent=2) + "\n")
    return info


def run_native(work: Path, role: str, binary: Path) -> dict:
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS
    from proven_media.w16r2_runtime import NATIVE_SETTINGS

    proving = role == "prove"
    req_dir = work / "j-request"
    pub_dir = req_dir / "public"
    pub_dir.mkdir(mode=0o700, exist_ok=True)
    receipt_dir = pub_dir / "receipt"
    kit = base.local_export("prove" if proving else "verify")

    base.require(
        not os.environ.get("DYLD_INSERT_LIBRARIES")
        and not os.environ.get("A26_FIXED_ENTROPY_FILE"),
        "fresh uninstrumented native randomness required",
    )

    env = {k: v for k, v in os.environ.items() if not k.startswith("HL_")}
    if proving:
        env.update(NATIVE_SETTINGS)
    env.update(
        HL_GPU="1" if proving else "0",
        HL_GPU_REQUIRED="0",
        HL_PB_ORACLE="0",
        HL_PB_TIMING="1",
        RAYON_NUM_THREADS="8",
        ZK60_MODELS=str(NATIVE_MODELS),
        HL_OWNER_PRIVATE_DIR=str(req_dir / "private-diagnostics"),
    )

    if proving:
        cmd = [
            str(binary),
            "prove",
            J_FLAG,
            "--export",
            str(kit),
            "--tables",
            str(kit / "token_io"),
            "--policy",
            base.POLICY,
            "--label",
            CONTEXT,
            "--content-file",
            str(req_dir / "content.ids"),
            "--chunk",
            "0",
            "--seq-dir",
            str(req_dir / "activations/chunk"),
            "--out",
            str(receipt_dir),
            "--owner-dir",
            str(req_dir / "owner"),
        ]
    else:
        pin = jreq.pin_model(req_dir, str(binary), J_FLAG)
        (work / "model_pin.txt").write_text(pin + "\n")
        cmd = [
            str(binary),
            "verify",
            J_FLAG,
            "--export",
            str(kit),
            "--tables",
            str(kit / "token_io"),
            "--policy",
            base.POLICY,
            "--label",
            CONTEXT,
            "--artifact",
            str(receipt_dir),
            "--min-bits",
            "97",
            "--expect-statement",
            pin,
        ]

    log_path = req_dir / f"{role}.native.log"
    t0 = time.monotonic()
    with log_path.open("wb") as f:
        rc = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, env=env).returncode
    wall = time.monotonic() - t0
    base.require(rc == 0, f"native {role} exited with {rc}")

    expected_ev = "proved" if proving else "classified"
    ev = jreq.native_decision(req_dir, role, rc, expected_ev)
    out = {
        "role": role,
        "command_wall_seconds": wall,
        "binary_sha256": sha256_file(binary),
        "log_sha256": sha256_file(log_path),
        "event": {
            k: v
            for k, v in ev.items()
            if k not in ("run", "owner_dir", "statement", "input_token_endpoint_root")
        },
        "settings": {
            k: env[k]
            for k in sorted(env)
            if (k.startswith("HL_") and k != "HL_OWNER_PRIVATE_DIR") or k == "RAYON_NUM_THREADS"
        },
    }
    if not proving:
        out["model_pin"] = (work / "model_pin.txt").read_text().strip()
        st = json.loads((receipt_dir / "statement/statement.json").read_bytes())
        spec = jreq.settings()
        base.require(
            st["run_profile"] == J_PROFILE
            and st["parameter_line"] == spec["qualified_input_request_parameter_line"]
            and st["T"] == 128
            and st["blocks"] == 26
            and st["content_length_n"] == 52,
            "verified J statement fields match approved profile",
        )
        out["statement_sha256"] = sha256_file(receipt_dir / "statement/statement.json")
        out["statement_bytes"] = (receipt_dir / "statement/statement.json").stat().st_size
    (work / f"{role}.summary.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    return out


def parse_log(log_path: Path, proving: bool) -> dict:
    run_wall = None
    run_cpu = None
    stages_wall = {}
    stages_cpu = {}
    stages_dev = {}
    block_groups = defaultdict(lambda: {"wall_s": 0.0, "cpu_s": 0.0, "intervals": 0, "counters": [0] * 6})
    block_marks = defaultdict(lambda: {"wall_s": 0.0, "cpu_s": 0.0, "intervals": 0, "counters": [0] * 6})
    b6b_details = defaultdict(lambda: {"wall_s": 0.0, "cpu_s": 0.0, "intervals": 0})
    j_details = defaultdict(lambda: {"wall_s": 0.0, "cpu_s": 0.0, "intervals": 0})
    table_routes = defaultdict(int)
    wide_samples = {}
    ffold_samples = {}
    a12_samples = {}

    # Separate TREE2 records by stage context: before stage 0 finishes -> J_source;
    # during stages 1..26 -> block_<Role>; during stage 27 -> J_<Role>.
    seen_stages = 0
    trees = defaultdict(lambda: {"intervals": 0, **{f"{c}_wall_s": 0.0 for c in TREE_COLS}, **{f"{c}_cpu_s": 0.0 for c in TREE_COLS}})

    last_phase_key = None

    for line in log_path.read_text().splitlines():
        if line.startswith("AGY-RUN|"):
            _, role, w, c = line.split("|")
            if (proving and role == "prove") or (not proving and role == "verify"):
                run_wall = float(w)
                run_cpu = float(c)
        elif line.startswith("ASTRA-PHASE|"):
            parts = line.split("|")
            _, kind, name, w = parts[:4]
            cnts = [int(x) for x in parts[4:]]
            wf = float(w)
            last_phase_key = (kind, name)
            if kind == "stage":
                stages_wall[name] = wf
                stages_dev[name] = cnts
                seen_stages += 1
            else:
                grp = bucket_block_mark(kind, name)
                bg = block_groups[grp]
                bg["wall_s"] += wf
                bg["intervals"] += 1
                for i, v in enumerate(cnts):
                    bg["counters"][i] += v
                bm = block_marks[f"{kind}/{name}"]
                bm["wall_s"] += wf
                bm["intervals"] += 1
                for i, v in enumerate(cnts):
                    bm["counters"][i] += v
        elif line.startswith("B6B-CPU|"):
            _, kind, name, c = line.split("|")
            cf = float(c)
            if kind == "stage":
                stages_cpu[name] = cf
            else:
                grp = bucket_block_mark(kind, name)
                block_groups[grp]["cpu_s"] += cf
                block_marks[f"{kind}/{name}"]["cpu_s"] += cf
        elif line.startswith("B6B-DETAIL|"):
            _, name, w, c = line.split("|")
            d = b6b_details[name]
            d["wall_s"] += float(w)
            d["cpu_s"] += float(c)
            d["intervals"] += 1
        elif line.startswith("J-DETAIL|"):
            _, name, w, c = line.split("|")
            d = j_details[name]
            d["wall_s"] += float(w)
            d["cpu_s"] += float(c)
            d["intervals"] += 1
        elif line.startswith("TREE2|"):
            parts = line.split("|")
            role = parts[1]
            vals = [float(x) for x in parts[2:]]
            assert len(vals) == 16
            if seen_stages == 0:
                scope = f"J_commit_{role}"
            elif seen_stages <= 26:
                scope = f"block_{role}"
            else:
                scope = f"J_finish_{role}"
            rec = trees[scope]
            rec["intervals"] += 1
            for i, col in enumerate(TREE_COLS):
                rec[f"{col}_wall_s"] += vals[2 * i]
                rec[f"{col}_cpu_s"] += vals[2 * i + 1]
        elif line.startswith("B6B-TABLE|"):
            _, _slot, route = line.split("|")
            table_routes[route] += 1
        elif line.startswith("B6B-WIDE|"):
            parts = line.split("|")
            wide_samples[parts[1]] = {
                "calls": int(parts[2]),
                "chunks": int(parts[3]),
                "rows": int(parts[4]),
                "words": int(parts[5]),
                "seconds": float(parts[6]),
                "fallbacks": int(parts[7]),
            }
        elif line.startswith("B6B-FFOLD|"):
            parts = line.split("|")
            ffold_samples[parts[1]] = {
                "calls": int(parts[2]),
                "rounds": int(parts[3]),
                "fallbacks": int(parts[4]),
                "seconds": float(parts[5]),
            }
        elif line.startswith("B6B-A12|"):
            _, name, data = line.split("|")
            a12_samples[name] = json.loads(data)

    assert set(stages_wall) == {str(i) for i in range(28)}, f"expected 28 stages, got {sorted(stages_wall)}"
    assert run_wall is not None and run_cpu is not None, "missing AGY-RUN total wall/cpu"

    def fmt_group(g):
        out = {"wall_s": g["wall_s"], "cpu_s": g["cpu_s"], "intervals": g["intervals"]}
        for i, cname in enumerate(COUNTERS):
            out[cname] = g["counters"][i]
        return out

    groups_out = {k: fmt_group(v) for k, v in sorted(block_groups.items())}
    marks_out = {k: fmt_group(v) for k, v in sorted(block_marks.items())}

    res = {
        "run_total_wall_s": run_wall,
        "run_total_cpu_s": run_cpu,
        "effective_parallelism_x": (run_cpu / run_wall) if run_wall > 0 else 0.0,
        "stage_wall_s": [stages_wall[str(i)] for i in range(28)],
        "stage_cpu_s": [stages_cpu[str(i)] for i in range(28)],
        "stage_sum_wall_s": sum(stages_wall.values()),
        "stage_sum_cpu_s": sum(stages_cpu.values()),
        "outside_stages_wall_s": run_wall - sum(stages_wall.values()),
        "outside_stages_cpu_s": run_cpu - sum(stages_cpu.values()),
        "block_groups": groups_out,
        "b6b_details": dict(sorted(b6b_details.items())),
        "j_details": dict(sorted(j_details.items())),
        "trees": dict(sorted(trees.items())),
        "slot_table_routes": dict(sorted(table_routes.items())),
        "block_marks": marks_out,
    }

    if proving:
        # Four exact non-overlapping buckets covering 100% of prove_classify_run wall AND CPU:
        # 1) First stage (26 blocks): source_A + source_H + M + slots
        #    (also report A/H wide source commits separately from M + slots!)
        fs_keys = ("source_A", "source_H", "M", "slots")
        first_stage_wall = sum(groups_out[k]["wall_s"] for k in fs_keys)
        first_stage_cpu = sum(groups_out[k]["cpu_s"] for k in fs_keys)

        # 2) Towers and W2 encoding (26 blocks): tower + tower_wire
        tw_keys = ("tower", "tower_wire")
        towers_wall = sum(groups_out[k]["wall_s"] for k in tw_keys)
        towers_cpu = sum(groups_out[k]["cpu_s"] for k in tw_keys)

        # 3) Boundaries and J: j_boundary_commit (stage 0) + j_boundary_finish (stage 27)
        jb_wall = j_details["j_boundary_commit"]["wall_s"] + j_details["j_boundary_finish"]["wall_s"]
        jb_cpu = j_details["j_boundary_commit"]["cpu_s"] + j_details["j_boundary_finish"]["cpu_s"]

        # 4) Everything else: sealing pass, NTT init, IN-C/OUT-C endpoints, block_prep,
        #    stage_wire, frame packing, and any remaining unmarked overhead so all 4 sum to 100.0%!
        other_wall = run_wall - first_stage_wall - towers_wall - jb_wall
        other_cpu = run_cpu - first_stage_cpu - towers_cpu - jb_cpu

        def share(val, tot):
            return 100.0 * val / tot if tot > 0 else 0.0

        res["four_bucket_partition"] = {
            "first_stage_blocks": {
                "wall_s": first_stage_wall,
                "wall_pct": share(first_stage_wall, run_wall),
                "cpu_s": first_stage_cpu,
                "cpu_pct": share(first_stage_cpu, run_cpu),
                "parallelism_x": first_stage_cpu / first_stage_wall if first_stage_wall > 0 else 0.0,
                "breakdown": {
                    "source_A_wide_commit": {"wall_s": groups_out["source_A"]["wall_s"], "cpu_s": groups_out["source_A"]["cpu_s"]},
                    "source_H_wide_commit": {"wall_s": groups_out["source_H"]["wall_s"], "cpu_s": groups_out["source_H"]["cpu_s"]},
                    "M_mask_commit_and_open": {"wall_s": groups_out["M"]["wall_s"], "cpu_s": groups_out["M"]["cpu_s"]},
                    "slots_598_arguments": {"wall_s": groups_out["slots"]["wall_s"], "cpu_s": groups_out["slots"]["cpu_s"]},
                },
            },
            "towers_and_w2_encoding": {
                "wall_s": towers_wall,
                "wall_pct": share(towers_wall, run_wall),
                "cpu_s": towers_cpu,
                "cpu_pct": share(towers_cpu, run_cpu),
                "parallelism_x": towers_cpu / towers_wall if towers_wall > 0 else 0.0,
                "breakdown": {
                    "direct_tower_prove": b6b_details["direct_tower"],
                    "direct_tower_wire_encode": b6b_details["direct_tower_wire"],
                    "make_claims": b6b_details["make_claims"],
                    "bind_claims": b6b_details["bind_claims"],
                    "first_total": b6b_details["first"],
                    "first_fold": b6b_details["first_fold"],
                    "switch_pack": b6b_details["switch_pack"],
                    "w2_commit": b6b_details["w2_commit"],
                    "open_old_columns": b6b_details["open_old_columns"],
                    "w2_batch": b6b_details["w2_batch"],
                    "second_w3": b6b_details["second"],
                    "w3_batch": b6b_details["w3_batch"],
                    "third_w4": b6b_details["third"],
                    "w4_batch": b6b_details["w4_batch"],
                    "base": b6b_details["base"],
                },
            },
            "boundaries_and_j": {
                "wall_s": jb_wall,
                "wall_pct": share(jb_wall, run_wall),
                "cpu_s": jb_cpu,
                "cpu_pct": share(jb_cpu, run_cpu),
                "parallelism_x": jb_cpu / jb_wall if jb_wall > 0 else 0.0,
                "breakdown": {
                    "j_boundary_commit_stage0": j_details["j_boundary_commit"],
                    "j_pair_prepare": j_details["j_pair_prepare"],
                    "j_source_commit": j_details["j_source_commit"],
                    "j_boundary_finish_stage27": j_details["j_boundary_finish"],
                    "j_into_wide": j_details["j_into_wide"],
                    "j_tower_prove": j_details["j_tower_prove"],
                    "j_first": j_details["j_first"],
                    "j_first_fold": j_details["j_first_fold"],
                    "j_switch_pack": j_details["j_switch_pack"],
                    "j_w2_commit": j_details["j_w2_commit"],
                    "j_open_cols": j_details["j_open_cols"],
                    "j_w2_batch": j_details["j_w2_batch"],
                    "j_second": j_details["j_second"],
                    "j_w3_batch": j_details["j_w3_batch"],
                    "j_third": j_details["j_third"],
                    "j_w4_batch": j_details["j_w4_batch"],
                    "j_base": j_details["j_base"],
                },
            },
            "everything_else": {
                "wall_s": other_wall,
                "wall_pct": share(other_wall, run_wall),
                "cpu_s": other_cpu,
                "cpu_pct": share(other_cpu, run_cpu),
                "parallelism_x": other_cpu / other_wall if other_wall > 0 else 0.0,
                "breakdown": {
                    "run_sealing_pass": b6b_details["run_sealing_pass"],
                    "ntt_tables": b6b_details["ntt_tables"],
                    "stage_in_c_prove": j_details["stage_in_c_prove"],
                    "pack_input_frame": j_details["pack_input_frame"],
                    "stage_out_c_prove": j_details["stage_out_c_prove"],
                    "pack_output_frame": j_details["pack_output_frame"],
                    "block_prep_and_witness_sealed": {"wall_s": groups_out["block_prep"]["wall_s"], "cpu_s": groups_out["block_prep"]["cpu_s"]},
                    "block_frame_encode_and_sink": {"wall_s": groups_out["stage_wire"]["wall_s"], "cpu_s": groups_out["stage_wire"]["cpu_s"]},
                    "other_block_marks": {"wall_s": groups_out.get("other", {}).get("wall_s", 0.0), "cpu_s": groups_out.get("other", {}).get("cpu_s", 0.0)},
                },
            },
        }
        if wide_samples:
            res["metal_wide_total"] = wide_samples["27"]
            res["metal_wide_stage0_j_commit"] = wide_samples["0"]
            res["metal_wide_blocks_1_26"] = {
                k: wide_samples["26"][k] - wide_samples["0"][k] for k in wide_samples["27"]
            }
            res["metal_wide_stage27_j_finish"] = {
                k: wide_samples["27"][k] - wide_samples["26"][k] for k in wide_samples["27"]
            }
        if ffold_samples:
            res["metal_first_fold_total"] = ffold_samples["27"]
        if a12_samples:
            res["a12_all_stages"] = dict(zip(A12_NAMES, a12_samples["27"], strict=True))
            res["a12_trained_blocks"] = dict(
                zip(
                    A12_NAMES,
                    (b - a for a, b in zip(a12_samples["0"], a12_samples["26"], strict=True)),
                    strict=True,
                )
            )
    return res


def summarize(work: Path, out_json: Path) -> dict:
    req_dir = work / "j-request"
    prove_meta = json.loads((work / "prove.summary.json").read_bytes())
    verify_meta = json.loads((work / "verify.summary.json").read_bytes())
    for m in (prove_meta, verify_meta):
        m.get("settings", {}).pop("HL_OWNER_PRIVATE_DIR", None)
    fixture_meta = json.loads((work / "fixture.json").read_bytes())
    receipt_dir = req_dir / "public/receipt"

    # Compute exact J receipt census & frame hashes
    seg_bytes = []
    seg_shas = []
    for i in range(28):
        p = receipt_dir / f"segment-{i:03d}.bin"
        seg_bytes.append(p.stat().st_size)
        seg_shas.append(sha256_file(p))
    base.require(sum(seg_bytes) == prove_meta["event"]["receipt_bytes"], "segment bytes sum matches proved event")
    frame_set_sha = hashlib.sha256(
        json.dumps(seg_shas, separators=(",", ":")).encode()
    ).hexdigest()

    prove_phases = parse_log(req_dir / "prove.native.log", True)
    verify_phases = parse_log(req_dir / "verify.native.log", False)

    payload = {
        "task": "Queue Item (4) — Instrumented trained J (w16b6j-dev-only/1) request at HEAD",
        "date_utc": "2026-11-30",
        "head_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip(),
        "profile": J_PROFILE,
        "flag": J_FLAG,
        "patch_sha256": sha256_file(HERE / "j_phase_clocks.patch"),
        "fixture": fixture_meta,
        "prover_meta": prove_meta,
        "verifier_meta": verify_meta,
        "receipt": {
            "proof_bytes": sum(seg_bytes),
            "statement_bytes": verify_meta["statement_bytes"],
            "total_bytes": sum(seg_bytes) + verify_meta["statement_bytes"],
            "segments": 28,
            "segment_bytes": seg_bytes,
            "segment_sha256": seg_shas,
            "frame_set_sha256": frame_set_sha,
            "statement_sha256": verify_meta["statement_sha256"],
            "trained_statement_identity": verify_meta["model_pin"],
            "verdict": verify_meta["event"]["verdict"],
            "whole_run_floor_bits": verify_meta["event"]["whole_run_floor_bits"],
        },
        "prove": prove_phases,
        "verify": verify_phases,
    }
    out_json.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {out_json} ({out_json.stat().st_size} bytes)")
    return payload


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=("fixture", "prove", "verify", "summarize"))
    ap.add_argument("work", type=Path)
    ap.add_argument("--binary", type=Path)
    ap.add_argument("--out-json", type=Path)
    args = ap.parse_args()
    os.umask(0o077)
    work = args.work.resolve(strict=True)
    if args.cmd == "fixture":
        print(json.dumps(run_fixture(work), indent=2))
    elif args.cmd in ("prove", "verify"):
        base.require(args.binary is not None, "--binary required")
        run_native(work, args.cmd, args.binary.resolve(strict=True))
    elif args.cmd == "summarize":
        base.require(args.out_json is not None, "--out-json required")
        summarize(work, args.out_json)


if __name__ == "__main__":
    main()
