#!/usr/bin/env python3
"""Parse W16B6B HL_PB_TIMING=1 prove.native.log + result.json into aligned phase tables.

Produces both JSON and Markdown summaries matching the shared phase schema agreed
between Astra and Antigravity on 2026-11-29T18:49:32Z. Contains only public
shapes, phase durations, byte counts, and dispatch counters (no witness values,
keys, salts, or host paths).
"""

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

PB_ROW_RE = re.compile(
    r"^PB-TIMING prove \|\s*(?P<phase>.+?)\s*\|\s*(?P<half>[^|]*?)\s*\|\s*(?P<sec>[0-9.]+)\s*\|"
)
KV_RE = re.compile(r"([a-zA-Z0-9_]+)=([^\s]+)")


def parse_kv(line: str) -> dict:
    out = {}
    for k, v in KV_RE.findall(line):
        try:
            if "." in v:
                out[k] = float(v)
            else:
                out[k] = int(v)
        except ValueError:
            out[k] = v
    return out


def classify_pb_phase(phase: str, half: str) -> str:
    """Map each PB-TIMING prove row of a block onto Astra's exact disjoint schema."""
    p = phase.strip()
    h = half.strip()
    if p in ("SUM OF PHASES", "WALL CLOCK OF THE CALL", "unaccounted (wall - sum)"):
        return "_meta"
    # Slot arguments first (all 23 slots, never misattributed to M or other buckets)
    if p.startswith("slot ") or h in ("norm", "attention", "feed-forward", "residual", "lookup-table", "endpoints"):
        return "slot_arguments"
    # Sequential boundary work (matches Astra's phase_results.py)
    if p.startswith("run: boundary B_k commitment") or p.startswith("run: boundary B_(k-1) opening"):
        return "sequential_boundary_work"
    # Source-A commit
    if p.startswith("A: commit ("):
        return "source_a_commit"
    # Source-H commit
    if p.startswith("H: commit ("):
        return "source_h_commit"
    # Mask opening strictly M's own commit & open (matches Astra's 18:59Z check)
    if p.startswith("M: mask commit (") or p.startswith("open M ("):
        return "mask_opening"
    # B6b attached tower (prove + wire encode) vs legacy A/H openings
    if p.startswith("open A+H compact (") or p.startswith("open B6b ") or p.startswith("B6b "):
        return "b6b_attached_tower"
    if p.startswith("open A (") or p.startswith("open H ("):
        return "legacy_ah_openings"
    # Everything else inside block (witness load/build, planes, setup, non-tower framing)
    return "other_block_work"


def parse_log(log_path: Path, result_json_path: Path | None) -> dict:
    raw_pb_phases = defaultdict(lambda: {"half": "", "seconds": 0.0, "count": 0})
    pb_blocks_wall = []
    pb_blocks_sum = []
    buckets = defaultdict(float)

    trees_by_role = defaultdict(lambda: defaultdict(float))
    trees_count = defaultdict(int)
    trees_meta = {}

    b6b_phase_sums = defaultdict(float)
    b6b_phase_count = 0
    b6b_tower_sums = defaultdict(float)
    b6b_tower_count = 0
    b6b_src_sums = defaultdict(float)
    b6b_src_count = 0
    b6b_prove_sums = defaultdict(float)
    b6b_prove_count = 0
    stages = {}
    gpu_stats = {}
    wide_stats = {}
    proved_event = {}
    segment_sizes = []

    with log_path.open("r", encoding="utf-8", errors="replace") as f:
        for line in f:
            s = line.strip()
            if s.startswith('{"event":"proved"'):
                ev = json.loads(s)
                for k in ("verdict", "policy", "segments", "receipt_bytes", "prove_seconds", "whole_run_floor_bits", "total_seconds"):
                    if k in ev:
                        proved_event[k] = ev[k]
                continue
            if s.startswith('{"event":"segment"'):
                ev = json.loads(s)
                if "bytes" in ev:
                    segment_sizes.append(int(ev["bytes"]))
                continue
            if s.startswith("PB-TIMING prove |"):
                m = PB_ROW_RE.match(s)
                if m:
                    phase = m.group("phase").strip()
                    half = m.group("half").strip()
                    sec = float(m.group("sec"))
                    if phase == "WALL CLOCK OF THE CALL":
                        pb_blocks_wall.append(sec)
                    elif phase == "SUM OF PHASES":
                        pb_blocks_sum.append(sec)
                    elif phase == "unaccounted (wall - sum)":
                        pass
                    else:
                        entry = raw_pb_phases[phase]
                        entry["half"] = half
                        entry["seconds"] += sec
                        entry["count"] += 1
                        buckets[classify_pb_phase(phase, half)] += sec
            elif s.startswith("B6B-TREE "):
                kv = parse_kv(s)
                role = str(kv.get("role", "unknown"))
                trees_count[role] += 1
                trees_meta[role] = {
                    "rows": kv.get("rows"),
                    "log_n": kv.get("log_n"),
                }
                for k, v in kv.items():
                    if k.endswith("_ms") and isinstance(v, (int, float)):
                        trees_by_role[role][k] += float(v)
            elif s.startswith("B6B-PHASE "):
                kv = parse_kv(s)
                b6b_phase_count += 1
                for k, v in kv.items():
                    if isinstance(v, (int, float)):
                        b6b_phase_sums[k] += float(v)
            elif s.startswith("B6B-TOWER "):
                kv = parse_kv(s)
                b6b_tower_count += 1
                for k, v in kv.items():
                    if isinstance(v, (int, float)):
                        b6b_tower_sums[k] += float(v)
            elif s.startswith("B6B-SRC "):
                kv = parse_kv(s)
                b6b_src_count += 1
                for k, v in kv.items():
                    if isinstance(v, (int, float)):
                        b6b_src_sums[k] += float(v)
            elif s.startswith("B6B-PROVE "):
                kv = parse_kv(s)
                b6b_prove_count += 1
                for k, v in kv.items():
                    if isinstance(v, (int, float)):
                        b6b_prove_sums[k] += float(v)
            elif s.startswith("B6B-STAGE "):
                kv = parse_kv(s)
                st = str(kv.get("stage", "unknown"))
                stages[st] = kv
            elif s.startswith("B6B-GPU-STATS "):
                gpu_stats = parse_kv(s)
            elif s.startswith("B6B-WIDE-STATS "):
                wide_stats = parse_kv(s)

    result_meta = {}
    if proved_event:
        result_meta["prove_seconds"] = proved_event.get("prove_seconds", 0.0)
        result_meta["total_seconds"] = proved_event.get("total_seconds", 0.0)
        result_meta["proof_bytes"] = proved_event.get("receipt_bytes", 0)
        result_meta["segment_count"] = proved_event.get("segments", len(segment_sizes))
        result_meta["whole_run_floor_bits"] = proved_event.get("whole_run_floor_bits")
        result_meta["verdict"] = proved_event.get("verdict")
        result_meta["policy"] = proved_event.get("policy")
    if result_json_path and result_json_path.exists():
        data = json.loads(result_json_path.read_text(encoding="utf-8"))
        for k in (
            "profile",
            "prove_seconds",
            "total_seconds",
            "proof_bytes",
            "tar_bytes",
            "segment_count",
            "receipt_sha256",
            "tar_sha256",
            "parameter_line",
        ):
            if k in data:
                result_meta[k] = data[k]

    n_blocks = len(pb_blocks_wall)
    in_s = (stages.get("IN-C", {}).get("prove_ms", 0.0) + stages.get("IN-C", {}).get("wire_ms", 0.0)) / 1000.0
    out_s = (stages.get("OUT-C", {}).get("prove_ms", 0.0) + stages.get("OUT-C", {}).get("wire_ms", 0.0)) / 1000.0
    endpoints_s = in_s + out_s

    # Use direct B6B-TREE measurements for source A, source H, W2, W3, W4, BaseMask
    tree_summary = {}
    for role, sums in sorted(trees_by_role.items()):
        cnt = trees_count[role]
        tree_summary[role] = {
            "count": cnt,
            **trees_meta.get(role, {}),
            "total_s": {k.replace("_ms", "_s"): round(v / 1000.0, 4) for k, v in sorted(sums.items())},
            "mean_ms": {k: round(v / cnt, 3) for k, v in sorted(sums.items())},
        }

    # Build clean top-level and block-core summaries
    b6b_src_a_s = tree_summary.get("A", {}).get("total_s", {}).get("total_s", 0.0)
    b6b_src_h_s = tree_summary.get("H", {}).get("total_s", {}).get("total_s", 0.0)
    b6b_tower_prove_s = b6b_prove_sums.get("prove_attached_ms", 0.0) / 1000.0
    b6b_tower_claims_s = b6b_prove_sums.get("claims_ms", 0.0) / 1000.0

    pb_sorted = sorted(
        (
            {
                "phase": k,
                "half": v["half"],
                "bucket": classify_pb_phase(k, v["half"]),
                "count": v["count"],
                "total_s": round(v["seconds"], 4),
                "mean_ms": round(1000.0 * v["seconds"] / max(v["count"], 1), 3),
            }
            for k, v in raw_pb_phases.items()
        ),
        key=lambda x: -x["total_s"],
    )

    summary = {
        "result_meta": result_meta,
        "blocks_measured": n_blocks,
        "pb_blocks_wall_sum_s": round(sum(pb_blocks_wall), 4),
        "pb_blocks_phase_sum_s": round(sum(pb_blocks_sum), 4),
        "endpoints": {
            "in_c_s": round(in_s, 4),
            "out_c_s": round(out_s, 4),
            "total_s": round(endpoints_s, 4),
            "raw": stages,
        },
        "pb_buckets_s": {k: round(v, 4) for k, v in sorted(buckets.items())},
        "b6b_direct_s": {
            "source_a_tree_s": round(b6b_src_a_s, 4),
            "source_h_tree_s": round(b6b_src_h_s, 4),
            "tower_claims_s": round(b6b_tower_claims_s, 4),
            "tower_prove_attached_s": round(b6b_tower_prove_s, 4),
            "src_hook": {k.replace("_ms", "_s"): round(v / 1000.0, 4) for k, v in sorted(b6b_src_sums.items())},
            "tower_rungs": {k.replace("_ms", "_s"): round(v / 1000.0, 4) for k, v in sorted(b6b_tower_sums.items())},
            "first_fold_split": {k.replace("_ms", "_s"): round(v / 1000.0, 4) for k, v in sorted(b6b_phase_sums.items())},
        },
        "trees": tree_summary,
        "gpu_stats": gpu_stats,
        "wide_stats": wide_stats,
        "pb_phases": pb_sorted,
    }
    return summary


def format_markdown(summary: dict, title: str) -> str:
    meta = summary["result_meta"]
    prove_s = meta.get("prove_seconds", 0.0)
    b = summary["pb_buckets_s"]
    d = summary["b6b_direct_s"]
    tar_str = f"{meta['tar_bytes']:,} B" if "tar_bytes" in meta else "not measured"
    lines = [
        f"# {title}",
        "",
        f"- **Profile:** `{meta.get('profile', 'w16b6b-dev-only')}` (unregistered public-content development profile)",
        f"- **Total `prove_seconds`:** `{prove_s:.3f} s` (`total_seconds = {meta.get('total_seconds', 0.0):.3f} s`, `blocks = {summary['blocks_measured']}`)",
        f"- **Proof size:** `{meta.get('proof_bytes', 0):,} B` (`tar = {tar_str}`)",
        "",
        "## Top-Level Disjoint Breakdown",
        "",
        "| Phase | Total (s) | % of `prove_seconds` |",
        "|---|---:|---:|",
    ]
    ep = summary["endpoints"]["total_s"]
    bnd = b.get("sequential_boundary_work", 0.0)
    core_keys = [
        "source_a_commit",
        "source_h_commit",
        "slot_arguments",
        "mask_opening",
        "b6b_attached_tower",
        "legacy_ah_openings",
        "other_block_work",
    ]
    core_sum = sum(b.get(k, 0.0) for k in core_keys)
    pct = lambda x: (100.0 * x / prove_s) if prove_s > 0 else 0.0
    lines.append(f"| input/output endpoints (`IN-C` + `OUT-C`) | {ep:.3f} | {pct(ep):.1f}% |")
    lines.append(f"| sequential boundary work | {bnd:.3f} | {pct(bnd):.1f}% |")
    lines.append(f"| block cores ({summary['blocks_measured']} blocks) | {core_sum:.3f} | {pct(core_sum):.1f}% |")
    lines.append(f"| unaccounted / dispatcher / flush | {prove_s - ep - bnd - core_sum:.3f} | {pct(prove_s - ep - bnd - core_sum):.1f}% |")
    lines.append(f"| **total proof** | **{prove_s:.3f}** | **100.0%** |")

    lines += [
        "",
        "## Block-Core Breakdown (26 Blocks Total & Mean/Block)",
        "",
        "| Block-Core Phase | Total (s) | Mean/blk (s) | % of `prove_seconds` |",
        "|---|---:|---:|---:|",
    ]
    nb = max(summary["blocks_measured"], 1)
    for k, label in [
        ("source_a_commit", "source-A commit (`Oracle::commit(A)` + prep)"),
        ("source_h_commit", "source-H commit (`Oracle::commit(H)`)"),
        ("slot_arguments", "slot arguments (23 slots + LogUp)"),
        ("mask_opening", "mask opening (`M` commit + open)"),
        ("b6b_attached_tower", "B6b attached tower (`prove` + wire)"),
        ("other_block_work", "other block work (witness/planes/glue)"),
    ]:
        val = b.get(k, 0.0)
        lines.append(f"| {label} | {val:.3f} | {val / nb:.3f} | {pct(val):.1f}% |")

    lines += [
        "",
        "## B6b Tree Commitments Breakdown (`B6B-TREE`, All 26 Blocks)",
        "",
        "| Role | Rows | Log N | Total (s) | Alloc (s) | Coset (s) | Coeff Prep (s) | NTT Forward (s) | Hash Cols (s) | Salt Leaves (s) | Merkle (s) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for role in ("A", "H", "W2", "W3", "W4", "BaseMask"):
        if role not in summary["trees"]:
            continue
        t = summary["trees"][role]
        ts = t["total_s"]
        lines.append(
            f"| `{role}` | {t['rows']} | {t['log_n']} | {ts.get('total_s', 0):.3f} | "
            f"{ts.get('alloc_s', 0):.3f} | {ts.get('coset_s', 0):.3f} | "
            f"{ts.get('coeff_s', 0):.3f} | {ts.get('ntt_s', 0):.3f} | "
            f"{ts.get('hash_s', 0):.3f} | {ts.get('salt_s', 0):.3f} | {ts.get('merkle_s', 0):.3f} |"
        )

    lines += [
        "",
        "## B6b Tower Sub-Phases (`B6B-TOWER` & `B6B-PHASE`, All 26 Blocks)",
        "",
        "| Sub-Phase | Total (s) | Mean/blk (ms) |",
        "|---|---:|---:|",
    ]
    for k, v in d["tower_rungs"].items():
        lines.append(f"| `tower.{k}` | {v:.3f} | {1000.0 * v / nb:.1f} |")
    for k, v in d["first_fold_split"].items():
        lines.append(f"| `first.{k}` | {v:.3f} | {1000.0 * v / nb:.1f} |")

    if summary["gpu_stats"] or summary["wide_stats"]:
        lines += ["", "## Metal Dispatch Counters", ""]
        for k, v in sorted(summary["gpu_stats"].items()):
            lines.append(f"- `{k}` = `{v}`")
        for k, v in sorted(summary["wide_stats"].items()):
            lines.append(f"- `wide.{k}` = `{v}`")

    lines += [
        "",
        "## Top Raw `PB-TIMING` Phases (Top 25 by Total Seconds)",
        "",
        "| Phase | Half | Bucket | Total (s) | Mean (ms) | Count |",
        "|---|---|---|---:|---:|---:|",
    ]
    for row in summary["pb_phases"][:25]:
        lines.append(
            f"| `{row['phase']}` | {row['half']} | {row['bucket']} | {row['total_s']:.3f} | {row['mean_ms']:.1f} | {row['count']} |"
        )
    return "\n".join(lines) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("log", type=Path)
    ap.add_argument("--result-json", type=Path, default=None)
    ap.add_argument("--out-json", type=Path, required=True)
    ap.add_argument("--out-md", type=Path, required=True)
    ap.add_argument("--title", default="W16B6B Per-Phase Proving Profile")
    args = ap.parse_args()
    summary = parse_log(args.log, args.result_json)
    args.out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    args.out_md.write_text(format_markdown(summary, args.title), encoding="utf-8")
    print(f"wrote {args.out_json} and {args.out_md}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
