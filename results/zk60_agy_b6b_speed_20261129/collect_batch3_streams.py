#!/usr/bin/env python3
"""Collect completed Batch 3 matched stream arms without writing into Astra's folder.

Exact copy of `check_speed_batch3.py` `collect` logic, differing only in:
1. Writing publication copies into `results/zk60_agy_b6b_speed_20261129/batch3_streams/`
   (and `work`) instead of `results/zk60_astra_20261026/app_small_receipt_20261129/`.
2. Also recording any excluded stopped attempt records found under `stream-slots-*`
   into `D84_BATCH3_EXCLUDED_ATTEMPTS.json` alongside the gate record.
"""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
ASTRA = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
OUT_DIR = HERE / "batch3_streams"

sys.path.insert(0, str(ASTRA))
import check_speed_batch3 as b3
import measure_d65_pair as stream
from boundary_run import require, sha
from check_revision2_integration import read
from collect_batch2_gate import guard, record
from release_coin_checks import release_evidence


def collect_all(root: Path, out_dir: Path) -> dict:
    source = read(root / "source.json")
    q = read(root / "qualification.json")
    require(q["source_sha256"] == sha(root / "source.json") and q["commit"] == source["commit"],
            "regression gate completed")

    comparisons = {}
    publications = []
    run_ids = set()
    excluded = []
    for slots in (1, 6):
        group = root / f"stream-slots-{slots}"
        for ex_dir in sorted(group.glob("excluded-stopped-*")):
            rec_path = ex_dir / "EXCLUDED_STOPPED_ATTEMPT.json"
            if rec_path.is_file():
                excluded.append(read(rec_path))
        stream.collect(group, verify_existing=True)
        for arm in ("installed", "small"):
            run_id = guard(group / f"stream-{arm}.guard.json")["run_id"]
            require(run_id not in run_ids, "each slot and profile has its own isolated completed run")
            run_ids.add(run_id)
        comparisons[slots] = b3.compare(root, slots)
        publications.append((
            f"D84_BATCH3_MATCHED_STREAM_SLOTS_{slots}.json",
            (group / "D65_MATCHED_STREAM.json").read_bytes(),
        ))

    final = dict(
        status="passed",
        **q,
        slot_comparisons=comparisons,
        slot_selection=b3.select_slots(comparisons),
        component_controls=read(root / "components.json"),
        release_coin_checks=release_evidence(root, source["commit"], q["builds"]),
        source_manifest_sha256=source["manifest_sha256"],
        native_git_tree=source["native_git_tree"],
        excluded_stopped_attempts=excluded,
    )
    payload = (json.dumps(final, indent=2, allow_nan=False) + "\n").encode()
    require(re.search(rb"/(?:Users|private|tmp)/", payload) is None, "portable gate record")

    excluded_payload = (json.dumps(
        dict(scope="Excluded incomplete stopped attempts; never included in metrics or selection.",
             excluded_stopped_attempts=excluded),
        indent=2, allow_nan=False,
    ) + "\n").encode()
    require(re.search(rb"/(?:Users|private|tmp)/", excluded_payload) is None, "portable excluded record")

    report_md = b3.report(final)
    if excluded:
        notes = [
            f"- Guard `{e['guard_id']}` (`{e['arm']}`, slots={e['first_fold_slots']}): "
            f"{e['proved_requests']} proved, {e['checked_requests']} checked; "
            f"`serve.log` `{e['serve_log_sha256'][:12]}…`, `check-serve.log` `{e['check_serve_log_sha256'][:12]}…` — "
            f"{e['reason']}"
            for e in excluded
        ]
        report_md += "\n## Excluded stopped attempts\n\n" + "\n".join(notes) + "\n"
    report_bytes = report_md.encode()
    require(re.search(rb"/(?:Users|private|tmp)/", report_bytes) is None, "portable report")

    out_dir.mkdir(parents=True, exist_ok=True)
    written = {}
    for name, data in (
        *publications,
        ("D84_BATCH3_EXCLUDED_ATTEMPTS.json", excluded_payload),
        ("D84_BATCH3_INTEGRATION_GATE.json", payload),
        ("D84_BATCH3_INTEGRATION_REPORT.md", report_bytes),
    ):
        for folder in (root, out_dir):
            record(folder / name, data)
        written[name] = hashlib.sha256(data).hexdigest()

    return dict(
        commit=final["commit"],
        selected_slots=final["slot_selection"]["selected_slots"],
        within_two_percent=final["slot_selection"]["within_two_percent"],
        written_sha256=written,
        excluded_count=len(excluded),
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("--out-dir", type=Path, default=OUT_DIR)
    args = p.parse_args()
    root = args.work.resolve(strict=True)
    os.umask(0o077)
    require(root.is_dir() and not root.stat().st_mode & 0o077 and not root.is_relative_to(REPO),
            "private scratch outside the checkout")
    with (root / "batch3.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        summary = collect_all(root, args.out_dir.resolve())
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
