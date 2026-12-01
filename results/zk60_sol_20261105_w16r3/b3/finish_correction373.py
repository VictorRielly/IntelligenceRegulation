#!/usr/bin/env python3
"""Finish the already running368 batch without another user prompt.

Read the original terminal marker, then run the lightweight370 evidence seal.
Never launch native work, retry a failed batch, signal a process or alter its
source, guards, logs or permission settings. A timeout leaves the batch alone.
"""
import datetime
import json
import os
from pathlib import Path
import time

import seal_independent_review370 as seal
from d78_public_transcript186 import require
from run_compact_batch329 import HERE, sha, write_new

OUT = HERE / "d78-postrun-seal373"
TERMINAL = HERE / "d78-correction-bundle368/attempt-000/terminal.json"
MAX_WAIT_SECONDS = 4 * 60 * 60


def main():
    require(not OUT.exists(), "post-run finisher already exists; observe original handle")
    audit_path = HERE / "D78_SEAL_PREPARATION_372.json"
    audit = json.loads(audit_path.read_text())
    require(audit["status"] == "POST_CORRECTION_SEAL370_PREFLIGHT_AND_ACTUAL_GUARD_CONTROLS_PASS", "audited post-run seal required")
    for name, expected in audit["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "post-run input changed: " + name)
    seal.preflight()
    require((TERMINAL.parent / "launch.json").is_file(), "original368 must already be launched")
    OUT.mkdir()
    write_new(OUT / "launch.json", {
        "pid": os.getpid(), "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "original_bundle_spec_sha256": sha(seal.bundle.SPEC),
        "seal_preparation_sha256": sha(audit_path),
        "finisher_sha256": sha(Path(__file__).resolve()),
        "max_wait_seconds": MAX_WAIT_SECONDS, "new_native_work": False,
    })
    print(json.dumps({"status": "WAITING_ON_ORIGINAL368_THEN_SEAL370", "pid": os.getpid(), "new_host_requests": 0}), flush=True)
    started = time.monotonic()
    code, result = 1, {}
    try:
        while not TERMINAL.exists():
            require(time.monotonic() - started < MAX_WAIT_SECONDS, "observation timeout; original batch left untouched")
            time.sleep(10)
        require(TERMINAL.is_file() and not TERMINAL.is_symlink(), "regular original terminal marker required")
        terminal = json.loads(TERMINAL.read_text())
        require(terminal["exit"] == 0, "original368 failed; withhold successful integration seal")
        seal.main()
        result = {"status": "ORIGINAL368_COMPLETED_AND_INTEGRATION370_SEALED", "seal_sha256": sha(seal.OUTPUT)}
        code = 0
    except Exception as exc:
        result = {"status": "POSTRUN_SEAL_WITHHELD", "reason": str(exc), "exception": type(exc).__name__}
        raise
    finally:
        write_new(OUT / "terminal.json", {
            **result, "exit": code, "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "wait_wall_seconds": time.monotonic() - started,
            "new_native_work_started": False, "new_host_requests": 0,
        })


if __name__ == "__main__":
    main()
