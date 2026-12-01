#!/usr/bin/env python3
"""Observe only original383 and automatically seal385, without native work."""
import ast
import datetime
import json
import os
from pathlib import Path
import time

import seal_identity_packaging385 as seal
from d78_public_transcript186 import require
from run_compact_batch329 import HERE, sha, write_new

OUT = HERE / "d78-identity-finisher386"
TERMINAL = HERE / "d78-large-identity-recovery383/attempt-000/terminal.json"
SPEC_SHA = "e31c057c97d735d5895c1bc0686e2af36cd21fb8689ecfa0600827ff5507fbf3"


def main():
    require(not OUT.exists() and not seal.OUTPUT.exists(), "identity finisher or final seal exists; observe original")
    require(sha(seal.recovery.SPEC) == SPEC_SHA, "fixed original383 spec;may wait for approved launch")
    seal.recovery.verify(json.loads(seal.recovery.SPEC.read_text()))
    source = HERE / "seal_identity_packaging385.py"
    seal_sha = sha(source)
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(source.read_text()))), "seal checks survive -O")
    OUT.mkdir()
    write_new(OUT / "launch.json", {"pid": os.getpid(), "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "original383_spec_sha256": SPEC_SHA, "seal385_source_sha256": seal_sha,
              "finisher_source_sha256": sha(Path(__file__).resolve()), "max_wait_seconds": 14400,
              "new_native_work_started": False, "new_host_requests": 0})
    print(json.dumps({"status": "WAITING_ON_ORIGINAL383_THEN_AUTOMATIC_SEAL385", "pid": os.getpid(), "new_host_requests": 0}), flush=True)
    started, exit_code, result = time.monotonic(), 1, {}
    try:
        while not TERMINAL.exists():
            require(time.monotonic() - started < 14400, "observation timeout; original383 left untouched")
            time.sleep(10)
        launch = json.loads((TERMINAL.parent / "launch.json").read_text())
        require(launch["spec_sha256"] == SPEC_SHA, "original383 launch required")
        require(TERMINAL.is_file() and not TERMINAL.is_symlink() and json.loads(TERMINAL.read_text())["exit"] == 0, "original383 failed;withhold combined success seal")
        require(sha(source) == seal_sha and sha(seal.recovery.SPEC) == SPEC_SHA, "fixed final seal or original scope changed")
        seal.main()
        result = {"status": "ORIGINAL383_PASSED_AND_COMBINED_INTEGRATION385_SEALED", "seal_sha256": sha(seal.OUTPUT)}
        exit_code = 0
    except Exception as exc:
        result = {"status": "FINAL_IDENTITY_SEAL_WITHHELD", "reason": str(exc), "exception": type(exc).__name__}
        raise
    finally:
        write_new(OUT / "terminal.json", {**result, "exit": exit_code, "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  "wait_wall_seconds": time.monotonic() - started, "new_native_work_started": False, "new_host_requests": 0})


if __name__ == "__main__":
    main()
