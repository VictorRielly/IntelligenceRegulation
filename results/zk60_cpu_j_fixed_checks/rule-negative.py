#!/usr/bin/env python3
"""Require the installed block cut to reject the older tower step."""
from pathlib import Path
import re
import subprocess
import sys

record, positive = map(Path, sys.argv[1:])
work = positive / "rule-control"
work.mkdir()
source = record / "lean" / "FixedRuleInterface.lean"
text = source.read_text()
old = "let t ← towerStepR lr H J"
new = "let t ← towerStep H J"
if text.count(old) != 1:
    raise SystemExit("expected one rule-specific tower call")
(work / source.name).write_text(text.replace(old, new))
with (work / "proof.log").open("w") as log:
    run = subprocess.run(["lean", source.name], cwd=work, stdout=log,
                         stderr=subprocess.STDOUT, timeout=60)
output = (work / "proof.log").read_text()
lines = text.splitlines()
lo = next(i for i, line in enumerate(lines, 1) if line.startswith("theorem block_cutR "))
hi = next(i for i, line in enumerate(lines, 1) if line.startswith("theorem block_cutR_some "))
errors = [int(n) for n in re.findall(r"^FixedRuleInterface\.lean:(\d+):\d+: error", output, re.M)]
if run.returncode == 0 or not any(lo <= n < hi for n in errors):
    raise SystemExit("old tower step did not fail the intended block cut")
if re.search(r"maximum recursion|maximum number of heartbeats|deterministic timeout|out of memory|interrupted|timed out", output, re.I):
    raise SystemExit("a resource failure is not a rejected rule-entry proof")
print("CONTROL old-tower-step: intended rule-entry proof rejected")
