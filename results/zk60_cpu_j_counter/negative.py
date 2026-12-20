#!/usr/bin/env python3
from pathlib import Path
import os
import re
import subprocess
import sys

scratch = Path(sys.argv[1])
cases = [
    ("two-increments", "CounterNative", "theorem challenge_counter", "theorem absorb_counter",
     "after.counter.val = before.counter.val + 1", "after.counter.val = before.counter.val + 2"),
    ("insufficient-space", "CounterInstalled", "theorem initial_counter_room", "end SlotVerify.Counter",
     "(room : initial.counter.val + 819 ≤ U64.max)", "(room : initial.counter.val + 818 ≤ U64.max)"),
]
for name, module, start, end, old, new in cases:
    source = (scratch / "lean" / (module + ".lean")).read_text()
    a, b = source.index(start), source.index(end, source.index(start))
    section = source[a:b]
    if section.count(old) != 1:
        raise SystemExit("control target is not unique: " + name)
    source = source[:a] + section.replace(old, new) + source[b:]
    folder = scratch / name
    folder.mkdir()
    (folder / (module + ".lean")).write_text(source)
    env = dict(os.environ, LEAN_PATH=str(folder) + ":" + os.environ["LEAN_PATH"])
    result = subprocess.run(["lean", "-o", module + ".olean", module + ".lean"], cwd=folder,
                            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (folder / "proof.log").write_text(result.stdout)
    first = source[:a].count("\n") + 1
    last = source[:source.index(end, a)].count("\n") + 1
    errors = [int(n) for n in re.findall(re.escape(module) + r"\.lean:(\d+):\d+: error:", result.stdout)]
    resources = re.search(r"maximum (?:recursion|number of heartbeats)|out of memory|stack overflow|interrupted", result.stdout, re.I)
    if result.returncode == 0 or not any(first <= line < last for line in errors) or resources:
        raise SystemExit("control did not fail at the intended theorem: " + name)
    print(f"CONTROL {name}: intended counter proof rejected", flush=True)
