#!/usr/bin/env python3
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = {"SlotVerify.Position." + name for name in [
    "join_refines", "pack_refines", "tag_refines", "digest_rep_self", "finish_computed_for_block",
]}
if expected - reports.keys():
    raise SystemExit(f"missing axiom reports: {sorted(expected - reports.keys())}")
for name, axioms in reports.items():
    extras = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extras:
        raise SystemExit(f"{name}: unexpected axioms {sorted(extras)}")
if "test result: ok. 2 passed" not in log:
    raise SystemExit("missing two successful Rust tests")
for control in ["second-half", "second-draw"]:
    if f"CONTROL {control}: intended position proof rejected" not in log:
        raise SystemExit("missing negative proof control: " + control)
print(f"{len(reports)} standard-axiom reports, 2 Rust tests, 2 negative proof controls checked")
