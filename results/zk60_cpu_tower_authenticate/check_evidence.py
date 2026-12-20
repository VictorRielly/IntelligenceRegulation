#!/usr/bin/env python3
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
if re.search(r"\bsorryAx\b|^[^\n]*\.lean:\d+:\d+: error(?:\([^)]*\))?:", text, re.M):
    raise SystemExit("positive replay contains a Lean error or unproved declaration")
reports = dict(re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", text, re.M))
for theorem in ['authenticateR_v2', 'authenticate_result', 'authenticateR_refines']:
    if 'TowerAuthentication.' + theorem not in reports:
        raise SystemExit('missing authentication report: ' + theorem)
for name, axioms in reports.items():
    unexpected = set(re.split(r"[,\s]+", axioms)) - {'', 'propext', 'Classical.choice', 'Quot.sound'}
    if unexpected:
        raise SystemExit(name + ': unexpected axioms ' + str(sorted(unexpected)))
if 'test result: ok. 2 passed; 0 failed' not in text:
    raise SystemExit('missing unchanged native authentication fixtures')
print(f'{len(reports)} standard-axiom reports; 3 new authentication theorems; 2 unchanged native fixtures')
