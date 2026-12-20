#!/usr/bin/env python3
"""Validate terminal native tests, proof closures, and functional regression controls."""
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
if not reports:
    raise SystemExit('no axiom reports')
for name, raw in reports:
    found = {item.strip() for item in raw.split(',') if item.strip()}
    if not found <= allowed:
        raise SystemExit('unexpected axiom in ' + name + ': ' + repr(found))
names = {name for name, _ in reports}
for name in ['verify_refines', 'start_refines', 'positions_refines', 'column_refines',
             'check_columns_refines', 'generator_refines', 'finish_refines']:
    if 'SlotVerify.TowerBase.' + name not in names:
        raise SystemExit('missing proof closure: ' + name)
for count in [4, 7]:
    if f'test result: ok. {count} passed; 0 failed;' not in text:
        raise SystemExit('missing native fixture batch: ' + str(count))
for control in ['start-root-label', 'ending-transcript']:
    if 'CONTROL ' + control + ': intended BASE correspondence proof rejected' not in text:
        raise SystemExit('missing functional regression control: ' + control)
if re.search(r'(^|\n)(?:[^\n]*\.lean:\d+:\d+: error|error(?:\[[^\]]+\])?:)|sorryAx|declaration uses.*sorry|deterministic.*timeout', text):
    raise SystemExit('unexpected diagnostic in the positive replay')
print(f'PASS: {len(reports)} standard-only axiom reports, 11 native fixtures, 2 rejected functional regression controls')
