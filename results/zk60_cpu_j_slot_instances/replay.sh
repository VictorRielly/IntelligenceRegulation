#!/bin/bash
set -euo pipefail

if [[ $# -ne 4 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY SHARED_REPLAY_DIRECTORY ROUTED_REPLAY_DIRECTORY\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
shared=$(cd "$3" && pwd -P)
routed=$(cd "$4" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
whole_pin=de2a9773951dfc795efd9a523b13c7a426438b1e
routed_pin=54263afaa9f37eb30f8dd3e29ac1a75751d1abb9
layout_pin=58cb73c834613227a4f72e36b9c88a72c4df35b6
whole=results/zk60_cpu_slot_whole_step
route=results/zk60_cpu_j_slot_step
layout=results/zk60_cpu_slot_ir_all_slots

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-slot-instances.XXXXXX")
printf 'Captured routed-slot replay evidence: %s\n' "$scratch"
mkdir -p "$scratch/lean"

python3 - "$shared/guard.json" "$routed/guard.json" <<'PY'
import json
import sys
from pathlib import Path

for path in map(Path, sys.argv[1:]):
    guard = json.loads(path.read_text())
    if guard.get('exit') != 0:
        raise SystemExit(f'baseline replay failed: {path}')
PY
git -C "$repo" show "$layout_pin:$layout/CAPTURE.sha256" > "$scratch/LAYOUTS.sha256"
git -C "$repo" show "$whole_pin:$whole/GEOMETRY.sha256" > "$scratch/GEOMETRY.sha256"
(
    cd "$shared"
    shasum -a 256 -c "$scratch/LAYOUTS.sha256"
    shasum -a 256 -c "$scratch/GEOMETRY.sha256"
)
for source in Types Funs; do
    git -C "$repo" show "$routed_pin:$route/lean/SlotIrEval/$source.lean" | cmp - "$routed/lean/SlotIrEval/$source.lean"
done
for source in SlotRoutedModel SlotRoutedPrivate SlotRoutedChecks SlotRoutedRecord SlotRoutedClaims \
    SlotRoutedFinishAcc SlotRoutedFinish SlotRoutedChecked SlotRoutedStep SlotRoutedInstalled; do
    git -C "$repo" show "$routed_pin:$route/lean/$source.lean" | cmp - "$routed/lean/$source.lean"
done
git -C "$repo" show "$whole_pin:$whole/emit_geometry.py" > "$scratch/emit_geometry.py"
python3 "$scratch/emit_geometry.py" --emit "$shared" > "$scratch/lean/SlotCaptureCertificates.lean"
for artifact in SlotCaptureGeometry SlotCaptureAccGeometry SlotWholeCapture SlotWholeExamples; do
    git -C "$repo" show "$whole_pin:$whole/lean/$artifact.lean" > "$scratch/lean/$artifact.lean"
done
cp "$here"/lean/*.lean "$scratch/lean/"
export PATH="$bundle/cargo/bin:$PATH"
export LEAN_PATH="$scratch/lean:$routed/lean:$shared/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-slot-instances-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 180 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
    cd "$1/lean"
    for module in SlotCaptureGeometry SlotCaptureAccGeometry SlotWholeCapture SlotCaptureCertificates \
        SlotWholeExamples SlotRoutedLanes SlotRoutedCaptured; do
        lean -o "$module.olean" "$module.lean"
    done
' bash "$scratch"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", text, re.M))
expected = {'SlotVerify.Routed.accepted_lanes', 'SlotVerify.Routed.capture_input',
            'SlotVerify.Routed.capture_output', 'SlotVerify.Routed.capture_ordinary'}
if expected - reports.keys():
    raise SystemExit(f'missing axiom reports for {sorted(expected - reports.keys())}')
for name, axioms in reports.items():
    unexpected = set(re.split(r'[,\s]+', axioms.strip())) - allowed - {''}
    if unexpected:
        raise SystemExit(f'{name}: unexpected axioms {sorted(unexpected)}')
print(f'{len(reports)} axiom reports checked')
PY
