#!/bin/bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
    printf 'usage: bash replay.sh BUILT_FORMAL_DIRECTORY\n' >&2
    exit 2
fi

model=$(cd "$1" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
model_pin=b495191313d90bdf4ee25b10571ce16c50f22580
first_pin=15120d6b2b835451b91c2b56d1979d64da429dff
first=results/zk60_j_block_endpoint_projection/SlotEndpointProjection.lean
directory=ZK60Formal/Lib/SegmentRun

for source in lean-toolchain ZK60Formal/{JRunStage,RunCoverDefine,RunShieldInstP,StageVerifyExec,StageVerifyExecInC,StageVerifyExecOutC}.lean \
    "$directory"/JHonest/{ConcreteSlots,OwnedSchedule,OwnedSlot,OwnedEndpoints,NativeWiring}.lean \
    "$directory"/JPrivacy/{LeafRuleRun,LeafRuleRunC,ZkDecSeal}.lean "$directory"/JRunSoundClosure/SBInst.lean; do
    git -C "$repo" show "$model_pin:formal/$source" | cmp - "$model/$source"
done
git -C "$repo" show "$first_pin:$first" | cmp - "$repo/$first"

scratch=$(mktemp -d /tmp/j-stage-endpoints.XXXXXX)
printf 'J v2 stage endpoint replay evidence: %s\n' "$scratch"
export LEAN_PATH="$scratch:$model/.lake/build/lib/lean"
for package in "$model"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
lean --version | grep -F 'version 4.34.1'
cp "$repo/$first" "$here"/SlotEndpoint{Prover,Installed,Stages}.lean "$scratch/"
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label j-stage-endpoint-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 240 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        cd "$1"
        for module in SlotEndpointProjection SlotEndpointProver SlotEndpointInstalled SlotEndpointStages; do
            lean -o "$module.olean" "$module.lean"
        done
    ' bash "$scratch"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", log, re.M))
required = {'SlotVerify.Endpoint.' + name for name in (
    'installed_endpoint_geometry', 'Prover.concrete_proveLoop_width',
    'Installed.installed_in_prover_width', 'Installed.installed_out_prover_width',
    'Installed.installed_block_prover_width', 'Stages.in_stage_width', 'Stages.out_stage_width',
)}
if missing := required - reports.keys():
    raise SystemExit(f'missing axiom reports: {sorted(missing)}')
for name, report in reports.items():
    if unexpected := set(re.split(r'[,\s]+', report.strip())) - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f'{name}: unexpected axioms {sorted(unexpected)}')
print(f'{len(reports)} standard axiom reports checked')
PY
