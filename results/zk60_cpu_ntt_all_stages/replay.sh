#!/bin/bash
set -euo pipefail

if [[ $# -ne 2 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY\n' >&2
    exit 2
fi

tools=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$tools/work/lean_v434"

# A cached theorem may come from a previous checkout. Check its source and
# the field, root and toolchain definitions used here before replaying.
for source in \
    lean-toolchain lake-manifest.json \
    ZK60Formal/B6bTowerExec.lean ZK60Formal/ExecField.lean ZK60Formal/ExecOpeningCode.lean \
    ZK60Formal/Lib/SegmentRun/JHonest/ProverCommit.lean \
    ZK60Formal/Lib/SegmentRun/JHonest/TowerNtt.lean; do
    if [[ ! -r "$model/$source" ]]; then
        printf 'Missing formal model source %s. Use a built checkout of the matching repository.\n' "$model/$source" >&2
        exit 2
    fi
    if ! git -C "$repo" show "HEAD:formal/$source" | cmp -s - "$model/$source"; then
        printf 'Formal model source %s differs from this repository. Use a matching build.\n' "$model/$source" >&2
        exit 2
    fi
done

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-ntt-all-stages.XXXXXX")
printf 'All-stages replay evidence: %s\n' "$scratch"

bash "$repo/results/zk60_cpu_ntt_stage_step/replay.sh" "$tools" "$model" | tee "$scratch/stage-step.log"
stage_build=$(sed -n 's/^Replay evidence: //p' "$scratch/stage-step.log")
test -f "$stage_build/lean/CpuNttStageStep.olean"
mkdir -p "$scratch/lean"
export LEAN_PATH="$scratch/lean:$stage_build/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

cd "$here"
python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-ntt-all-stages-replay \
    --need-gib 5 --cap-gib 10 --wait-secs 300 --max-secs 180 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- \
    /bin/bash -euo pipefail -c '
        lean -o "$1/lean/CpuNttAllStages.olean" CpuNttAllStages.lean | tee "$1/axioms.txt"
    ' bash "$scratch"

python3 - "$scratch/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for theorem in ('scatterDense_at', 'invariant_base', 'forward_evaluates',
                'row_four_evaluations', 'row_eight_evaluations'):
    name = f'CpuNttAllStages.{theorem}'
    report = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]+)\]$", text, re.M)
    if f"'{name}' does not depend on any axioms" in text:
        continue
    if report is None or set(report[1].replace('\n', '').replace(' ', '').split(',')) - allowed:
        sys.exit(f'Unexpected axiom report for {name}: {text}')
print(text, end='')
PY
