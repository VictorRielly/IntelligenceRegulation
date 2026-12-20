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
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-ntt-stage-step.XXXXXX")
printf 'Replay evidence: %s\n' "$scratch"

tower="$model/.lake/build/lib/lean/ZK60Formal/Lib/SegmentRun/JHonest/TowerNtt.olean"
if [[ ! -f "$tower" ]]; then
    printf 'Missing TowerNtt.olean in the supplied formal build directory.\n' >&2
    exit 2
fi

mkdir -p "$scratch/lean"
export LEAN_PATH="$scratch/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-ntt-stage-step-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 300 --max-secs 300 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- \
    /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        results=$3
        (
            cd "$results/zk60_agy_d102c_spike_20261203/lean"
            lean -o "$scratch/lean/FieldSpikeWhile.olean" FieldSpikeWhile.lean
            lean -o "$scratch/lean/FieldBridge.olean" FieldBridge.lean
        )
        function build_probe() (
            cd "$results/$1"
            module=$2
            mkdir -p "$scratch/lean/$module"
            for name in Types Funs; do
                lean -o "$scratch/lean/$module/$name.olean" "$module/$name.lean"
            done
            lean -o "$scratch/lean/${module}Bridge.olean" "${module}Bridge.lean"
        )
        build_probe zk60_bat_cpu_first_pass BatCpuFirstPass
        build_probe zk60_cpu_ntt_twiddles CpuNttTwiddles
        build_probe zk60_cpu_ntt_width_pass CpuNttWidthPass
        build_probe zk60_cpu_ntt_scatter CpuNttScatter
        cd "$here"
        lean -o "$scratch/lean/CpuNttStageStep.olean" CpuNttStageStep.lean \
            | tee "$scratch/axioms.txt"
    ' bash "$here" "$scratch" "$repo/results"

python3 - "$scratch/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for theorem in ('stage_step', 'stage_step_with_extracted_twiddles', 'width_four_check',
                'width_eight_check'):
    name = f'CpuNttStageStep.{theorem}'
    report = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]+)\]$", text, re.M)
    if f"'{name}' does not depend on any axioms" in text:
        continue
    if report is None or set(report[1].replace('\n', '').replace(' ', '').split(',')) - allowed:
        sys.exit(f'Unexpected axiom report for {name}: {text}')
print(text, end='')
PY
