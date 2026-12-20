#!/bin/bash
set -euo pipefail

if [[ $# -ne 4 ]]; then
    printf 'usage: bash evaluator/replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_REPLAY TABLE_REPLAY\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
table=$(cd "$4" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
tables=$(cd "$here/.." && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
field_pin=b2d596e35ba44de440a29a98c5d1215ea863b8bb

python3 - "$routed/guard.json" "$table/replay.json" "$table/kernel.json" "$table/capture.json" <<'PY'
import json
import sys
from pathlib import Path

for receipt in map(Path, sys.argv[1:]):
    if json.loads(receipt.read_text()).get("exit") != 0:
        raise SystemExit(f'baseline replay failed: {receipt}')
PY
for module in Types Funs; do
    cmp "$table/lean/SlotConstPilot/$module.lean" "$tables/lean/SlotConstPilot/$module.lean"
done

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-table-evaluator.XXXXXX")
printf 'J table evaluator replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo,rustup/toolchains,lean/SlotTableEval,extracted}
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp -R "$here/rust" "$scratch/rust"
git -C "$repo" show "$field_pin:ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs" > "$scratch/rust/src/field.rs"
cp "$here"/lean/*.lean "$scratch/lean/"
cp "$tables"/lean/{ExportSlotConsts,SlotConstCodec,SlotConstModel,SlotConstAgreement}.lean "$scratch/lean/"

export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$table/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$table/lean:$routed/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-table-evaluator-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 300 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        tables=$2
        table=$3
        scratch=$4
        cd "$scratch/rust"
        cargo check --offline --locked
        charon cargo --preset=aeneas --start-from crate::evaluate_required \
            --dest-file "$scratch/extracted/SlotTableEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/extracted" "$scratch/extracted/SlotTableEval.llbc"
        cd "$scratch/lean"
        for module in Types Funs; do
            cmp "$scratch/extracted/$module.lean" "$here/lean/SlotTableEval/$module.lean"
            cp "$scratch/extracted/$module.lean" "SlotTableEval/$module.lean"
            lean -o "SlotTableEval/$module.olean" "SlotTableEval/$module.lean"
        done
        lean -o SlotConstCodec.olean SlotConstCodec.lean
        lean ExportSlotConsts.lean > "$scratch/words.txt"
        cmp "$scratch/words.txt" "$table/words.txt"
        for module in SlotConstModel SlotConstAgreement SlotConstEvalSpec SlotConstEvalField \
            SlotConstEvalRead SlotConstEvalInputs SlotConstEvalPower SlotConstEvalStack \
            SlotConstEvalParse SlotConstEvalApply SlotConstEvalOpcode SlotConstEvalLoop \
            SlotConstEvalDecode SlotConstEvalValidated SlotConstCheckedCodec SlotConstEvalRequired; do
            lean -o "$module.olean" "$module.lean"
        done
        lean -o SlotConstEvalBounds.olean SlotConstEvalBounds.lean
        for start in 0 6 12 18; do
            stop=$((start + 5))
            if (( stop > 22 )); then stop=22; fi
            python3 "$tables/make_constants.py" "$scratch/words.txt" --bounds $(seq "$start" "$stop") > "SlotConstMachineBounds$start.lean"
            lean -o "SlotConstMachineBounds$start.olean" "SlotConstMachineBounds$start.lean"
            python3 "$tables/make_constants.py" "$scratch/words.txt" --checked $(seq "$start" "$stop") > "SlotConstValidated$start.lean"
            lean -o "SlotConstValidated$start.olean" "SlotConstValidated$start.lean"
        done
        lean SlotConstEvalAudit.lean
    ' bash "$here" "$tables" "$table" "$scratch"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", text, re.M))
expected = {f'SlotVerify.TableBuilder.{kind}_{index:02}'
            for index in range(23) for kind in ('machineFits', 'validated')}
expected.update({f'SlotVerify.TableBuilder.Native.{name}' for name in (
    'instruction_of_decode', 'evaluate_loop_run', 'evaluate_of_trace', 'evaluate_checked',
    'checkedExpression_run', 'evaluate_required_checked', 'evaluate_required_refusal')})
if len(reports) != 82 or expected - reports.keys():
    raise SystemExit(f'unexpected axiom report count {len(reports)}, missing {sorted(expected - reports.keys())}')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, axioms in reports.items():
    unexpected = set(re.split(r'[,\s]+', axioms.strip())) - allowed - {''}
    if unexpected:
        raise SystemExit(f'{name}: unexpected axioms {sorted(unexpected)}')
if '30082 captured expression values across the 26 blocks matched' not in text.splitlines():
    raise SystemExit('missing recorded expression comparisons')
print(f'{len(reports)} axiom reports and 30,082 recorded values checked')
PY
