#!/bin/bash
set -euo pipefail

if [[ $# -ne 6 ]]; then
    printf 'usage: bash guard/replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_REPLAY INSTANCES_REPLAY LOOP_REPLAY EVALUATOR_REPLAY\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
instances=$(cd "$4" && pwd -P)
loop=$(cd "$5" && pwd -P)
evaluated=$(cd "$6" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
tables=$(cd "$here/.." && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
field_pin=b2d596e35ba44de440a29a98c5d1215ea863b8bb

python3 - "$routed/guard.json" "$instances/guard.json" "$loop/guard.json" "$evaluated/replay.json" <<'PY'
import json
import sys
from pathlib import Path

for receipt in map(Path, sys.argv[1:]):
    if json.loads(receipt.read_text()).get("exit") != 0:
        raise SystemExit(f'baseline replay failed: {receipt}')
PY

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-table-guard.XXXXXX")
printf 'J table guard replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo,rustup/toolchains,lean/SlotTableEval,extracted}
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp -R "$tables/evaluator/rust" "$scratch/rust"
git -C "$repo" show "$field_pin:ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs" > "$scratch/rust/src/field.rs"
cat "$here/check_nonzero.rs" >> "$scratch/rust/src/lib.rs"
cp "$here"/lean/*.lean "$scratch/lean/"
cp "$tables"/evaluator/lean/{SlotConstEvalSpec,SlotConstEvalField,SlotConstEvalRead}.lean "$scratch/lean/"

export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$routed/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$loop/lean:$instances/lean:$evaluated/lean:$routed/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-table-guard-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 180 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo check --offline --locked
        charon cargo --preset=aeneas --start-from crate::evaluate_required --start-from crate::check_nonzero \
            --dest-file "$scratch/extracted/SlotTableEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/extracted" "$scratch/extracted/SlotTableEval.llbc"
        cd "$scratch/lean"
        for module in Types Funs; do
            cmp "$scratch/extracted/$module.lean" "$here/lean/SlotTableEval/$module.lean"
            cp "$scratch/extracted/$module.lean" "SlotTableEval/$module.lean"
            lean -o "SlotTableEval/$module.olean" "SlotTableEval/$module.lean"
        done
        for module in SlotConstEvalSpec SlotConstEvalField SlotConstEvalRead SlotConstZero SlotConstDefineModel SlotConstHistory; do
            lean -o "$module.olean" "$module.lean"
        done
    ' bash "$here" "$scratch"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", text, re.M))
expected = {
    'SlotVerify.TableBuilder.Native.check_nonzero_refines',
    'SlotVerify.TableBuilder.Native.check_nonzero_model',
    'SlotVerify.TableBuilder.defineS_public_tables',
    'SlotVerify.TableBuilder.definitionMatches_public',
    'SlotVerify.Ordered.definition_draws_canonical',
    'SlotVerify.Ordered.routed_draws_retained',
    'SlotVerify.Ordered.accepted_history',
    'SlotVerify.Ordered.reached_history_canonical',
    'SlotVerify.Ordered.histCanon_of_draws',
}
if len(reports) != 18 or expected - reports.keys():
    raise SystemExit(f'unexpected axiom report count {len(reports)}, missing {sorted(expected - reports.keys())}')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, axioms in reports.items():
    unexpected = set(re.split(r'[,\s]+', axioms.strip())) - allowed - {''}
    if unexpected:
        raise SystemExit(f'{name}: unexpected axioms {sorted(unexpected)}')
print(f'{len(reports)} axiom reports checked')
PY
