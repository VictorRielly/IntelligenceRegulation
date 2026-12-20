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
pin=a156784412119eb19ebdbed4b1b42abf9bb28bc7
bridge="$repo/results/zk60_agy_d102c_spike_20261203"

for source in lean-toolchain lake-manifest.json ZK60Formal/SlotW16Ir.lean ZK60Formal/ExecField.lean; do
    if ! git -C "$repo" show "$pin:formal/$source" | cmp -s - "$model/$source"; then
        printf 'Formal model source %s must match the pinned source.\n' "$source" >&2
        exit 2
    fi
done

python3 - "$tools" "$bridge/PINS.json" <<'PY'
from pathlib import Path
import hashlib
import json
import sys

tools, pin = map(Path, sys.argv[1:])
expected = json.loads(pin.read_text())['upstream_aeneas']
for name, key in (
    ('aeneas', 'aeneas_bin_sha256'),
    ('charon', 'bundled_charon_bin_sha256'),
    ('charon-driver', 'bundled_charon_driver_sha256'),
):
    actual = hashlib.sha256((tools / 'aeneas' / name).read_bytes()).hexdigest()
    if actual != expected[key]:
        sys.exit(f'{name} has the wrong SHA-256: {actual}')
PY

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-slot-ir-eval.XXXXXX")
printf 'Slot IR replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{bin,cargo,rustup/toolchains,generated,lean/SlotIrEval}
cp "$tools/aeneas/"{aeneas,charon,charon-driver} "$scratch/bin/"
cp -R "$tools/aeneas/libs" "$scratch/bin/"
cp "$tools/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp -R "$here/rust" "$scratch/rust"
git -C "$repo" show "$pin:ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs" > "$scratch/rust/src/field.rs"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$tools/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true
export PATH="$scratch/bin:$tools/cargo/bin:$PATH"
export LEAN_PATH="$scratch/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-slot-ir-eval-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 600 --max-secs 300 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- \
    /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        bridge=$3
        cd "$scratch/rust"
        cargo test --offline --locked
        charon cargo --preset=aeneas --start-from "crate::evaluate" \
            --dest-file "$scratch/SlotIrEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/generated" "$scratch/SlotIrEval.llbc"
        cd "$bridge/lean"
        for name in FieldSpikeWhile FieldBridge; do
            lean -o "$scratch/lean/$name.olean" "$name.lean"
        done
        cd "$here"
        for name in Types Funs; do
            cmp "$scratch/generated/$name.lean" "SlotIrEval/$name.lean"
        done
        for name in Types Funs Loop; do
            lean -o "$scratch/lean/SlotIrEval/$name.olean" "SlotIrEval/$name.lean"
        done
        lean -o "$scratch/lean/SlotIrEvalBridge.olean" SlotIrEvalBridge.lean | tee "$scratch/axioms.txt"
    ' bash "$here" "$scratch" "$bridge"

python3 - "$scratch/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
report = re.search(r"^'SlotIrEval.eval_refines' depends on axioms: \[([^\]]+)\]$", text, re.M)
if report is None or set(report[1].replace('\n', '').replace(' ', '').split(',')) - allowed:
    sys.exit(f'Unexpected axiom report: {text}')
print(text, end='')
PY
