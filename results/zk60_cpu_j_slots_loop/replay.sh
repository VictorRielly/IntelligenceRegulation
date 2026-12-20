#!/bin/bash
set -euo pipefail

if [[ $# -ne 4 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_REPLAY_DIRECTORY INSTANCES_REPLAY_DIRECTORY\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
instances=$(cd "$4" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
routed_pin=54263afaa9f37eb30f8dd3e29ac1a75751d1abb9
instances_pin=3710b3b577e1a203653b0551f9ffddedf10c2c27
route=results/zk60_cpu_j_slot_step
examples=results/zk60_cpu_j_slot_instances
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-slots-loop.XXXXXX")
printf 'Ordered J slots replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo/registry,rustup/toolchains,lean/SlotIrEval,rust,extracted}

python3 - "$routed/guard.json" "$instances/guard.json" <<'PY'
import json
import sys
from pathlib import Path

for path in map(Path, sys.argv[1:]):
    guard = json.loads(path.read_text())
    if guard.get('exit') != 0:
        raise SystemExit(f'baseline replay failed: {path}')
PY
for source in Types Funs; do
    git -C "$repo" show "$routed_pin:$route/lean/SlotIrEval/$source.lean" |
        cmp - "$routed/lean/SlotIrEval/$source.lean"
done
for source in SlotRoutedLanes SlotRoutedCaptured; do
    git -C "$repo" show "$instances_pin:$examples/lean/$source.lean" | cmp - "$instances/lean/$source.lean"
done
cp -cR "$routed/cargo/registry/cache" "$routed/cargo/registry/index" "$scratch/cargo/registry/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp "$routed/rust/"{Cargo.toml,Cargo.lock} "$scratch/rust/"
cp -R "$routed/rust/"{src,tests} "$scratch/rust/"
# The prior replay deliberately changed this scratch file for its negative control.
git -C "$repo" show "$routed_pin:$route/rust/src/routed_step.rs" > "$scratch/rust/src/routed_step.rs"
cp "$here/rust/src/slots_loop.rs" "$scratch/rust/src/"
cp "$here/rust/tests/slots_loop.rs" "$scratch/rust/tests/"
cp "$here"/lean/*.lean "$scratch/lean/"
cp "$routed/lean/SlotIrEval/Loop.lean" "$scratch/lean/SlotIrEval/Loop.lean"
python3 - "$scratch/rust/src" <<'PY'
import sys
from pathlib import Path

root = Path(sys.argv[1])
accumulator = root / 'accumulator.rs'
source = accumulator.read_text()
old = '\nfn copy_tail('
if source.count(old) != 1:
    raise SystemExit('expected the pinned word-copy helper')
accumulator.write_text(source.replace(old, '\npub(crate) fn copy_tail('))
with (root / 'lib.rs').open('a') as lib:
    lib.write('\npub mod slots_loop;\n')
PY

export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$routed/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$instances/lean:$routed/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-slots-loop-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 240 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo test --offline --locked
        charon cargo --preset=aeneas --start-from "crate::slots_loop::run" \
            --start-from "crate::routed_step::step" --start-from "crate::slot_step::step" \
            --dest-file "$scratch/extracted/SlotIrEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/extracted" "$scratch/extracted/SlotIrEval.llbc"
        cd "$scratch/lean"
        for module in Types Funs; do
            cmp "$scratch/extracted/$module.lean" "$here/lean/SlotIrEval/$module.lean"
            cp "$scratch/extracted/$module.lean" "SlotIrEval/$module.lean"
        done
        for module in SlotIrEval/Types SlotIrEval/Funs SlotIrEval/Loop SlotLoopModel \
            SlotLoopBounds SlotLoopNative SlotLoopRefinement SlotLoopInstalled SlotLoopCaptured SlotLoopLayer0; do
            lean -o "$module.olean" "$module.lean"
        done
    ' bash "$here" "$scratch"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", text, re.M))
expected = {'SlotVerify.Ordered.accepted_lengths', 'SlotVerify.Ordered.accepted_claims',
            'SlotVerify.Ordered.room_after', 'SlotVerify.Ordered.accept_next', 'SlotVerify.Ordered.refuse_next',
            'SlotVerify.Ordered.run_refines', 'SlotVerify.Ordered.shieldLimits',
            'SlotVerify.Ordered.shield_lane_order', 'SlotVerify.Ordered.installed_loop_output',
            'SlotVerify.Ordered.captured_inputs', 'SlotVerify.Ordered.run_layer0'}
if expected - reports.keys():
    raise SystemExit(f'missing axiom reports for {sorted(expected - reports.keys())}')
for name, axioms in reports.items():
    unexpected = set(re.split(r'[,\s]+', axioms.strip())) - allowed - {''}
    if unexpected:
        raise SystemExit(f'{name}: unexpected axioms {sorted(unexpected)}')
print(f'{len(reports)} axiom reports checked')
PY
