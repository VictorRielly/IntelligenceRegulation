#!/bin/bash
set -euo pipefail

if [[ $# -ne 3 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY OFFLINE_CARGO_HOME\n' >&2
    exit 2
fi

tools=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
cached_cargo=$(cd "$3" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$tools/work/lean_v434"
native=ops/zkp-mvp/gpu-metal
pin=b2d596e35ba44de440a29a98c5d1215ea863b8bb

for name in BlockDefineSym BlockDefineW16 BlockW16U1Base BlockW16U1HostTzc RunShapeShieldU1; do
    source="ZK60Formal/$name.lean"
    if ! git -C "$repo" show "$pin:formal/$source" | cmp -s - "$model/$source"; then
        printf 'Formal model source %s must match the pinned source.\n' "$source" >&2
        exit 2
    fi
done

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-slot-ir-graph.XXXXXX")
printf 'Slot graph replay evidence: %s\n' "$scratch"
bash "$repo/results/zk60_cpu_slot_ir_eval/replay.sh" "$tools" "$model" | tee "$scratch/evaluator.log"
evaluator=$(sed -n 's/^Slot IR replay evidence: //p' "$scratch/evaluator.log")
test -f "$evaluator/lean/SlotIrEvalBridge.olean"

mkdir -p "$scratch"/{cargo/registry,native,generated,lean/SlotIrGraph}
cp -cR "$cached_cargo/registry/cache" "$cached_cargo/registry/index" "$scratch/cargo/registry/"
git -C "$repo" archive "$pin" "$native"/{hashline,multiproof,wide,zkp-core,private-block-kernel,private-block-kernel-shaped} \
    | tar -xf - -C "$scratch/native"
cp "$repo/$native/hashline/src/private_block/range16_tests.rs" "$scratch/native/$native/hashline/src/private_block/"
cp -R "$here/rust" "$scratch/rust"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
export RUSTUP_HOME="$evaluator/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export PATH="$evaluator/bin:$tools/cargo/bin:$PATH"
export LEAN_PATH="$scratch/lean:$evaluator/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-slot-ir-graph-replay \
    --need-gib 6 --cap-gib 16 --wait-secs 600 --max-secs 420 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- \
    /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        native=$3
        cd "$scratch/native/$native/hashline"
        cargo test --offline --locked --no-default-features --lib \
            private_block::range16_tests::j_v2_production_slot_ir_matches_every_verifier_closure \
            -- --exact --nocapture | tee "$scratch/oracle.log"
        grep "^J_V2_" "$scratch/oracle.log" > "$scratch/observed.txt"
        cmp "$scratch/observed.txt" "$here/j_v2_slot_oracle.txt"
        python3 "$here/emit_slot.py" "$scratch/observed.txt" | cmp - "$here/SlotIrGraph/Observed.lean"
        cd "$scratch/rust"
        cargo test --offline --locked
        charon cargo --preset=aeneas --start-from "crate::validate_references" \
            --dest-file "$scratch/SlotIrGraph.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/generated" "$scratch/SlotIrGraph.llbc"
        cd "$here"
        for name in Types Funs; do
            cmp "$scratch/generated/$name.lean" "SlotIrGraph/$name.lean"
        done
        for name in Types Funs Observed Slot0 Ordered Validate; do
            lean -o "$scratch/lean/SlotIrGraph/$name.olean" "SlotIrGraph/$name.lean"
        done
    ' bash "$here" "$scratch" "$native"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for theorem in ('observed_terms', 'observed_slot_eq', 'ordered_loop', 'validate_refines', 'validates_graph'):
    name = f'SlotIrGraph.{theorem}'
    report = re.search(rf"^'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", text, re.M)
    if report is None or report[1] and set(report[1].replace(' ', '').split(',')) - allowed:
        sys.exit(f'Unexpected axiom report for {name}')
    print(report[0])
PY
