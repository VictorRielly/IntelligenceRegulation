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

for name in ExecField SlotW16Ir SlotW16R2 SlotW16Build SlotW16BuildCheck SlotW16BuildLayout \
    BlockDefineSym BlockDefineW16 BlockDefineW16Shield BlockW16U1Base BlockW16U1HostTzc RunShapeShieldU1; do
    source="ZK60Formal/$name.lean"
    if ! git -C "$repo" show "$pin:formal/$source" | cmp -s - "$model/$source"; then
        printf 'Formal model source %s must match the pinned source.\n' "$source" >&2
        exit 2
    fi
done

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-slot-ir-all-slots.XXXXXX")
printf 'Slot layout evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo/registry,rustup/toolchains,native,lean/SlotLayouts}
cp -cR "$cached_cargo/registry/cache" "$cached_cargo/registry/index" "$scratch/cargo/registry/"
cp "$tools/rustup/settings.toml" "$scratch/rustup/settings.toml"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$tools/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$tools/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'

git -C "$repo" archive "$pin" "$native"/{hashline,multiproof,wide,zkp-core,private-block-kernel,private-block-kernel-shaped} \
    | tar -xf - -C "$scratch/native"
{
    printf '\n'
    cat "$here/capture.rs"
} >> "$scratch/native/$native/hashline/src/private_block/lean_l11_export_tests.rs"
export SOL_J_V2_SLOT_CAPTURE="$scratch"
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"
python3 "$here/emit.py" --calibrations "$model/ZK60Formal/RunShapeShieldU1.lean" > "$scratch/calibrations.txt"
python3 "$here/emit.py" --instrument "$scratch/native/$native/hashline/src/private_block"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-slot-ir-all-slots-replay \
    --need-gib 6 --cap-gib 16 --wait-secs 600 --max-secs 480 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- \
    /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        native=$3
        cd "$scratch/native/$native/hashline"
        cargo test --offline --locked --no-default-features --lib \
            private_block::w16r2_tests::lean_l11_export_tests::export_production_j_v2_slot_layouts -- --exact
        cd "$scratch"
        shasum -a 256 -c "$here/CAPTURE.sha256"
        cd "$here"
        lean -o "$scratch/lean/SlotLayouts/Model.olean" SlotLayouts/Model.lean
        set -- "$scratch"/layer-??.txt
        captures=()
        for capture in "$@"; do captures+=("${capture%.txt}"); done
        python3 emit.py "${captures[@]}" > "$scratch/lean/SlotLayouts/Captured.lean"
        (
            cd "$scratch/lean"
            lean -o SlotLayouts/Captured.olean SlotLayouts/Captured.lean
        )
        lean Check.lean
        python3 emit.py --proofs > "$scratch/lean/SlotLayouts/Certificates.lean"
        (
            cd "$scratch/lean"
            lean -o SlotLayouts/Certificates.olean SlotLayouts/Certificates.lean
        )
        lean -o "$scratch/lean/SlotLayouts/Mutation.olean" SlotLayouts/Mutation.lean
    ' bash "$here" "$scratch" "$native"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
names = [f'layer_{g}' for g in (3, 4)] + [f'slot_{g}_{s}' for g in (3, 4) for s in range(23)]
names.extend(('rejects_swapped_zero_check_tables', 'rejects_omitted_zeta'))
for name in names:
    pattern = rf"^'SlotLayouts\.{name}' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$"
    report = re.search(pattern, text, re.M)
    if report is None or (report[1] and set(report[1].replace(' ', '').split(',')) - allowed):
        sys.exit(f'Unexpected axiom report for {name}')
print(f'{len(names)} slot and mutation axiom reports checked')
PY
