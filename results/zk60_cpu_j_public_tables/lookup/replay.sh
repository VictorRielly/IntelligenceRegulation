#!/bin/bash
set -euo pipefail

if [[ $# -ne 3 ]]; then
    printf 'usage: bash replay.sh D102_TOOLS BUILT_FORMAL ROUTED_REPLAY\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
weights="$repo/results/zk60_cpu_j_weight_fold"
spike="$bundle/work/lean_v434"
native_pin=b2d596e35ba44de440a29a98c5d1215ea863b8bb
native=ops/zkp-mvp/gpu-metal/zkp-core/src

python3 - "$routed/guard.json" <<'PY'
import json
import sys
from pathlib import Path

if json.loads(Path(sys.argv[1]).read_text()).get("exit") != 0:
    raise SystemExit("expected a successful routed slot replay")
PY

(cd "$model" && shasum -a 256 -c "$here/model.sha256")
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-public-lookup.XXXXXX")
printf 'J lookup public tables replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo,rustup/toolchains,lean/SlotWeightFold,extracted}
cp -R "$weights/rust" "$scratch/"
cp "$weights/lean/WeightFoldField.lean" "$here"/lean/*.lean "$scratch/lean/"
cp "$here/rust/lookup_tables.rs" "$scratch/rust/src/"
cp "$here/rust/lookup_tables_test.rs" "$scratch/rust/tests/lookup_tables.rs"
cp "$here/../host/rust/host_tables.rs" "$scratch/rust/src/"
cp "$here/../host/lean/HostIndex.lean" "$scratch/lean/"
printf '\npub mod host_tables;\npub mod lookup_tables;\n' >> "$scratch/rust/src/lib.rs"
git -C "$repo" show "$native_pin:$native/field.rs" > "$scratch/rust/src/field.rs"
cmp "$routed/rust/src/field.rs" "$scratch/rust/src/field.rs"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"

export PATH="$routed/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$routed/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-public-lookup-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 360 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo test --offline --locked --test lookup_tables
        charon cargo --preset=aeneas --start-from crate::weight_fold::slot6_table --start-from crate::host_tables::host_table --start-from crate::lookup_tables::lookup_table \
            --dest-file "$scratch/extracted/SlotWeightFold.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar -dest "$scratch/extracted" "$scratch/extracted/SlotWeightFold.llbc"
        cd "$scratch/extracted"
        if [[ -f FunsExternal_Template.lean ]]; then
            printf "Unexpected external declarations in lookup-table extraction\n" >&2
            exit 1
        fi
        shasum -a 256 -c "$here/extraction.sha256"
        cd "$scratch/lean"
        for module in Types Funs; do
            cp "$scratch/extracted/$module.lean" "SlotWeightFold/$module.lean"
            lean -o "SlotWeightFold/$module.olean" "SlotWeightFold/$module.lean"
        done
        lean -o WeightFoldField.olean WeightFoldField.lean
        lean -o HostIndex.olean HostIndex.lean
        while IFS= read -r module; do
            lean -o "$module.olean" "$module.lean"
        done < "$here/proof-modules.txt"
    ' bash "$here" "$scratch"

python3 - "$scratch/replay.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text()
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = {
    "SlotVerify.WeightFold.Native.fp_reduce_run",
    "SlotVerify.WeightFold.Native.native_lookup_compressed",
    "SlotVerify.WeightFold.Native.native_range_descriptor",
    "SlotVerify.WeightFold.Native.native_lookup_centers",
    "SlotVerify.WeightFold.Native.native_lookup_entry",
    "SlotVerify.WeightFold.Native.native_lookup_table",
    "SlotVerify.WeightFold.Native.native_slot19_public",
}
if expected - reports.keys():
    raise SystemExit(f"missing axiom reports: {sorted(expected - reports.keys())}")
for name, axioms in reports.items():
    extras = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extras:
        raise SystemExit(f"{name}: unexpected axioms {sorted(extras)}")
if "test result: ok. 3 passed" not in log:
    raise SystemExit("missing successful native equality and refusal checks")
print(f"{len(reports)} axiom reports and 3 native tests checked")
PY
