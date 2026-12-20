#!/bin/bash
set -euo pipefail

if [[ $# -ne 7 ]]; then
    printf 'usage: bash replay.sh D102_TOOLS BUILT_FORMAL ROUTED INSTANCES ORDERED TABLES LOOP\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
instances=$(cd "$4" && pwd -P)
ordered=$(cd "$5" && pwd -P)
tables=$(cd "$6" && pwd -P)
baseline=$(cd "$7" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"

python3 - "$routed/guard.json" "$instances/guard.json" "$ordered/guard.json" \
    "$tables/kernel.json" "$baseline/replay.json" <<'PY'
import json
import sys
from pathlib import Path

for path in map(Path, sys.argv[1:]):
    if json.loads(path.read_text()).get("exit") != 0:
        raise SystemExit(f"baseline replay failed: {path}")
PY

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-public-provider.XXXXXX")
printf 'J public table provider replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo/registry,rustup/toolchains,extracted,lean/SlotIrEval}
cp -cR "$baseline/cargo/registry/cache" "$baseline/cargo/registry/index" "$scratch/cargo/registry/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
python3 "$here/prepare.py" "$scratch" "$repo" "$baseline" "$routed" "$ordered"
cp "$here"/lean/*.lean "$scratch/lean/"

export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$routed/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$ordered/lean:$instances/lean:$routed/lean:$tables/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-public-provider-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 600 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        scratch=$1
        here=$2
        cd "$scratch/rust"
        cargo test --offline --locked --test public_table_provider
        charon cargo --preset=aeneas --start-from crate::public_table_provider \
            --start-from crate::block_definition --start-from crate::slots_loop::run \
            --start-from crate::routed_step::step --start-from crate::slot_step::step \
            --dest-file "$scratch/extracted/SlotIrEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar -dest "$scratch/extracted" "$scratch/extracted/SlotIrEval.llbc"
        test ! -f "$scratch/extracted/FunsExternal_Template.lean"
        cd "$scratch/extracted"
        shasum -a 256 -c "$here/extraction.sha256"
        cd "$scratch/lean"
        for module in Types Funs; do
            cp "$scratch/extracted/$module.lean" "SlotIrEval/$module.lean"
            lean -o "SlotIrEval/$module.olean" "SlotIrEval/$module.lean"
        done
        lean -o SlotIrEval/Loop.olean SlotIrEval/Loop.lean
        for module_list in "$scratch/stage.txt" "$scratch/tables.txt" "$here/proof-modules.txt"; do
            while IFS= read -r module; do
                lean -o "$module.olean" "$module.lean"
            done < "$module_list"
        done
    ' bash "$scratch" "$here"

python3 - "$scratch/replay.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text()
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
required = {
    "shipped_public_ordinals", "shipped_fold_draw_counts", "shipped_public_count",
    "lookup_vector", "native_public_vectors", "native_stage_provider_call",
    "installed_provider_calls", "installed_public_table_stage_run",
}
names = {f"SlotVerify.InstalledPublic.{name}" for name in required}
if names - reports.keys():
    raise SystemExit(f"missing axiom reports: {sorted(names - reports.keys())}")
allowed = {"", "propext", "Classical.choice", "Quot.sound"}
for name, axioms in reports.items():
    if extras := set(re.split(r"[,\s]+", axioms)) - allowed:
        raise SystemExit(f"{name}: unexpected axioms {sorted(extras)}")
if "test result: ok. 2 passed" not in log:
    raise SystemExit("missing successful native dispatch and history checks")
print(f"{len(reports)} axiom reports and two native provider tests checked")
PY
