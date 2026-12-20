#!/bin/bash
set -euo pipefail

if [[ $# -ne 8 ]]; then
    printf 'usage: bash loop/replay.sh D102_TOOLS BUILT_FORMAL ROUTED INSTANCES ORDERED TABLES EVALUATOR BUILDER\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
instances=$(cd "$4" && pwd -P)
ordered=$(cd "$5" && pwd -P)
tables=$(cd "$6" && pwd -P)
evaluated=$(cd "$7" && pwd -P)
builder=$(cd "$8" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
record=$(cd "$here/.." && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"

python3 - "$routed/guard.json" "$instances/guard.json" "$ordered/guard.json" "$tables/kernel.json" \
    "$evaluated/replay.json" "$builder/replay.json" <<'PY'
import json
import sys
from pathlib import Path

for path in map(Path, sys.argv[1:]):
    if json.loads(path.read_text()).get("exit") != 0:
        raise SystemExit(f"baseline replay failed: {path}")
PY

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-table-loop.XXXXXX")
printf 'J table loop replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo/registry,rustup/toolchains,lean/SlotIrEval,rust/tests,extracted}
cp -cR "$builder/cargo/registry/cache" "$builder/cargo/registry/index" "$scratch/cargo/registry/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
cmp "$builder/rust/src/table_adapter.rs" "$record/builder/rust/table_adapter.rs"
cmp "$builder/rust/src/table_builder/definition.rs" "$record/builder/rust/definition.rs"
cmp "$builder/rust/src/slot_constants.rs" "$record/rust/src/lib.rs"
cp "$builder/rust/"{Cargo.toml,Cargo.lock} "$scratch/rust/"
cp -R "$builder/rust/src" "$scratch/rust/"
cp "$here/rust/block_definition.rs" "$scratch/rust/src/"
cp "$here/rust/tests/block_definition.rs" "$scratch/rust/tests/"
printf '\npub mod block_definition;\n' >> "$scratch/rust/src/lib.rs"
cp "$ordered/lean/SlotIrEval/Loop.lean" "$scratch/lean/SlotIrEval/"
cp "$here"/lean/*.lean "$scratch/lean/"
python3 "$record/builder/stage_proofs.py" "$record/builder" "$record" "$evaluated" "$scratch/lean"

export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$routed/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$ordered/lean:$instances/lean:$routed/lean:$tables/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-table-loop-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 540 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        record=$3
        cd "$scratch/rust"
        cargo test --offline --locked --test block_definition
        charon cargo --preset=aeneas --start-from crate::block_definition \
            --start-from crate::slots_loop::run --start-from crate::routed_step::step \
            --start-from crate::slot_step::step --dest-file "$scratch/extracted/SlotIrEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar -dest "$scratch/extracted" "$scratch/extracted/SlotIrEval.llbc"
        cd "$scratch/extracted"
        shasum -a 256 -c "$here/extraction.sha256"
        cd "$scratch/lean"
        for module in Types Funs; do
            cp "$scratch/extracted/$module.lean" "SlotIrEval/$module.lean"
            lean -o "SlotIrEval/$module.olean" "SlotIrEval/$module.lean"
        done
        lean -o SlotIrEval/Loop.olean SlotIrEval/Loop.lean
        for module_list in "$record/builder/proof-modules.txt" "$here/proof-modules.txt"; do
            while IFS= read -r module; do
                lean -o "$module.olean" "$module.lean"
            done < "$module_list"
        done
    ' bash "$here" "$scratch" "$record"

python3 - "$scratch/replay.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text()
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
expected = {
    "SlotVerify.TableBuilder.projected_jPkR_define",
    "SlotVerify.Ordered.reached_history_row_sizes",
    "SlotVerify.TableBuilder.shipped_program_geometry",
    "SlotVerify.TableBuilder.definition_program_geometry",
    "SlotVerify.TableBuilder.Native.native_draw_buffer_matches",
    "SlotVerify.TableBuilder.Native.shipped_step_ir",
    "SlotVerify.TableBuilder.Native.native_stage_definition_matches",
    "SlotVerify.Ordered.table_stage_run_refines",
    "SlotVerify.Ordered.installed_table_stage_run",
}
if expected - reports.keys():
    raise SystemExit(f"missing axiom reports: {sorted(expected - reports.keys())}")
for name, axioms in reports.items():
    extras = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extras:
        raise SystemExit(f"{name}: unexpected axioms {sorted(extras)}")
if "test result: ok. 3 passed" not in log:
    raise SystemExit("missing successful native buffer and refusal checks")
print(f"{len(reports)} axiom reports and 3 native tests checked")
PY
