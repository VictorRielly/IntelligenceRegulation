#!/bin/bash
set -euo pipefail

if [[ $# -ne 6 ]]; then
    printf 'usage: bash builder/replay.sh D102_TOOLS BUILT_FORMAL ROUTED_REPLAY LOOP_REPLAY TABLE_REPLAY EVALUATOR_REPLAY\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
ordered=$(cd "$4" && pwd -P)
table=$(cd "$5" && pwd -P)
evaluated=$(cd "$6" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
tables=$(cd "$here/.." && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-table-definition.XXXXXX")
printf 'J table definition replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo/registry,rustup/toolchains,lean/SlotIrEval,rust,extracted}

python3 - "$routed/guard.json" "$ordered/guard.json" "$table/replay.json" "$table/kernel.json" \
    "$table/capture.json" "$evaluated/replay.json" <<'PY'
import json
import sys
from pathlib import Path

for path in map(Path, sys.argv[1:]):
    if json.loads(path.read_text()).get("exit") != 0:
        raise SystemExit(f"baseline replay failed: {path}")
PY

cp -cR "$routed/cargo/registry/cache" "$routed/cargo/registry/index" "$scratch/cargo/registry/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp "$ordered/rust/"{Cargo.toml,Cargo.lock} "$scratch/rust/"
cp -R "$ordered/rust/src" "$scratch/rust/"
cp "$ordered/lean/SlotIrEval/Loop.lean" "$scratch/lean/SlotIrEval/"
cp "$here/rust/table_adapter.rs" "$scratch/rust/src/"
cp "$tables/rust/src/lib.rs" "$scratch/rust/src/slot_constants.rs"
mkdir "$scratch/rust/src/table_builder"
cp "$here/rust/definition.rs" "$scratch/rust/src/table_builder/"
python3 - "$tables" "$scratch/rust/src" <<'PY'
import sys
from pathlib import Path

tables, source = map(Path, sys.argv[1:])
evaluator = (tables / "evaluator/rust/src/lib.rs").read_text()
if evaluator.count("pub mod field;\n") != 1 or evaluator.count("use field::") != 1:
    raise SystemExit("unexpected evaluator module header")
evaluator = evaluator.replace("pub mod field;\n", "").replace("use field::", "use crate::field::")
guard = (tables / "guard/check_nonzero.rs").read_text()
(source / "table_builder.rs").write_text(evaluator + guard + "\npub mod definition;\n")
with (source / "lib.rs").open("a") as lib:
    lib.write("\npub mod table_builder;\npub mod table_adapter;\npub mod slot_constants;\n")
PY

python3 "$here/stage_proofs.py" "$here" "$tables" "$evaluated" "$scratch/lean"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$routed/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$ordered/lean:$routed/lean:$table/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-table-definition-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 720 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo check --offline --locked
        charon cargo --preset=aeneas --start-from crate::table_adapter::define_step \
            --start-from crate::slots_loop::run --start-from crate::routed_step::step \
            --start-from crate::slot_step::step --dest-file "$scratch/extracted/SlotIrEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar -dest "$scratch/extracted" "$scratch/extracted/SlotIrEval.llbc"
        cd "$scratch/lean"
        for module in Types Funs; do
            cmp "$scratch/extracted/$module.lean" "$here/lean/SlotIrEval/$module.lean"
            cp "$scratch/extracted/$module.lean" "SlotIrEval/$module.lean"
            lean -o "SlotIrEval/$module.olean" "SlotIrEval/$module.lean"
        done
        lean -o SlotIrEval/Loop.olean SlotIrEval/Loop.lean
        while IFS= read -r module; do
            lean -o "$module.olean" "$module.lean"
        done < "$here/proof-modules.txt"
        lean SlotConstDefinitionStepAudit.lean
    ' bash "$here" "$scratch"

python3 - "$scratch/replay.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text()
expected = {
    "SlotVerify.TableBuilder.Native.decode_template_view",
    "SlotVerify.TableBuilder.Native.checked_builder_models",
    "SlotVerify.TableBuilder.Native.resolve_loop_models",
    "SlotVerify.TableBuilder.Native.shippedDefine_models",
    "SlotVerify.TableBuilder.Native.shippedDefinitionIndices_fit",
    "SlotVerify.TableBuilder.Native.adapter_runs",
    "SlotVerify.TableBuilder.Native.shipped_slot_words",
    "SlotVerify.TableBuilder.Native.slot_words_out_of_range",
    "SlotVerify.TableBuilder.Native.slot_words_unterminated",
    "SlotVerify.TableBuilder.Native.shipped_step_definition_matches",
    "SlotVerify.TableBuilder.Native.reached_step_definition_matches",
}
items = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", log, re.M))
if expected - items.keys():
    raise SystemExit(f"missing axiom reports: {sorted(expected - items.keys())}")
for declaration, axioms in items.items():
    extra = set(re.split(r"[,\s]+", axioms)) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"{declaration}: unexpected axioms {sorted(extra)}")
if "598 captured slot-step definitions matched (6006 tables, 5772 nodes, 910 terms, 1222 public lookups)" not in log:
    raise SystemExit("missing complete capture comparison")
print(f"{len(items)} axiom reports and 598 definitions checked")
PY
