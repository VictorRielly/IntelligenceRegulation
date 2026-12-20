#!/bin/bash
set -euo pipefail
if [[ $# -ne 7 ]]; then
    printf 'usage: bash replay.sh D102_TOOLS BUILT_FORMAL ROUTED INSTANCES ORDERED TABLES INSTALLED_LOOP\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
instances=$(cd "$4" && pwd -P)
ordered=$(cd "$5" && pwd -P)
tables=$(cd "$6" && pwd -P)
installed=$(cd "$7" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"

(cd "$model" && shasum -a 256 -c "$here/model.sha256")
python3 - "$routed/guard.json" "$instances/guard.json" "$ordered/guard.json" "$tables/kernel.json" "$installed/replay.json" <<'PY'
import json
from pathlib import Path
import sys
for path in map(Path, sys.argv[1:]):
    if json.loads(path.read_text()).get("exit") != 0:
        raise SystemExit(f"unsuccessful prerequisite: {path}")
PY
python3 - "$repo" "$here/NATIVE.json" "$bundle" <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess
import sys
repo, manifest, bundle = map(Path, sys.argv[1:])
pins = json.loads(manifest.read_text())
for file in pins['files']:
    data = subprocess.check_output(['git', 'show', pins['revision'] + ':' + file['path']], cwd=repo)
    if hashlib.sha256(data).hexdigest() != file['sha256']:
        raise SystemExit('native source pin mismatch: ' + file['path'])
tools = json.loads(subprocess.check_output(['git', 'show', 'b2d596e35ba44de440a29a98c5d1215ea863b8bb:results/zk60_agy_d102c_spike_20261203/PINS.json'], cwd=repo))['upstream_aeneas']
for binary, key in [('charon', 'bundled_charon_bin_sha256'), ('charon-driver', 'bundled_charon_driver_sha256'), ('aeneas', 'aeneas_bin_sha256')]:
    if hashlib.sha256((bundle / 'aeneas' / binary).read_bytes()).hexdigest() != tools[key]:
        raise SystemExit('translator pin mismatch: ' + binary)
PY
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-fixed-checks.XXXXXX")
printf 'J fixed checks replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo,rustup/toolchains,lean/BlockFixedChecks,extracted}
cp -R "$here/rust" "$scratch/"
cp "$here"/lean/*.lean "$scratch/lean/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
lean_bin="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}"
test -x "$lean_bin"
export PATH="$(dirname "$lean_bin"):$bundle/aeneas:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$installed/lean:$ordered/lean:$instances/lean:$routed/lean:$tables/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-fixed-checks-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 600 --max-secs 300 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo test --offline --locked
        charon cargo --preset=aeneas --start-from crate::entry --start-from crate::finish \
            --start-from crate::functional_count --dest-file "$scratch/extracted/BlockFixedChecks.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar -dest "$scratch/extracted" "$scratch/extracted/BlockFixedChecks.llbc"
        cd "$scratch/extracted"
        test ! -f FunsExternal_Template.lean
        shasum -a 256 -c "$here/extraction.sha256"
        cd "$scratch/lean"
        for module in Types Funs; do
            cp "$scratch/extracted/$module.lean" "BlockFixedChecks/$module.lean"
            lean -o "BlockFixedChecks/$module.olean" "BlockFixedChecks/$module.lean"
        done
        while IFS= read -r module; do lean -o "$module.olean" "$module.lean"; done < "$here/proof-modules.txt"
        python3 "$here/negative.py" "$here" "$scratch"
        python3 "$here/rule-negative.py" "$here" "$scratch"
    ' bash "$here" "$scratch"
python3 "$here/check_evidence.py" "$scratch/replay.log"
