#!/bin/bash
set -euo pipefail
if [[ $# -ne 3 ]]; then
    printf 'usage: bash replay.sh D102_TOOLS BUILT_FORMAL DIRECT\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
baseline=$(cd "$3" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
(cd "$model" && shasum -a 256 -c "$here/model.sha256")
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
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-mask-columns.XXXXXX")
printf 'Complete mask replay evidence: %s\n' "$scratch"
python3 "$here/stage.py" "$here" "$repo" "$baseline" "$scratch"
mkdir -p "$scratch"/{cargo,rustup/toolchains}
cp -cR "$baseline/cargo/registry" "$scratch/cargo/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
lean_bin="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}"
test -x "$lean_bin"
export PATH="$(dirname "$lean_bin"):$bundle/aeneas:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"
python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-mask-columns-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 600 --max-secs 480 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo test --offline --locked --test mask_columns --test mask_field
        charon cargo --preset=aeneas --start-from crate::slot_step::step --start-from crate::routed_step::step \
            --start-from crate::header --start-from crate::position --start-from crate::opening_indices --start-from crate::mask_weights --start-from crate::mask_prefix --start-from crate::mask_direct --start-from crate::mask_eval --start-from crate::mask_path --start-from crate::mask_columns --start-from crate::mask_field \
            --dest-file "$scratch/extracted/SlotIrEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar -dest "$scratch/extracted" "$scratch/extracted/SlotIrEval.llbc"
        cd "$scratch/extracted"
        test ! -f FunsExternal_Template.lean
        shasum -a 256 -c "$here/extraction.sha256"
        cd "$scratch/lean"
        for module in Types Funs; do
            cp "$scratch/extracted/$module.lean" "SlotIrEval/$module.lean"
            lean -o "SlotIrEval/$module.olean" "SlotIrEval/$module.lean"
        done
        while IFS= read -r module; do lean -o "$module.olean" "$module.lean"; done < "$here/proof-modules.txt"
        python3 "$here/negative.py" "$here" "$scratch"
    ' bash "$here" "$scratch"
python3 "$here/check_evidence.py" "$scratch/replay.log"
