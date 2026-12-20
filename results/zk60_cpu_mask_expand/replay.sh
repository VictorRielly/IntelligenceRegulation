#!/bin/bash
set -euo pipefail
if [[ $# -lt 3 || $# -gt 4 ]]; then
    printf 'usage: bash replay.sh D102_TOOLS BUILT_FORMAL MASK_COLUMNS_REPLAY [CARGO_CACHE]\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
baseline=$(cd "$3" && pwd -P)
cache=$(cd "${4:-$baseline/cargo}" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
(cd "$model" && shasum -a 256 -c "$here/model.sha256")
python3 - "$repo" "$here/PINS.json" "$bundle" <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess
import sys
repo, manifest, bundle = map(Path, sys.argv[1:])
pins = json.loads(manifest.read_text())
tools = json.loads(subprocess.check_output(['git', 'show', pins['tools_revision'] +
    ':results/zk60_agy_d102c_spike_20261203/PINS.json'], cwd=repo))['upstream_aeneas']
for binary, key in [('charon', 'bundled_charon_bin_sha256'),
                    ('charon-driver', 'bundled_charon_driver_sha256'), ('aeneas', 'aeneas_bin_sha256')]:
    if hashlib.sha256((bundle / 'aeneas' / binary).read_bytes()).hexdigest() != tools[key]:
        raise SystemExit('translator pin mismatch: ' + binary)
PY
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-mask-expand.XXXXXX")
printf 'Complete expansion replay evidence: %s\n' "$scratch"
python3 "$here/stage.py" "$here" "$repo" "$baseline" "$scratch"
mkdir -p "$scratch"/{cargo,rustup/toolchains}
cp -cR "$cache/registry" "$scratch/cargo/"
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
python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-mask-expand-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 600 --max-secs 900 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo test --offline --locked --test frontier_positions --test frontier_tables \
            --test frontier_read --test frontier_payload --test frontier_position_read \
            --test frontier_initial --test frontier_expand
        bash "$here/extract.sh" "$scratch/rust" "$scratch/extracted"
        bash "$here/extract_frame.sh" "$scratch/frame-rust" "$scratch/frame-extracted"
        (cd "$scratch/extracted" && shasum -a 256 -c "$here/extraction.sha256")
        (cd "$scratch/frame-extracted" && shasum -a 256 -c "$here/frame-extraction.sha256")
        for kind in Types Funs; do
            cp "$scratch/extracted/$kind.lean" "$scratch/lean/SlotIrEval/$kind.lean"
            cp "$scratch/frame-extracted/$kind.lean" "$scratch/lean/WireFieldReader/$kind.lean"
        done
        cd "$scratch/lean"
        while IFS= read -r module; do lean -o "$module.olean" "$module.lean"; done < "$here/proof-modules.txt"
        cd "$scratch/interop"
        cargo test --offline --locked --test expansion
        python3 "$here/negative.py" "$here" "$scratch"
    ' bash "$here" "$scratch"
python3 "$here/check_evidence.py" "$scratch/replay.log"
