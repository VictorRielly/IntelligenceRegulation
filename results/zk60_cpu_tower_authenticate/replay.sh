#!/bin/bash
set -euo pipefail
if [[ $# -ne 2 ]]; then
    printf 'usage: bash replay.sh D102_TOOLS BUILT_FORMAL\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
(cd "$model" && shasum -a 256 -c "$here/model.sha256")
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-tower-authenticate.XXXXXX")
printf 'Tower authentication replay evidence: %s\n' "$scratch"
python3 - "$repo" "$here" "$bundle" "$scratch" <<'PY'
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
repo, here, bundle, scratch = map(Path, sys.argv[1:])
pins = json.loads((here / 'PINS.json').read_text())
tools = json.loads(subprocess.check_output(['git', 'show', pins['tools_revision'] +
    ':results/zk60_agy_d102c_spike_20261203/PINS.json'], cwd=repo))['upstream_aeneas']
for binary, key in [('charon', 'bundled_charon_bin_sha256'),
                    ('charon-driver', 'bundled_charon_driver_sha256'), ('aeneas', 'aeneas_bin_sha256')]:
    if hashlib.sha256((bundle / 'aeneas' / binary).read_bytes()).hexdigest() != tools[key]:
        raise SystemExit('translator pin mismatch: ' + binary)
for group in ['rust', 'lean']:
    for relative, entry in pins[group].items():
        data = subprocess.check_output(['git', 'show', entry['revision'] + ':' + entry['path']], cwd=repo)
        if hashlib.sha256(data).hexdigest() != entry['sha256']:
            raise SystemExit('source pin mismatch: ' + relative)
        target = scratch / group / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
shutil.copyfile(here / 'lean/TowerAuthentication.lean', scratch / 'lean/TowerAuthentication.lean')
PY
mkdir -p "$scratch"/{cargo,rustup/toolchains,extracted}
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
python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-tower-authenticate-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 600 --max-secs 180 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo test --offline --locked
        charon cargo --preset=aeneas --dest-file "$scratch/extracted/CpuMerkleAuthenticate.llbc"
        aeneas -backend lean -split-files -no-progress-bar -dest "$scratch/extracted" "$scratch/extracted/CpuMerkleAuthenticate.llbc"
        (cd "$scratch/extracted" && shasum -a 256 -c "$here/extraction.sha256")
        for kind in Types Funs; do cp "$scratch/extracted/$kind.lean" "$scratch/lean/CpuMerkleAuthenticate/$kind.lean"; done
        cd "$scratch/lean"
        while IFS= read -r module; do lean -o "$module.olean" "$module.lean"; done < "$here/proof-modules.txt"
    ' bash "$here" "$scratch"
python3 "$here/check_evidence.py" "$scratch/replay.log"
