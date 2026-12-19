#!/bin/bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY\n' >&2
    exit 2
fi

tools=$(cd "$1" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$tools/work/lean_v434"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/wire-field-reader.XXXXXX")
printf 'Replay evidence: %s\n' "$scratch"

python3 "$here/emit_slice.py" --check
python3 - "$tools" "$repo" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

tools, repo = map(Path, sys.argv[1:])
pin = json.loads((repo / 'results/zk60_agy_d102c_spike_20261203/PINS.json').read_text())
for name, key in (
    ('aeneas', 'aeneas_bin_sha256'),
    ('charon', 'bundled_charon_bin_sha256'),
    ('charon-driver', 'bundled_charon_driver_sha256'),
):
    actual = hashlib.sha256((tools / 'aeneas' / name).read_bytes()).hexdigest()
    if actual != pin['upstream_aeneas'][key]:
        sys.exit(f'{name} has the wrong SHA-256: {actual}')
PY

mkdir -p "$scratch"/{bin,cargo,rustup/toolchains,generated,lean/WireFieldReader,lean/ZK60Formal,src/ZK60Formal}
cp "$tools/aeneas/"{aeneas,charon,charon-driver} "$scratch/bin/"
cp -R "$tools/aeneas/libs" "$scratch/bin/"
cp "$tools/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp -R "$here/rust" "$scratch/rust"
git -C "$repo" show a156784412119eb19ebdbed4b1b42abf9bb28bc7:formal/ZK60Formal/ExecField.lean \
    > "$scratch/src/ZK60Formal/ExecField.lean"

export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$tools/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true
export PATH="$scratch/bin:$tools/cargo/bin:$PATH"
# Lean takes a module's root from the first matching search directory.
# Share the checked dependencies read-only and build only ExecField locally.
python3 - "$spike/.lake/build/lib/lean/ZK60Formal" "$scratch/lean/ZK60Formal" <<'PY_MODULES'
from pathlib import Path
import sys

original, local = map(Path, sys.argv[1:])
for artifact in original.iterdir():
    if not artifact.name.startswith('ExecField.'):
        (local / artifact.name).symlink_to(artifact)
PY_MODULES
export LEAN_PATH="$scratch/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done

rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label wire-field-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 300 --max-secs 300 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- \
    /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo test --offline --locked
        charon cargo --preset=aeneas --dest-file "$scratch/WireFieldReader.llbc"
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/generated" "$scratch/WireFieldReader.llbc"

        cd "$here"
        for name in Types Funs; do
            cmp "$scratch/generated/$name.lean" "WireFieldReader/$name.lean"
        done
        for name in Types FunsExternal Funs; do
            lean -o "$scratch/lean/WireFieldReader/$name.olean" "WireFieldReader/$name.lean"
        done
        lean --root="$scratch/src" -o "$scratch/lean/ZK60Formal/ExecField.olean" \
            "$scratch/src/ZK60Formal/ExecField.lean"
        lean -o "$scratch/lean/WireFieldReaderBridge.olean" WireFieldReaderBridge.lean \
            | tee "$scratch/axioms.txt"
    ' bash "$here" "$scratch"

python3 - "$scratch/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for theorem in (
    'reader_take8_refines', 'reader_fp_refines', 'reader_fp2_refines',
    'read_proposed_fp2_vec_refines', 'read_proposed_column_refines',
):
    report = re.search(rf"^'WireFieldReader\.{theorem}' depends on axioms: \[(.*)\]$", text, re.M)
    if report is None or set(report[1].split(', ')) - allowed:
        sys.exit(f'Unexpected axiom report for {theorem}: {text}')
print(text, end='')
PY
