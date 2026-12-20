#!/bin/bash
set -euo pipefail

if [[ $# -ne 2 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY\n' >&2
    exit 2
fi

tools=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$tools/work/lean_v434"

for source in \
    lean-toolchain lake-manifest.json ZK60Formal/ExecField.lean ZK60Formal/ExecTranscript.lean \
    ZK60Formal/ExecMerkle.lean ZK60Formal/ExecMerkleSalted.lean ZK60Formal/B6bTowerExec.lean \
    ZK60Formal/Lib/SegmentRun/JHonest/ProverCommitSalted.lean; do
    if [[ ! -r "$model/$source" ]]; then
        printf 'Missing formal model source %s. Use a built checkout of the matching repository.\n' "$model/$source" >&2
        exit 2
    fi
    if ! git -C "$repo" show "HEAD:formal/$source" | cmp -s - "$model/$source"; then
        printf 'Formal model source %s differs from this repository. Use a matching build.\n' "$model/$source" >&2
        exit 2
    fi
done

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-merkle-authenticate.XXXXXX")
printf 'Replay evidence: %s\n' "$scratch"
python3 - "$tools" "$repo" <<'PY'
from pathlib import Path
import hashlib
import json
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

mkdir -p "$scratch"/{bin,cargo,rustup/toolchains,generated,lean/CpuMerkleAuthenticate,lean/TranscriptSpikeSplit}
cp "$tools/aeneas/"{aeneas,charon,charon-driver} "$scratch/bin/"
cp -R "$tools/aeneas/libs" "$scratch/bin/"
cp "$tools/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp -R "$here/rust" "$scratch/rust"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$tools/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true
export PATH="$scratch/bin:$tools/cargo/bin:$PATH"
export LEAN_PATH="$scratch/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-merkle-authenticate-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 300 --max-secs 300 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- \
    /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        transcript=$3
        cd "$scratch/rust"
        cargo test --offline --locked
        charon cargo --preset=aeneas --dest-file "$scratch/CpuMerkleAuthenticate.llbc"
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/generated" "$scratch/CpuMerkleAuthenticate.llbc"
        cd "$here"
        for name in Types Funs; do
            cmp "$scratch/generated/$name.lean" "CpuMerkleAuthenticate/$name.lean"
        done
        (
            cd "$transcript"
            for name in Types FunsExternal Funs; do
                lean -o "$scratch/lean/TranscriptSpikeSplit/$name.olean" "TranscriptSpikeSplit/$name.lean"
            done
            lean -o "$scratch/lean/TranscriptBridge.olean" TranscriptBridge.lean
        )
        for name in Types Funs Bytes; do
            lean -o "$scratch/lean/CpuMerkleAuthenticate/$name.olean" "CpuMerkleAuthenticate/$name.lean"
        done
        lean -o "$scratch/lean/CpuMerkleAuthenticateBridge.olean" CpuMerkleAuthenticateBridge.lean \
            | tee "$scratch/axioms.txt"
    ' bash "$here" "$scratch" "$repo/results/zk60_agy_d102c_transcript_20261203/lean"

python3 - "$scratch/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for theorem in ('proposed_authenticate_result', 'proposed_authenticate_refines'):
    name = f'CpuMerkleAuthenticate.{theorem}'
    report = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]+)\]$", text, re.M)
    if report is None or set(report[1].replace('\n', '').replace(' ', '').split(',')) - allowed:
        sys.exit(f'Unexpected axiom report for {name}: {text}')
print(text, end='')
PY
