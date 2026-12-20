#!/bin/bash
set -euo pipefail
if [[ $# -ne 8 ]]; then
    printf 'usage: bash replay.sh D102_TOOLS BUILT_FORMAL OFFLINE_CARGO_HOME AUTH_REPLAY NTT_DRIVER_REPLAY NTT_ALL_STAGES_REPLAY NTT_STAGE_STEP_REPLAY FIRST_REPLAY\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
cached_cargo=$(cd "$3" && pwd -P)
auth=$(cd "$4/lean" && pwd -P)
driver=$(cd "$5/lean" && pwd -P)
stages=$(cd "$6/lean" && pwd -P)
stage=$(cd "$7/lean" && pwd -P)
first=$(cd "$8" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-later-replay.XXXXXX")
printf 'Later-rung replay evidence: %s\n' "$scratch"
(cd "$model" && shasum -a 256 -c "$here/model.sha256")
python3 "$here/stage.py" "$here" "$repo" "$bundle" "$spike" "$scratch" "$first"
mkdir -p "$scratch"/{bin,cargo/registry,rustup/toolchains}
cp "$bundle/aeneas/"{charon,charon-driver,aeneas} "$scratch/bin/"
cp -R "$bundle/aeneas/libs" "$scratch/bin/"
cp -cR "$cached_cargo/registry/cache" "$cached_cargo/registry/index" "$scratch/cargo/registry/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
lean_bin="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}"
test -x "$lean_bin"
export PATH="$(dirname "$lean_bin"):$scratch/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean:$auth:$driver:$stages:$stage"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | /usr/bin/grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | /usr/bin/grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"
python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-later-replay \
    --need-gib 4 --cap-gib 12 --wait-secs "${FOLD_WAIT_SECS:-1500}" --max-secs 360 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        auth=$3
        {
            cd "$scratch/rust"
            cargo test --offline --locked --lib later_rung_tests
            bash "$here/extract.sh" "$scratch/rust" "$scratch/extracted"
            cd "$scratch/extracted"
            shasum -a 256 -c "$here/extraction.sha256"
            linker="$scratch/first-record/results/zk60_cpu_first_tower_replay/link_merkle_types.py"
            python3 "$linker" Types.lean "$auth/CpuMerkleAuthenticate/Types.lean" "$scratch/lean/SlotIrEval/Types.lean"
            cp Funs.lean "$scratch/lean/SlotIrEval/"
            cd "$scratch/lean"
            for module in SlotIrEval/Types SlotIrEval/FunsExternal SlotIrEval/Funs; do
                lean -o "$module.olean" "$module.lean"
            done
            while IFS= read -r module; do lean -o "$module.olean" "$module.lean"; done < "$here/proof-modules.txt"
        } 2>&1 | tee "$scratch/positive.log"
        python3 "$here/check_evidence.py" "$scratch/positive.log"
    ' bash "$here" "$scratch" "$auth"
