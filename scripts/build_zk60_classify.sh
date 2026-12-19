#!/bin/bash
# Build the classifier prover and verifier from an exact Git revision.
set -euo pipefail

if [[ $# -ne 3 ]]; then
    echo "Usage: $0 REPOSITORY REVISION NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi

repository=$1
revision=$(git -C "$repository" rev-parse --verify --end-of-options "$2^{commit}")
mkdir -- "$3"
output=$(cd -- "$3" && pwd -P)
source_root="$output/source"
staged="$output/.binaries"
mkdir -- "$source_root" "$staged"
git -C "$repository" archive "$revision" ops/zkp-mvp/gpu-metal | tar -xf - -C "$source_root"

# Place all path dependencies inside one workspace so Cargo assigns stable crate identities.
manifest="$source_root/ops/zkp-mvp/gpu-metal/hashline/Cargo.toml"
cat > "$output/Cargo.toml" <<'TOML'
[workspace]
members = ["source/ops/zkp-mvp/gpu-metal/hashline"]
resolver = "2"
exclude = [
    "source/ops/zkp-mvp/gpu-metal/zkp-core",
    "source/ops/zkp-mvp/gpu-metal/wide/native",
    "source/ops/zkp-mvp/gpu-metal/multiproof",
    "source/ops/zkp-mvp/gpu-metal/private-block-kernel",
    "source/ops/zkp-mvp/gpu-metal/private-block-kernel-shaped",
]
TOML
# Workspace builds take the release profile and dependency lock from the workspace root.
awk '
    /^\[/ { release = ($0 == "[profile.release]") }
    release { print }
' "$manifest" >> "$output/Cargo.toml"
cp -- "$(dirname "$manifest")/Cargo.lock" "$output/Cargo.lock"

export SOURCE_DATE_EPOCH
SOURCE_DATE_EPOCH=$(git -C "$repository" show -s --format=%ct "$revision")
export ZERO_AR_DATE=1
export CARGO_INCREMENTAL=0
export CARGO_TARGET_DIR="$output/target"
export CARGO_ENCODED_RUSTFLAGS
rust_sysroot=$(rustc --print sysroot)
CARGO_ENCODED_RUSTFLAGS=$(printf '%s\037%s\037%s\037%s\037%s' \
    "--remap-path-prefix=$CARGO_TARGET_DIR=/target" \
    "--remap-path-prefix=$output=/zk60-build" \
    "--remap-path-prefix=$HOME=/build-user" \
    "--remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo" \
    "--remap-path-prefix=$rust_sysroot=/rust")
export RUSTC_WRAPPER=
export RUSTC_WORKSPACE_WRAPPER=

cd -- "$output"
build=(cargo build --manifest-path "$manifest" --release --locked --offline --example zk60_classify --jobs 4 --no-default-features)
classifier="$CARGO_TARGET_DIR/release/examples/zk60_classify"

"${build[@]}" --features gpu-metal
install -m 755 "$classifier" "$staged/prover"
"${build[@]}"
install -m 755 "$classifier" "$staged/verifier"
mv -- "$staged" "$output/bin"

printf 'revision %s\n' "$revision"
cargo --version
rustc --version
cd -- "$output"
shasum -a 256 bin/prover bin/verifier | tee SHA256SUMS
