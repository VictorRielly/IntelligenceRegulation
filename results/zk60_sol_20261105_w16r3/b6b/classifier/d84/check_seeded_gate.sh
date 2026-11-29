#!/bin/sh
set -eu

work=$1
target=$2
fixture=$3
py=$4
runner=$5
export HL_GPU=0 HL_GPU_REQUIRED=0 HL_PB_ORACLE=0

for role in frozen tiled; do
    cargo build --offline --locked --release -j 3 --target-dir "$target" \
        --manifest-path "$work/$role-source/hashline/Cargo.toml" --example d84_first_block_fixture
    cp "$target/release/examples/d84_first_block_fixture" "$work/$role-compiled-fixture"
done

"$py" -B "$runner" "$work" "$fixture" "$work/frozen-compiled-fixture" "$work/tiled-compiled-fixture"
