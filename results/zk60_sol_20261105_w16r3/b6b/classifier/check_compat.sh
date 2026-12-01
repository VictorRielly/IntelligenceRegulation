#!/bin/sh
set -eu

src=$1
target=$2
venv_python=$3
legacy_work=$4
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)

# A previously queued run may point at the known non-compiling pre-audit
# snapshot. Don't spend the shared build slot elaborating that test crate.
if ! rg -Fq "legacy and compact A/H openings cannot coexist" "$src/src/private_block/protocol.rs"; then
    printf '%s\n' "Rebuild the scratch overlay with the compatibility fixes before running this batch." >&2
    exit 2
fi

export HL_GPU=0 HL_GPU_REQUIRED=0 HL_PB_ORACLE=0 RAYON_NUM_THREADS=8
test_one() {
    cargo test --release --offline --features gpu-metal --manifest-path "$src/Cargo.toml" --target-dir "$target" --lib "$1" -- --test-threads=1 --nocapture
}

test_one w16r2_profiles_fix_rate_one_half_and_q_280_and_change_nothing_else
test_one b6b_is_additive_and_keeps_the_native_circuit_layout
test_one w16r2_rung_core_proves_and_verifies_and_its_golden_digest_is_pinned
cargo build --release --offline --features gpu-metal --manifest-path "$src/Cargo.toml" --target-dir "$target" --example zk60_classify
"$venv_python" -IB "$here/verify_legacy.py" "$legacy_work" "$target/release/examples/zk60_classify"
