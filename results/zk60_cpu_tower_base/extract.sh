#!/bin/bash
set -euo pipefail
crate=$(cd "$1" && pwd -P)
output=$2
mkdir -p "$output"
cd "$crate"
charon cargo --preset=aeneas --start-from crate::slot_step::step --start-from crate::routed_step::step --start-from crate::header --start-from crate::position --start-from crate::opening_indices --start-from crate::mask_weights --start-from crate::mask_prefix --start-from crate::mask_direct --start-from crate::mask_eval --start-from crate::mask_path --start-from crate::mask_columns --start-from crate::mask_field --start-from crate::base_arith::generator_at --start-from crate::base_arith::dot --start-from crate::base_check::verify --dest-file "$output/SlotIrEval.llbc" -- --lib --offline --locked
aeneas -backend lean -split-files -no-progress-bar -dest "$output" "$output/SlotIrEval.llbc"
