#!/bin/bash
set -euo pipefail
rust=$1
output=$2
mkdir -p "$output"
cd "$rust"
charon cargo --preset=aeneas \
    --start-from crate::slot_step::step --start-from crate::routed_step::step \
    --start-from crate::header --start-from crate::position --start-from crate::opening_indices \
    --start-from crate::mask_weights --start-from crate::mask_prefix --start-from crate::mask_direct \
    --start-from crate::mask_eval --start-from crate::mask_path --start-from crate::mask_columns \
    --start-from crate::mask_field --start-from crate::frontier_positions --start-from crate::frontier_tables \
    --start-from crate::frontier_read::geometry --start-from crate::frontier_read::take \
    --start-from crate::frontier_read::digest --start-from crate::frontier_read::word \
    --start-from crate::frontier_payload::canonical_words --start-from crate::frontier_payload::leaf \
    --start-from crate::frontier_expand::expand --start-from crate::frontier_wire::expand \
    --start-from crate::tower_read --start-from crate::tower_first --start-from crate::tower_wire \
    --dest-file "$output/SlotIrEval.llbc" -- --lib --offline --locked
aeneas -backend lean -split-files -no-progress-bar -dest "$output" "$output/SlotIrEval.llbc"
