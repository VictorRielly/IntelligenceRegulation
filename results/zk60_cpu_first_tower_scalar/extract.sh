#!/bin/bash
set -euo pipefail
rust=$(cd "$1" && pwd -P)
mkdir -p "$2"
output=$(cd "$2" && pwd -P)
cd "$rust"
charon cargo --preset=aeneas --start-from crate::slot_step::step \
    --start-from crate::routed_step::step --start-from crate::batch_claims::bind_claims \
    --start-from crate::source_prepare::prepare_installed --start-from crate::first_fold::replay_first_scalar \
    --dest-file "$output/SlotIrEval.llbc" -- --lib --offline --locked
aeneas -backend lean -split-files -no-progress-bar -dest "$output" "$output/SlotIrEval.llbc"
