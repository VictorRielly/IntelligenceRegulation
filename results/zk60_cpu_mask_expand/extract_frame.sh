#!/bin/bash
set -euo pipefail
rust=$1
output=$2
mkdir -p "$output"
cd "$rust"
charon cargo --preset=aeneas --start-from crate::decode_joint_block \
    --start-from crate::reader_take8 --start-from crate::reader_fp --start-from crate::reader_fp2 \
    --start-from crate::read_proposed_fp2_vec --start-from crate::read_proposed_column \
    --dest-file "$output/WireFieldReader.llbc" -- --lib --offline --locked
aeneas -backend lean -split-files -no-progress-bar -dest "$output" "$output/WireFieldReader.llbc"
