#!/bin/bash
set -euo pipefail
crate=$1
extracted=$2
mkdir -p "$extracted"
cd "$crate"
charon cargo --preset=aeneas --start-from crate::slot_step::step \
    --start-from crate::routed_step::step --start-from crate::batch_claims::bind_claims \
    --start-from crate::source_prepare::prepare_installed --start-from crate::first_fold::replay_first_scalar \
    --start-from crate::generator_message::scatter_weights --start-from crate::generator_message::scale_message \
    --start-from crate::first_batch::draw_targets --start-from crate::first_batch::direct_sections \
    --start-from crate::first_batch::append_sections --start-from crate::first_column::fold_authenticated \
    --start-from crate::first_column::bind_generators --start-from crate::merged_terms::add_identical_terms \
    --start-from crate::header --start-from crate::position --start-from crate::opening_indices \
    --start-from crate::first_positions::plan_old_columns --start-from crate::old_columns::read_old_columns \
    --include cpu_merkle_authenticate::_ --start-from crate::replay_first::replay_first --include cpu_ntt_driver::_ \
    --start-from crate::later_rung::replay_to_base --start-from crate::tower_context::child_parent \
    --start-from crate::tower_context::absorb_terminal \
    --dest-file "$extracted/SlotIrEval.llbc" -- --lib --offline --locked
aeneas -backend lean -split-files -no-progress-bar -dest "$extracted" "$extracted/SlotIrEval.llbc"

# Aeneas records absolute dependency paths in source comments.
python3 - "$extracted" <<'PYTHON'
import re
import sys
from pathlib import Path

directory = Path(sys.argv[1])
dependency_comment = re.compile(r"(?m)^(    Source: ')[^'\n]*/(merkle-authenticate|ntt-driver)/")
for name in ("Types.lean", "Funs.lean"):
    path = directory / name
    normalized = dependency_comment.sub(r"\1../\2/", path.read_text())
    path.write_text(normalized)
PYTHON
