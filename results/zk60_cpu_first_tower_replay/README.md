# Serial first tower replay for the installed J v2 block

`TowerFold.replay_first_refines` checks the proposed Rust transition after the
weighted claim batch. It runs the installed seven-round scalar fold, derives
275 ordered W2 positions, reads the two authenticated A/H columns per
position, and checks the actual first BAT. The model result carries the W2
rows, width, full ordered weight vector, target, and child transcript. The
native result includes the planner, column, and draw refusals.

`TowerFold.first_at_source_refines` composes the same Rust transition with
`batch_claims::from_weighted` and ends at `firstBlockReplayR lrV2`.
`TowerFold.source_batch_term_facts` derives the term requirements used there
from the source message spans, optional point arities, and canonical point
values. The theorem also uses the prepared source and draw lengths, the
configured A/H key agreement, and the previously checked hash interfaces.
The boundary is a decoded first rung. The W2/W3 transitions and BASE follow
at a separate boundary.

The first generator message uses the checked serial forward NTT. Padding
and mask sections retain the generator order. Identical source terms are
merged before their contributions are applied to the message.

## Replay

Run the published Merkle authenticator, CPU NTT driver, all-stages NTT, and
single-statement NTT stage replays first. Pass the four evidence directories
with their built Lean modules.

```sh
bash replay.sh D102_TOOLS BUILT_FORMAL OFFLINE_CARGO_HOME \
  AUTH_REPLAY NTT_DRIVER_REPLAY NTT_ALL_STAGES_REPLAY NTT_STAGE_STEP_REPLAY
```

The replay stages pinned Rust and Lean sources, runs the native fixtures,
checks the exact extraction after normalizing absolute dependency paths in
source comments, rebuilds the Lean proof modules, and audits
the proof axioms. Set `FOLD_WAIT_SECS` to change the shared guard admission
wait.
