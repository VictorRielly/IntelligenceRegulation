# Table-driven slot definition

The Rust slot-number entry point joins the installed chunks in order and refuses a slot number outside 0–22 or a table that reaches the 32-chunk limit without an end marker. The builder decodes the words, checks the ordered nonzero expressions, and evaluates the slot definition. The adapter returns the existing Rust `slot_step::DefinitionData`, with the scheduled ordinal, rounds, degree and kind. It supplies ordered terminal and private tables, the evaluated IR and the hosted coefficients. An imaginary slice uses the field element `Fp2::U`.

A missing public index or an empty provider position returns `MalformedTable`. The builder owns the provider vector and transfers each supplied public table into the slot definition. A present empty vector is a supplied value. The checked slot programs assign public ordinals consecutively, so each supplied vector is used once. `PublicTablesAgree` gives value equality for the provider at the current history and draws.

The two definition theorems use these conditions.

- Public tables agree at the reached history and current draws. The public table adapters supply and prove the corresponding indices as they compute the actual values.
- The draws buffer and three header inputs match the model history. The ordered loop supplies the retained history and current draws. `filledDrawBuffer_matches` relates their fixed-stride layout to the model.
- The header challenges are canonical. The block-start reader supplies `HeaderCanonical`. The accepted-history proof then gives `HistCanon` for each reached definition.
- The stage layout and shape match the block. The stage adapter supplies the stage header’s approved calibration to each block, the endpoint mask rows from `stage_layout`, and the ordinal, rounds, degree and kind from the installed slot schedule.
- The block model uses the installed slot definitions with the stage’s endpoint rows. The loop integration will prove that the installed `project` and its row patch agree with `defineS (stageProgram stage) expected`.

The comparison runs the Rust builder and adapter through their combined Lean extraction on 598 definitions from 26 blocks. It checks metadata, table descriptors and private claims, the evaluated IR, and hosted coefficients against the captures. It also checks public ordinals using distinct vectors and confirms the missing-table and out-of-range slot refusals. The native chunk join is compared directly with the checked reader for all 23 scheduled slots. The public value families are represented by the provider agreement.

The replay requires Lean 4.34.1 on arm64 macOS, the pinned D102 tool bundle, a built formal tree, and the successful routed-step, ordered-loop, constant-table, and evaluator replay directories.

```sh
bash builder/replay.sh D102_TOOLS BUILT_FORMAL ROUTED_REPLAY LOOP_REPLAY TABLE_REPLAY EVALUATOR_REPLAY
```

Clean replay `db745ac434c6` reproduced both generated Lean files and checked 134 axiom reports and all 598 definitions. The guarded run took 319 seconds and peaked at 4.32 GiB sampled RSS.
