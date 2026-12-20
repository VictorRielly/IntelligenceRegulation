# Native table builder in the ordered J v2 loop

`StageDefinition` implements the existing Rust `BlockDefinitionBuilder` trait. It copies earlier draws and the current slot’s draws into their original rows of a zero-filled 23 by 64 buffer. It rejects a slot outside the installed range, history extending beyond the slot, and any row with more than 64 draws. The builder reads alpha, beta, and gamma from the loop history. Stage calibration and endpoint rows come from the installed stage, and the public provider receives the current history and draws. Malformed data and a zero batching challenge map to distinct refusal codes.

`projected_jPkR_define` proves that the installed block’s definition, after endpoint projection, is the symbolic definition numbered with the stage’s endpoint mask rows. `native_draw_buffer_matches` proves the zero-padded Rust layout. `installed_table_stage_run` refines the normal ordered loop using the extracted trait instance. It obtains the builder relation from each reached call and uses the projected model internally. It returns the model result for the installed block.

The theorem uses the approved stage’s calibration, layout and matching 23-step schedule, including the shipped endpoint row pairs `(128, 128)` and `(130, 128)`. It takes the initial canonical header, the empty initial history and accumulator, and the hash correspondence used by the ordered verifier. The public provider supplies the tables at the indices read at each reached history and current draw list. The transcript bound supplies room for that call’s draws and verifier rounds.

Use Lean 4.34.1 on arm64 macOS and the pinned D102 bundle. The six replay arguments are successful scratch directories from the earlier routed-step, routed instances, ordered-loop, constant-table, evaluator and native builder replays.

```sh
bash loop/replay.sh D102_TOOLS BUILT_FORMAL ROUTED INSTANCES ORDERED TABLES EVALUATOR BUILDER
```

The replay checks both extracted Lean file digests, recompiles the builder and loop proofs, and checks the three native buffer and refusal tests. Test inputs supply synthetic field words and public table providers.

Clean replay `3eb95092f77d` passed both extraction digests, 145 axiom reports with the three standard axioms, and all three Rust tests. The guarded run took 230 seconds and peaked at 4.33 GiB sampled RSS.
