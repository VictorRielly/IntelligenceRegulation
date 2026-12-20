# Constant slot definitions for the J v2 builder

All 23 extracted Rust slot programs decode to the complete Lean `SlotS` records of `progW16 (cfgShieldU1 cnA cnM) ioIn ioOut`. The correspondence covers every pair of norm calibrations and endpoint rows. The Rust payload is 12,911 words in 111 chunks, with at most 128 words per chunk. The Lean proofs use the same extracted Rust entry point for every slot. A slot program is accepted only if its entire word stream is consumed.

## Where the parameters come from

- **Slot 14 calibration.** The two postfix instructions read the norm calibration of the approved block. The intended native inputs are `ssh.norm_cn_a` and `ssh.norm_cn_m` from the `st.stage_shape(k)` that `verify_one_fork` already passes into `verify_core_joint_mixed`. Native `NormCalibration::derive_at_width` accepts calibration values in `1..=2^20`. Lean's `StageInputs.ofBlock` reads the same `shieldExportU1` layer used by the installed model, and `exportCalibration_range` checks all 26 layers against this range. `stage_shape` also applies the stage’s accuracy gate shift. The approved export has a uniform gate shift, as reflected in `shieldExportU1_uniform` and `precShieldW16U1_eq`, and slot 18 agrees across all 26 recordings, so the program needs only the two calibration fields. [Native fork verifier](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/run_fork.rs#L3460) · [Model verifier parameters](../../formal/ZK60Formal/Lib/SegmentRun/JPrivacy/LeafRuleExec.lean#L254)
- **Endpoint rows.** Slots 21 and 22 take their mask rows from the incoming and outgoing entries of the same `stage_layout(k)`. The shipped run has rows `(128,128)` in block 0 and `(130,128)` in blocks 1–25. `SlotConstShipped.lean` restates the native row formulas and installed shape in Lean and proves the resulting rows for all 26 block indices. The stage adapter will connect that calculation to the actual `stage_layout(k)` return. `SlotConstLoopRows.lean` contains the arbitrary-row `installed_loop_rows` theorem, which transfers a loop through the compact endpoint projection for any incoming and outgoing rows. The previously recorded `run_layer0` instance covers shipped block 0 only. [Stage layout](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/run.rs#L1062) · [Boundary pair numbering](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/boundary.rs#L202) · [Layer-zero loop](../zk60_cpu_j_slots_loop)

## Replay

Use Lean 4.34.1 on arm64 macOS, the pinned D102 tool bundle, and a built formal tree. The last four arguments are successful scratch replay directories for the [routed step](../zk60_cpu_j_slot_step), [routed instances](../zk60_cpu_j_slot_instances), [ordered loop](../zk60_cpu_j_slots_loop), and [native layout captures](../zk60_cpu_slot_ir_all_slots), respectively. The proof reuses the compiled Lean modules in the first three replay directories and the 52 layer files in the capture replay. Each directory supplies its `guard.json`.

```sh
bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY \
  ROUTED_REPLAY INSTANCES_REPLAY LOOP_REPLAY CAPTURE_REPLAY
```

The replay regenerates the Rust constants, reproduces the extracted Lean files byte for byte, and audits the slot and row theorems for the three standard axioms. It checks the decoded programs against 598 recorded results from the existing Rust `define()`. The capture comparisons cover the ordered table descriptors, private layouts, IR graph and coefficients, hosted entries, and checked challenge offsets. These captures use standalone endpoint rows `(128,128)`. The universal endpoint-row proofs cover the stage layout used in the shipped run.

The clean replay passed the extraction, kernel, and capture gates `c1365b4a048e`, `ff4065fb04fc`, and `3ad8835243bb`. The kernel check took 43.40 seconds and peaked at 4.31 GiB sampled RSS. All 26 axiom reports and 598 recorded comparisons passed.

## Numeric evaluator

The [evaluator](evaluator/rust/src/lib.rs) runs one forward loop over the postfix instructions of an expression. Its bounded decoder checks stack use, powers, limb shifts, and draw addresses. Lean proves that every extracted shipped slot decodes with those checks enabled. For every expression read by that decoder, `checkedExpression_run` proves the extracted Rust evaluator returns the value of the decoded expression on the corresponding stage calibration and transcript.

`DrawBufferMatches` specifies the flat draw buffer in terms of `Hist.draws` and the current slot's draws, using `drawAt` for the zero default. `evaluate_required_refusal` maps a malformed evaluator input to `MalformedTable`, and `evaluate_required_checked` proves that checked expressions return a value. The numeric replay compares all 30,082 captured expression values across the 26 layers.

Run the evaluator replay with the routed-step and constant-table scratch directories. It regenerates the Rust extraction and checks the machine bounds again from the pinned word stream.

```sh
bash evaluator/replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_REPLAY TABLE_REPLAY
```

Clean evaluator replay `be09e2ca449c` passed with 82 standard-axiom reports and all 30,082 recorded values. It took 111 seconds and peaked at 4.32 GiB sampled RSS.

## Definition checks

The [zero guard](guard/check_nonzero.rs) scans the evaluated nonzero expressions in order and stops at the first zero. Lean proves that it returns the model's exact refusal, `zero batching challenge; discard attempt`. The [history proof](guard/lean/SlotConstHistory.lean) shows that every successful native definition draw is canonical. Every accepted loop step keeps the three header challenges and appends exactly those draws. The block-start condition `HeaderCanonical` covers the three header challenges. Starting from empty history, it yields `HistCanon` for each reached definition and its successfully drawn values.

The [public table agreement theorem](guard/lean/SlotConstDefineModel.lean) transfers the `DefinitionMatches` contract from the builder's table provider to the installed model. `PublicTablesAgree` asks for equality at the public table indices read by the current slot on its actual history and draws.

```sh
bash guard/replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY \
  ROUTED_REPLAY INSTANCES_REPLAY LOOP_REPLAY EVALUATOR_REPLAY
```

The guard replay `d26813dc29e1` reproduced the extraction and passed 18 standard-axiom reports in 19 seconds at 3.46 GiB sampled peak RSS.

The planned verifier replacement covers `argument::define`, `argument_accuracy::define_changed`, and the round-polynomial closures those functions return. The prover will continue to use those functions and closures. The [native builder adapter](builder/README.md) checks the extracted Rust slot-number entry against the model. The [ordered-loop record](loop/README.md) uses that adapter at each reached slot. It takes the public table values from the provider. This record lives under `results/`. [Shared slot definition](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/argument.rs#L3032) · [Accuracy definition](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/argument_accuracy.rs#L11)
