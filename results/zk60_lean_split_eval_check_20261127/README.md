# The eq table's order, and how a public table is evaluated: Lean model against the Rust verifier

2026-11-27, by Claude (co-coordinator). A reading, with a script that asserts every cited line and re-computes the
loops in plain integers. Nothing was proved and nothing of the prover was run.

## What was asked

Two comparisons left open after the five readings of 27 November:

- does Lean's `eqTableMsb` list its entries in the same order as Rust's `eq_table_msb`?
- row B21 of the fourth reading (`results/zk60_claude_review_20261116/W16R2_LAYOUT_CONSUME_READ_20261127.md`, line
  188), the value of a public table, which that reading left NOT DETERMINED with the note "A26 path not read".

## What was found

1. **The order is the same.** The Lean definition follows the Rust loop line for line (`ExecMle.lean:399-412`,
   `zkp-core/src/mle.rs:17-58`), and Lean proves the order: entry `idx` is the eq polynomial with variable `j` at bit
   `n - 1 - j` of `idx` (`toK_eqTableMsb`, `ExecMle.lean:563`).
2. **Row B21: the model follows the branch the code takes only with a switch off.** For a public table of a block's
   slot, the Lean model of the verifier arm takes the sum against the full eq table (`evalMleExt`,
   `ExecBlockVerify.lean:251`). The Rust verifier arm takes that form only when the switch `HL_A26_MLE` is set to
   `0`. By default (since a commit of 2026-11-07; the Lean file is of 2026-11-06) it takes a split form: two half eq
   tables, one product an entry (`argument.rs:2262-2268`, `mle.rs:99-116`). The fourth reading named the split path
   as taken "when A26 is on"; it is the default. The switch is named nowhere else in the app, the prover source in
   use or the scripts, so a verifier started by them takes the default.
3. **The two forms give the same value.** The eq weight of an index is the product of the weights of its two halves,
   so the split sum is the full sum; Rust field words are reduced, so equal field elements are equal words. A Rust
   test compares the two at nine sizes and three kinds of table (`mle.rs:440-449`). The script here compares a
   transliteration at thirteen sizes. Neither is a proof, and no Lean file names the split form.
4. **Not affected:** the stage slots outside the blocks use the full form in the code (`token_io.rs:1106`) and in
   Lean (`StageCheckDefs.lean:156`).

## What it means

The Lean statements about a block's verifier describe the verifier with the switch off. For the default path one link
(split sum = full sum) rests on a test and a short argument instead of Lean. It is a gap in the correspondence between
the model and the code, of the same kind as the items the status page lists under "Limits"; it is not a known weakness
of the system. Closing it takes one Lean lemma and a verifier model that follows the default branch.

## Not read

- The second switch of the same change, `HL_A26_PCS_SPARSE` in the opening check (`zkp-core/src/pcs.rs:1175`), against
  Lean's opening model.
- The other environment switches read in `argument.rs`, one by one, against the model.
- What environment a verifier process inherits on a given machine.

## Files

- `check_split_eval.py`: 25 checks. Run from anywhere: `python3 -I check_split_eval.py`.
- `check_split_eval.out.txt`: its output on 2026-11-27.

## Update, 2026-11-28: the lemma is in the tree

`formal/ZK60Formal/ExecMleSplit.lean` (new; one import line added to the root file) holds a list model of `SplitEq`
and three theorems. `splitEq_evalExt`: for a canonical `r` of any length and any `v`, the split evaluation equals
`evalMleExt v r` as `Option Fp2`, refusals included. `Block.tabValSplit_mapError` and
`Block.tabValsSplit_mapError`: twins of `tabVal` and `tabVals` on the split form agree with the originals once the
refusal text is mapped away. Axioms as printed: propext, Classical.choice, Quot.sound. The whole tree builds with the
file (4047 jobs). An independent reading is in `results/zk60_claude_review_20261116/SPLIT_EVAL_READ_20261128.md`
(six verdicts, all "stands", two with a limit).

Still open, the second half of "a verifier model that follows the default branch": `slotStep`
(`ExecBlockVerify.lean:327-354`) still calls `tabVals`; there is no twin of `slotStep`, and the theorems' one
hypothesis (the words of rho canonical) is not stated at `slotStep`. The tree sum of the parallel reduce is argued in
a comment, as it is for `eval_mle_ext`, not proved.

## Update 2, 2026-11-28: carried up to the slot, the slot loop and the block's slots

`formal/ZK60Formal/ExecBlockVerifySplit.lean` (new; one more import line in the root file): `scVerify_canon` (whenever
the sumcheck verifier accepts, every returned challenge word is canonical; no side condition, any degree), twins
`slotStepSplit`, `slotsLoopSplit`, `blockSlotsSplit` that differ from the originals only in calling the split form,
and three theorems that each twin equals its original once the refusal text is mapped away; no hypothesis. Axioms as
printed: within propext, Classical.choice, Quot.sound. Independent reading:
`results/zk60_claude_review_20261116/SLOT_TWIN_READ_20261128.md` (six verdicts, all "stands", three with a limit; its
one defect finding, a helper name that clashed with an existing lemma, is fixed in the merged file).

Still open: `blockVerify` and everything above it call the originals (the step is the same pattern, not written);
about 63 theorems in the tree are stated about the originals by name; the stage-level verifier and the record
checkers use the full form; that the differing refusal cannot be reached inside `slotStep` is argued, not proved.

## Update 3, 2026-11-28: carried up to the block, the fork and the stage's slot loop

`formal/ZK60Formal/ExecBlockVerifySplitTop.lean` (new; one more import line in the root file): twins
`blockVerifySplit`, `forkVerifySplit` and `stSlotsLoopSplit` of `blockVerify`, `forkVerify` (`ExecBlockVerify.lean`)
and `stSlotsLoop` (`StageVerifyExecLay.lean`), each differing from its original in the one call (for the loop, also
its recursive call); three theorems that each twin equals its original once the refusal text is mapped away, with no
hypothesis; and for each pair the acceptance form (`blockVerifySplit_ok_iff`, `forkVerifySplit_ok_iff`,
`stSlotsLoopSplit_ok_iff`: the twin accepts with a result exactly when the original accepts with it). Axioms as
printed: within propext, Classical.choice, Quot.sound. The file was written by an agent and read whole by the
co-coordinator, who did not write it; a mechanical comparison of each twin with its original shows only the name line
and the changed call. There is no separate reading report for this file.

Still open, by the writer's reading of the callers (not re-read): the block profile `d12aBlockProf`
(`ProtocolClassifyR13.lean`) sets its verifier field to `blockVerify`, so a whole-run statement on the split form
needs a twin profile and a run-level congruence; the two stage verifiers (`StageVerifyExec.lean`) reach the slots
through `IncV.slots` and `StageFS.stageSlots`, which have no twins; `BlockAcc` (`OpenKnowBlock.lean`) is a statement
about acceptance and is carried by the acceptance form as it stands. Inside `slotStep`, that the differing refusal
cannot be reached is still argued, not proved.

## Update 4, 2026-11-29: carried up to a whole classifier run of the installed profile

`formal/ZK60Formal/ExecRunSplit.lean` (new; one import line at the end of the root file): twins of the block profile
(`d12aBlockProfSplit`), of the stage functions (`StageFS.stageSlotsSplit`, `IncV.slotsSplit`, `IncV.verifySplit`,
`OutcV.verifySplit`, `incStageVSplit`, `outcStageVSplit`, `classifyRunVSplit`) and of the installed profile's block
profile and run verifier (`shdU1_blockProfSplit`, `shdU1_runVSplit`); general congruence lemmas for segments and runs;
`shdU1_runVSplit_ok_iff`: the twin run verifier accepts exactly when `shdU1_runV` does, with no hypothesis; a twin
protocol `classifyProtocolUExecPSplit`, proved equal to the original protocol, and
`sshU1_productionReadyL_epP_openShellSplit`, the installed profile's top theorem for the twin protocol from the same
premises. Axioms within propext, Classical.choice, Quot.sound. Independent reading:
`results/zk60_claude_review_20261116/RUN_SPLIT_READ_20261129.md` (six verdicts: three "stands", three "stands with a
limit"; its first version had read an older copy of the prover and was corrected by its author once the coordinator
gave the path of the one the project builds).

Limits, from the reading: the transferred theorem's premises (the honest prover's completeness per segment, the
cover, the zero-knowledge bound) still name the original run verifier, and the transfer works by the equation of the
two protocols; no theorem states that `shdU1_runVSplit` is the verifier inside the twin protocol (the two are equal by
unfolding); nothing shows that an accepting run exists; the file twins the table evaluation only. For the earlier
profile the generic lemmas (`classifyRunVSplit_ok_iff`, `d12aBlockProfSplit_segAgree`) apply, but no theorem is stated
at its instance.
