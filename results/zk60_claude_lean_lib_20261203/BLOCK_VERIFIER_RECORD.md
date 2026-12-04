
# D102 step 5: the block-verifier component on `Schedule` (design approved 2026-12-04)

## Sub-step 5.1: the root header as data, and the readers generic in it

- **`Lib/BlockVerifier.lean`** (new): `RootHdr` (the operations before and after the three LogUp squeezes for any core,
  their label skeletons, the three root absorbs at the skeletons' positions of `labA`, `labM`, `labH`); the five
  numbers every `hdrLen + <literal>` reader uses are COMPUTED (`posA`, `posM`, `posH` by `Lib/Schedule`'s `posL` on the
  skeleton, `preLen`, `len`); `ops_A`, `ops_M`, `ops_H` and the order facts. `w16HdrN` / `w16Hdr P` (W16R2: positions
  `0, 3, 7`, length `10`, `w16Hdr_pos` by evaluation); `BlockVerifier.nonVacuity` (a concrete core, the three roots
  read at the computed positions).
- **`ExecBlockFS.lean`**: `tRootR`, `tSeenR`, `blockSlotR`, `blockSchedR`, `blockLenR`, generic in the header; the
  generic proofs `tRootR_trace`, `tSeenR_trace` (W16R2's proofs with the offsets read from the header),
  `slotsLen_blockSchedR`; equations `tRoot_eq`, `tSeen_eq`, `rootOps_eq`, `rootOpsA_eq`, `blockSlot_eq`,
  `blockSched_eq`, `blockLen_eq` (old = generic at `w16Hdr P`); `tRoot_trace` and `tSeen_trace` keep their statements
  and are now one-line corollaries.
- **`ExtractW16Slots.lean`**: `rootsAtR`, `absAt_opTrace`, `rootsAtR_trace`, `rootsAtR_append`; `rootsAt_eq`;
  `rootsAt_trace`, `rootsAt_append` are corollaries.
- **`JBlockFS.lean`**: `jRootHdr sA sH` (J: positions `0, 6, 10`, length `16`, `jRootHdr_pos`); `jRootOps_eq`,
  `tRootJ_eq`, `tSeenJ_eq`, `rootsAtJ_eq`; `tRootJ_trace`, `tSeenJ_trace`, `rootsAtJ_trace`, `rootsAtJ_append` (their
  restated proofs, carried over from W16R2) are now one-line corollaries of the generic theorems at J's header.
- Gates: `cargo zk lean` (v4, `gate.sh s51b`; the first run `s51` was stopped by Astra's 08:44:26Z NOTICE) PASS:
  source 830 modules; build `6d5dc5a88032` (the full rebuild ran in `s51`'s build step `fdcc8f3cd924`, 769 s);
  NONVACUITY OK `840baea5f8bd` (18 owned, typed witnesses); AXIOMS OK `41f747a5aa65` (585 modules, 24,352
  declarations, only the three allowed); J4 `19771b389fa3`, J5 `c96f5bc93810`. Production roots (guarded check
  `81432864485a`): HonestShieldU1ZKProgInst, HonestShieldU1Top, RunStgShieldU1Run, BlockW16U1Done, HonestShieldHooksComp,
  JRunInst, AssembleClassify build and use only the three allowed axioms (7 modules, 355 declarations). Name scan:
  221 declarations in the four changed files, 0 duplicates.

## Sub-steps 5.2 to 5.5: the slot, terminal, define and LogUp theorems generic in the root header

Every old definition is unchanged and has an equation lemma `old = generic` at `w16Hdr P` (W16R2) or `jRootHdr sA sH`
(J); every old theorem keeps its exact statement and is a corollary of the generic one. The generic theorems take one
new premise, `hRL : ∀ c, ∀ op ∈ R.ops c, op.len ≤ L` (the header's operations fit the hash inputs; `rootOps_len`,
`jRootOps_len` discharge it). J's corollaries with a `JOut` prover use the projected prover
`A₀ = A.bind (fun out => .ret (out.1.1, out.2))` (same queries, same log: `OC.run_bind`, `OC.runLog_bind`).

- **`Lib/BlockVerifier.lean`**: `RootHdr` and every 5.1 declaration are byte-identical (ruling of 10:41:51Z: the
  merged `RootHdr` is the public interface). New: the predicate `RootHdr.Spaced R := R.posA + 1 < R.preLen ∧
  R.posH + 1 < R.len` (LogUp's window and the draws' windows lie strictly past the root entries the logs are cut at)
  and `w16Hdr_spaced` (by `decide`); `jRootHdr_spaced` (by `decide`) is in `JBlockFS`. Only
  `block_defines_fs_knowledgeR`, `block_defines_fs_knowledge_posR` and `block_logup_fs_knowledgeR` take
  `(hR : R.Spaced)`; a header such as `pre = [M, A]`, `post = [H]` meets `RootHdr` but not `Spaced`.
- **5.2** `ExecBlockFS`: `blockOpsR`, `slotPre_blockOpsR`, `blockSlotsR` (the executable loop after any header),
  `BlockWinR`, `blockWinR_slotsWin`, `block_sumchecks_fs_soundR` (bound with `blockLenR R.len`); equations
  `blockOps_eqR`, `blockSlots_eqR`, `blockWin_eqR`. `ExtractW16Slots`: `blockSlotXR`, `blockSchedXR`,
  `slotsLenX_blockSchedXR`, `blockWinXR_slotsWin`, `block_sumchecks_fs_knowledgeR` (window `hdrLen + posH + 1`);
  `blockSlotX_eqR`, `blockSchedX_eqR`. `CountW16Slots`: `slotsND_blockSchedXR`, `block_sumchecks_fs_knowledge_posR`.
  `JBlockFS`: `blockSlotsJ_eqR`, `jBlockOps_eqR`, `blockLenR_jRootHdr` (`blockLenR 16 … h = blockLen … (h + 6)`),
  `blockWinJ_eqR`, `jBlockSlotX_eqR`, `jBlockSchedX_eqR`; `blockWinXJ_slotsWin` and `jblock_sumchecks_fs_knowledge_pos`
  are corollaries (J's 140-line proof copy removed).
- **5.3** `ExtractW16Terminal`: `blockSlotsR_terminal`. `ExtractW16Block`: `SlotsAccR`, `slotsAcc_eqR`,
  `blockSlotsR_fin_canon`, `BlockWinTR`, `blockWinT_eqR`, `blockWinTR_blockWinR`, `block_terminal_knowledgeR`.
  `CountW16Slots`: `block_terminal_knowledge_posR`. `JBlockFS`: `slotsAccJ_eqR`, `blockWinTJ_eqR`;
  `blockSlotsJ_fin_canon`, `blockSlotsJ_terminal`, `blockWinTJ_blockWinJ`, `jblock_terminal_knowledge_pos` are
  corollaries. (`blockSlotsR` itself landed in 5.2, where `BlockWinR` needs it.)
- **5.4** `RelW16Define`: `defPosR`, `defLenR`, `allOpsR`, `def_windowR`, `tHistDR`, `tHistDR_trace`, `defSqR`,
  `defSqR_rbr`, `DefWinR`, `defWinR_event`, `defSqR_stab`, `block_defines_fs_knowledgeR` and their equations.
  `RelW16Pos`: `sqND_defSqR`, `block_defines_fs_knowledge_posR`. `LookupW16FS`: `lkSqR` (window `hdrLen + preLen`,
  `A` read at `hdrLen + posA`), `lkSqR_rbr`, `lkOpsR`, `absAt_rootsAR`, `LkWinR`, `lkSqR_stab`, `lkWinR_event`,
  `block_logup_fs_knowledgeR` and equations. `JBlockRel`: `jAllOps_eqR`, `defPosR_jRootHdr`, `defLenR_jRootHdr`,
  `tHistDJ_eqR`, `defSqJ_eqR`, `defWinJ_eqR`, `lkSqJ_eqR`, `lkOpsJ_eqR`, `lkWinJ_eqR`; corollaries: `jDef_window`,
  `tHistDJ_trace`, `defSqJ_rbr`, `defWinJ_event`, `defSqJ_stab`, `jblock_defines_fs_knowledge_pos`, `lkSqJ_rbr`,
  `absAt_jRootsA`, `lkSqJ_stab`, `lkWinJ_event`. Covers and bounds that only read the slot run are unchanged.
- **Non-vacuity and fixtures** (`JBlockRel`, section `NonVacuityR`):
  - `blockVerifierR_nonVacuity`: at both headers the `hRL` premise holds (L = 81), `blockSlotsR` accepts the honest
    run of `core0`, and `rootsAtR` reads the core's roots off the honest trace. It exercises only the empty slot
    list (Astra's review note, 10:32:35Z), hence the two fixtures below.
  - `jHdr_oneSlot_fs_lt_one`: `block_sumchecks_fs_knowledge_posR` APPLIED at `jRootHdr` to `oneSlotP` (one slot,
    one round, degree 1: a non-empty slot list), any prover of `q ≤ 2^64` queries, any slot polynomials: the
    probability of the generic bad event `BlockWinR` is at most `(q + 1)/p²·(1 + p/2^128)² + collBound (q + 22) +
    collBound (q + 23) ≤ 2^-61 < 1`. It is stated for any field `K` meeting the theorem's premises (`U² = 7`, degree
    2 over Goldilocks); no concrete such field is constructed in the tree.
  - `slotModelWin`, `slotModel_event`, `slotModel_probability`, `slotModel_nontrivial`: a small independent model of
    the event the generic theorem charges per round (`blockND`'s `n·d/|K|`): one slot, one round, degree 1 over
    `ZMod 5`, a false claimed sum (`g 0 + g 1 = 1`, true sum `0`); the bad event (round and terminal checks pass) has
    the member `ρ = 0` and exact probability `1/5 = d/|K|`, `0 < 1/5 < 1`. What it does not cover: the hash, the
    transcript encoding and the `Fp2` arithmetic of `blockSlotsR`; a member of `BlockWinR` itself would need a
    concrete oracle and kernel evaluation of the executable verifier on Goldilocks data, which is not attempted.
  - `jHdr_rung_bound_lt_one`: the bound at J's header for the rung shape, evaluated, `≤ 2^-61 < 1`.
- **5.5 recount** of lines matching `hdrLen + <digit>` in the ten owned files, excluding the collision terms
  `… hdrLen + 1) Dig`: **148** at `391e093b1` (before 5.1), **98** now. Every remaining line is either a kept
  statement of an old theorem (unchanged by design), a W16R2- or J-specific definition kept for its equation lemma
  (`defPos`, `blockSlot`, `rootsAt`, `lkSq`, ...), or one of J's LogUp and union statements below that still carry
  their own proofs. None is inside a generic declaration (they read `R.posA`, `R.posM`, `R.posH`, `R.preLen`, `R.len`).
- **Remaining** (not done here): `RelW16Pos.block_logup_fs_knowledge_pos` / `lk_of_logup_pos` and J's
  `jblock_logup_fs_knowledge_pos`, `lk_of_logupJ_pos`, `rel_of_definesJ_pos` keep their own (short) proofs over the
  now-generic pieces; a generic `block_logup_fs_knowledge_posR` and `rel_of_defines_posR` would make them corollaries.
  The `_goldilocks` / `_shape` variants stay W16R2-only (they have no J counterpart).
- Gates (5.2 to 5.4 together): `cargo zk lean` (`gate.sh s5gate3`) PASS: source 830 modules; build `8cb9ad04b027`;
  names 13 batches OK; NONVACUITY OK `20f7ed776e4b` (18 owned, typed witnesses); AXIOMS OK `3a2928b85b12` (585
  modules, 24,445 declarations, only the three allowed); J4 `deebb39657d0`, J5 `93b08e49774d`. Production roots
  (`check.sh s5prodax` on `prodax.lean`): 7 modules, 355 declarations, only the three allowed. Name scan: 104
  declarations added or rewritten in the diff since 5.1, plus `RootHdr.Spaced`, `w16Hdr_spaced`, `jRootHdr_spaced`:
  each declared once in the tree. (`s5gate1` passed on a tree edited during its build and is not counted; `s5gate2`
  failed on the first `Spaced` instance proof, fixed by `show … ; decide`.)
