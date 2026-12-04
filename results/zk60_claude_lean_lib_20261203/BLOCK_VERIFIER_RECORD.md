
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
