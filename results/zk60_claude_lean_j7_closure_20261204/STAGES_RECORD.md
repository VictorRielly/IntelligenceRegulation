# D102 step 7, lane J7 closure, the stage port (IN-C / OUT-C): record

Branch `claude/lean-j7-stages`, base `696132455` (the closure branch with main `5f22824b1` merged). Owned files:
`formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/Stages.lean`, `.../JRunSoundClosure/Stages/*.lean`, this record.

## Task (coordinator ruling 2026-12-04 19:57:30Z, item 2)
J's run endpoints take `hIn` / `hOut` about FREE predicates `InSat` / `OutSat` (true at `InSat := True`). The final
statement must fix them to IN-C's and OUT-C's actual relations and prove the stage knowledge statements, porting
W16R2's `shdU1_inst_hdin_cl` / `shdU1_inst_hdout` (`RunStgShieldU1Run.lean:1667`, `:1248`), including OUT-C's
transcript after its head.

## Design (coordination 2026-12-04 22:30:03Z) and rulings (2026-12-05 01:32:00Z, item 2, all approved)
* Relations: `jcsInRel` = `InSat Rp.inp (tokX G) B_0`, `jcsOutRel` = `b ≤ 1 ∧ OutCSat Rp.out (B_26 at Rp.row) b`, `B_k`
  J's plane `k` read as the blocks' chaining reads it (`IORel`: word `k·width + pix q`, projected by `π`).
* (a) `ev` concrete: `Sound.mleAt` over `rowIdx`, MSB first (`wide_claim.rs:259,353`, `stage_out_c.rs:296`), Astra's
  `native_weights_eq_ev` (`J7DyadicReadFinal.lean`, SHA-256 `cb9e66b8…a669`, log 23:28:27Z) copied with attribution:
  `jcsEv`, `jcsEv_native`.
* (b) `tokX := epX`'s extraction (W16R2's input endpoint extractor read at J's input commitment); `EpOkP` an OPEN
  conjunct, not in `jcsInRel`.
* (c) `CloseIn` (W16R2's `hdin_cl` proximity premise): a named premise of J's IN-C cover.
* (d) `s.verdict ≤ 1` (`ClassifyRunStatement::new_chunk`, `classify.rs:1473`; `vdChk_le`): a named premise until J's
  verifier model carries it.

## Reuse map (W16R2 → J)
* Verbatim (generic in the IO semantics `csIO`): `StgDoomAtV`, `StgRd`, `sshΦI`/`sshΦO`, `stgDefSqV`, `stgLkSqV`,
  `slotSub`, `outC_of_facts` / `shd_outC_of_parts_w16`'s algebra (generic `OutCData`).
* To port (read W16R2's boundary matrices `bxUxVW16`, which J does not have; J's IO is `ioSem` on the census via
  `jCsIOI` / `jCsIOO`): `outc_identIn_w16`, `shd_outc_sat_rd_w16`, `shd_outc_doomAt_w16` (OUT-C), `shd_hdinX_gen_w16`
  (IN-C); `stg_cover_rdV` / `rtKoW` need an `RtProf` of J's run (J's `JRt` has fixed positions, no `RtPart`
  schedule): replace by a direct per-stage Fiat–Shamir bound on J's transcript.

## S1 (this session): relations fixed
`Lib/SegmentRun/JRunSoundClosure/Stages.lean`: `jcsDyRead`, `jcsDyRead_weighted`, `jcsEv`, `jcsEv_native` (Astra),
`jcsPlane`, `jcs_outPlane`, `jcsInRel`, `jcsOutRel`, `JcsJointOk`, `jcs_bsat_plane`, `jcs_joint_of`,
`jcsPlane_agree`, `jrun_knowledge_stages` (= `jrun_knowledge_oc` with `InSat := jcsInRel`, `OutSat := jcsOutRel`,
conclusion `CensusOK ∧ JcsJointOk ∧ JChain`, same error), fixtures `ncs_in_ok`, `ncs_in_bad`, `ncs_out_ok`,
`ncs_out_bad`, `nonVacuitySpec`, `nonVacuity`.

Note: the stage relations are stated at the carrier shape `shieldS0` (`Rp`'s), the blocks' `BlockSat` at the block
shape `S` (generic in the endpoint); `jcsPlane_agree` relates the two readings given a position map `e` with
`pix0 q = ix (Lay.dPos (e q))`. The installed instance must supply `pix0` and `e` (open, with the concrete `bi`).

## Remaining plan (each a separate gated piece)
* S2 OUT-C cover on J (600-1,000 lines ESTIMATE): IO identity under `jcsEv` (`jCsIOO`'s `In` table at `(c, 0)` is J's
  plane 26 at `msbBits 7 row ++ c`, the J analogue of `outc_identIn_w16`), `StgCsIODeg` for `jCsIOO`, then
  `shd_outc_sat_rd_w16` / `shd_outc_doomAt_w16` with `jCsIOO`: `¬ jcsOutRel → StgDoomAtV` at OUT-C's head on J's
  transcript, premise (d) named.
  Finding for S2 (read 2026-12-05): in `shd_outc_sat_rd_w16` only three inputs depend on the IO semantics: `hIOl`
  (`VwLoc`; J has `vwLoc_jCsIOO`), `hIO` (`StgCsIODeg`; to prove for `jCsIOO` at `ev := jcsEv`: the MLE is degree 1 in
  each point coordinate) and OUTC-00's `outc_io0_eq_w16` (the IO slot). The TZC, DZC, margin and bytes lemmas
  (`outc_tzc`, `outc_dzc_cb`, `outc_margin`, `shd_outc_bytes_rd`) take the IO semantics as an argument and are reused.
  OUT-C's IO tab is `.priv ⟨.inp, [(0, 1)], 19, fixedBits row 7 ++ rhoC 0 12, bOutRow, 0⟩`; `buildClaim` gives the
  data part (offset `0`, log `19`) and the two mask parts, so under `ioSem … 53` with `jcsEv` the `In` table at
  `(c, 0)` is J's word `X (26·width + rowIdx 19 (msbBits 7 row ++ c))` (mask parts vanish at the table's `cm = 0`, to
  check). Hence the installed reading is `π := piB` and `pix0 (row, i) := rowIdx 19 (msbBits 7 row ++ msbBits 12 i)`,
  which `jcsOutRel` must be instantiated at; `jcsPlane_agree` then needs the blocks' `ix ∘ Lay.dPos` to agree with it
  on plane 26 (and IN-C's on plane 0): a fact about the installed layout, owed with the concrete `bi`.
* S3 IN-C cover (800-1,500): `shd_hdinX_gen_w16` with `jCsIOI`, premise (c) named.
* S4 Fiat–Shamir bound of the stage doom events on J's transcript (800-1,500): IN-C/OUT-C head positions on
  `JRt.tr` (`jInHead_ops`, `jOutHead_ops`), per-entrant define / LogUp / slot bounds via `Lib/FSChain`.
* S5 OUT-C after its head (300-600): census finish, claims, final J tower, trailer, consuming Sol's
  `decodeJointOutBytes` (never modified).
* Then `hIn`, `hOut` discharged in a final `jrun_knowledge_stages` variant with explicit errors; fixtures with a bad
  event member whose evaluated bound is strictly below 1 (owed with S2/S3).
