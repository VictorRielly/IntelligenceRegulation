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

## S2 work order (for the next session; start here)
1. `jcs_identIn` (J's `outc_identIn_w16`): `stgTabK … (stgCsv … (jCsIOO U jcsEv xJ pos) w) 12 1 (bits of c) (.priv ⟨.inp,
   [(0, 1)], 19, fixedBits r 7 ++ rhoC 0 12, mr, 0⟩) = X(26·width + 4096·r + msbIndex 12 c)` (as a `K` value of `jXv`),
   via `buildClaim`'s parts (data part offset `0`, log `19`; the two mask parts at the census pair, coefficient `cm`
   = the table's mask coefficient: check that `stgTabK` evaluates them to zero, else they appear and must be
   carried), `jcsEv` = `mleAt` over `rowIdx` (`jcsDyRead`), `jcs_outc_row`, `ZK60.Sound.mleAt_bit` on Boolean points.
2. `jcs_ioDeg` : `StgCsIODeg U hbij eLog (OutcPrivIO Vo.pub) (jCsIOO U jcsEv xJ pos)`: the claim value is affine in
   each word of `x` (the point enters `jcsEv` multilinearly; the mask coefficients are degree 1 in the `e` tail;
   compare `stgCsIODeg_of_claimSem`, `RunStgShieldToK.lean:1360`).
3. `jcs_outc_io0_eq`: copy `outc_io0_eq_w16` (`RunStgShieldU1OutAlg.lean:196`) with `jCsIOO` in place of
   `stgCsIOm … bxUxVW16`, ending in `pl 0 c = bout c` with `bout c := piB (X(26·width + 4096·row + msbIndex 12 c))`.
4. `jcs_outc_sat_rd` / `jcs_outc_doomAt`: copy `shd_outc_sat_rd_w16` / `shd_outc_doomAt_w16` (`:276`, `:361`) with
   `hIOl := vwLoc_jCsIOO`, `hIO := jcs_ioDeg`, OUTC-00 from step 3; the TZC/DZC/margin/bytes lemmas are reused
   unchanged (they take the IO semantics as an argument). Conclusion: `¬ jcsOutRel … (pix0 := jcsPix0, π := piB)`
   gives `StgDoomAtV` at OUT-C's head position on J's transcript; premise (d) `s.verdict ≤ 1` named.
5. Fixture: an OUT-C reading with a doomed entrant whose define-draw bound (`sshDgO k / |K|`) evaluates below 1.

## S1 gate
`afdc5c183` (Stages.lean + this record) and `2e4306851` (root import line only). Gate j7s-g1 on `2e4306851`
(`cargo zk lean`, advisory skipped): PASSED, NONVACUITY OK 48 owned typed witnesses, AXIOMS OK 779 modules / 33,506
declarations (only propext, Classical.choice, Quot.sound); output SHA-256
c62af07edb68b99be1977cd2f18e834eab6ceb5b5131688414359606b2b89d21. Name scan: every new declaration occurs once.

## S2 (session 2, 2026-12-05): OUT-C's cover on J, DONE
`Lib/SegmentRun/JRunSoundClosure/Stages/OutC.lean` (namespace `...Stages.OutC`, 644 lines), commit `83f44e698`, root
import only `fd7598ecf`:
* `jcso_ioo_val` / `jcso_ioo_multi`: `jCsIOO`'s value on a private `.inp` table's claim at the stage's words
  (`(c·sel)·mleAt(plane 26 at the claim point) + cmK·(mask pair of site 53)`; `0` for more than one slice).
* `jcso_ioDeg`: `StgCsIODeg U hbij eLog pOk (jCsIOO U jcsEv xJ pos)` for every `pOk` (step 2 of the work order).
* `jcso_identIn` (step 1): OUTC-00's `In` table at `(c, 0)` is `jXv … (blocks·width + (r·4096 + msbIndex 12 c))`; the
  mask parts vanish at `(c, 0)` (`cmK_cptS`), `sel = 1` (`selK_cptS`).
* `jcso_io0_val`, `jcso_io0_eq` (step 3), `jcsoData` (W16R2's data with `bout` J's plane 26 via `jXv`),
  `jcso_outC_of_parts`, `jcso_sat_rd`, `jcso_doomAt` (step 4): W16R2's TZC/DZC/margin/zero/bytes lemmas reused
  unchanged. New premise vs W16R2: `hpos : pos < hdrLen + 9` (J's root before OUT-C's header end, for `vwLoc_jCsIOO`)
  and `hrow : verdictRow < 128`; dropped: W16R2's `hIO` (now proved), `rX ipos XO`.
* `jcso_tie`, `jcso_doom_of_not_rel`: at `π := piB`, `pix0 := jcsPix0`, with premise (d) `b ≤ 1` named, OUT-C's public
  data matching `Rp.out`/`Rp.row`, and `hX : jXv xJ pos (view) = X G`, `¬ jcsOutRel … → StgDoomAtV …` at `τ`.
* Non-vacuity: `jcso_out_bad` (relation refuses at the installed shape/reading), `jcso_bound_lt_one`
  (`23·sshDgO 5/|K| < 1`, slot 5's define draws).

## S3a (session 2): IN-C's IO semantics on J
`Stages/InC.lean` (namespace `...Stages.InC`): `jcsi_ioSem_val`/`_multi`/`_deg` (any census site), `jcsi_ioDeg`
(`StgCsIODeg` for `jCsIOI`, with `hepX : epX v = claimSem U Rr lcI QI (XI v)` — ruling (b)'s extraction as an equation
— and `hpOk` the endpoint row-log fit), `jcsi_bin_row` (J's `B_in` reading at IN-C's table
`rhoC 5 12 ++ fixedC rEmb` at `(b, 0)` = `mleAt` of plane 0's channel row `t` at `rEmb`), `jcsi_in_bad`,
`jcsi_bound_lt_one` (`80·451/|K| < 1`, `ssh_inc_dg_count`).

## S3 remaining work order (start here next session)
W16R2's IN-C file `RunStgShieldU1InAlg.lean` (1,351 lines) is parametrized by its `B_in` reader `stgPlB … 14 15 280
8052 38 iB 0 19` / `bxUxVW16 … 38 iB` in ~25 places; J's `B_in` is `ioSem` on plane 0 (`jcsi_bin_row`). Port, in a new
file `Stages/InCSat.lean`, in this order (each twin keeps W16R2's proof, swapping the reader):
1. `jcsiData` (W16R2's `shdIncDataW16` with `X t c := piB (jXv xJ pos v (t·4096 + msbIndex 12 c))`), `jcsiDataK`
   (the `K`-valued twin, `X := jXv …` directly), `jcsi_ΛI`, their `_proj_*`/`_tok`/`_X`/`_m`/`_qTup`/`_tTup` lemmas,
   `inLogUp`/`stgLkIn` iffs, `shdLuInAt_of_K` (lines 44-260): the `B_in` reader enters only through `X`.
2. `jcsiLay`, `_bosTmpl`, `jcsi_inSat_of_goodK` (264-410).
3. `jcsiQzcR_vals`, `jcsiTzcR_vals` (411-680): replace the `B_in` branch (lines 495-556) by `jcsi_bin_row`; `hcsO`
   becomes `csIO := jCsIOI U jcsEv xJ pos epX` (no `claimSem` on `.out`).
4. `jcsi_hLI_*`, `jcsi_inc_qt*` (680-1010), with `hIOl := vwLoc_jCsIOI` (needs `hpos`, `VwLoc` of `epX`) and
   `ssh_hIO1m` replaced by `jcsi_ioDeg`.
5. `jcsi_bosTmpl_of_rd` … `jcsi_inSat_rd`, `jcsi_hdinX_gen` (1013-1351) with `CloseIn` (premise (c)) as at
   `shdU1_inst_hdin_cl` (`RunStgShieldU1Run.lean:1667`), then the bridge `¬ jcsInRel … (pix0 := jcsPix0, π := piB,
   tokX := epX's token reading) → StgDoomAtV` as in S2.
Sol's J8 IN-C transport and endpoint transcript cuts (`InWire`, `Bookends`, `sol/lean-j8` at `c19401ecf`, Astra PASS
01:54:42Z) are needed for S3's endpoint reading and S5: merge the main line once Neon has merged them; never copy them.
ESTIMATE for steps 1-5: 900-1,300 lines (mostly W16R2 proofs with the reader swapped).

## Gates (session 2)
* j7s-g2 on `fd7598ecf` (S2): PASSED, NONVACUITY OK 52 owned typed witnesses, AXIOMS OK 783 modules / 33,614
  declarations, only standard axioms; output SHA-256 930c52c8862d5dfe5f9f361727b6f98093aae726e1cdbdd7a81df2c90e61f3b7.
* j7s-g3 on `dd87f9013` (S3a, `29bbc52a6` + root import only `dd87f9013`): PASSED, NONVACUITY OK 53, AXIOMS OK 784
  modules / 33,623 declarations, only standard axioms; output SHA-256
  804c4bc118e96315319e87e528930d38e5e887d136e8f4d1f9fe2cee78ef2f89.
* Name scans: every new declaration of S2 (18) and S3a (7) occurs once in the tree.

## S3b (session 3, 2026-12-05): IN-C's cover on J, DONE
Base: main line merged first (`3012ad68b`, clean; includes Sol's `InWire`/`Bookends` at `7fc33846e`). `a05f2cc6c` adds
`Stages/InCSat.lean` (namespace `...Stages.InCSat`, 1,293 lines); `afd101f38` touches ONLY the root import line.
W16R2's IN-C chain ported with the `B_in` reader swapped (each twin keeps W16R2's proof):
* `jcsiData` / `jcsiDataK`: `A_in` token and multiplicity planes as W16R2's; `B_in` row `t`, column bits `c` is J's word
  `jXv xJ pos v (t·4096 + msbIndex c)` (plane `0`), unprojected in `jcsiDataK`, `piB`-projected in `jcsiData`.
* Design point: J's words need not be base-field values, so W16R2's `stgLkInKW16_iff` (which needs `X` to be
  `algebraMap` of the projection) has no J twin. The LogUp predicate is taken over the UNPROJECTED data,
  `jcsi_ΛI := stgLkInG (RingHom.id K) jcsiDataK` (L63's corrected `ΛI`); `.Rbr` at `shdP_eI` is `jcsi_lu_rbr`
  (`stgLkInG_rbr`); `jcsi_inGood_proj` and `jcsi_not_lk_nil` give the `hdinX` direction.
* `jcsiLay` (+ accessors), `jcsiLay_bosTmpl`; `jcsi_inc0_Φ_tok` (copy of `ssh_inc0_Φ_tok` at `jCsIOI`, endpoint via
  `hepX`); `jcsiQzcR_vals` (the `B_in` table by S3a's `jcsi_bin_row`), `jcsiTzcR_vals`, `jcsi_inc_qt` (`hIO1` by
  `jcsi_ioDeg`); `jcsiDataK_tok_head`, `jcsi_jXv_head`, `jcsi_inSat_join`, `jcsi_inGood_of_lu`, `jcsi_bt_rd`,
  `jcsi_tok_rd`, `jcsi_inSat_rd`, `jcsi_hdinX_gen` (doom at `sshΦIC … (jCsIOI U jcsEv xJ pos epX)` and `jcsi_ΛI`).
* `jcsi_tie`, **`jcsi_doom_of_not_rel`**: `¬ jcsInRel Rp piB jcsPix0 tokX X G → StgDoomAtV …` at `τ`. Named premises:
  `hXI` (token words = endpoint matrix entries at the view; W16R2 derives it from `CloseIn` via `cl_agree` /
  `shdU1_epxIOEW_hXI`, ruling (c)), `hepX` (ruling (b)), `hepL : VwLoc (hdrLen + 22) epX`, `hpos : pos < hdrLen + 4`
  (J's root before IN-C's root ops), `hX : jXv xJ pos (view τ) = X G` (on J's run this is `jXv_run`, since J's trace
  starts with the bind prefix, `JRt.preOps_bindPre`). Not needed for J: W16R2's run-level `_run_w16` / `hLI` lemmas
  (they go through `RtProf`; S4 replaces them).
* Non-vacuity: `jcsi_lu_bad` (over `GF`, J's words constantly `1`, padded embedding zero, `V = 2`: the EMPTY IN-C LogUp
  state is doomed at every view, i.e. the LogUp disjunct of the doom event is inhabited at a concrete reading's view),
  `jcsi_fixP_valid`, `jcsi_lu_bound_lt_one` (`2^19/|K| < 1`, the round bound of `jcsi_lu_rbr`).
* Gate j7s-g4 on `afd101f38`: PASSED, NONVACUITY OK 61 owned typed witnesses, AXIOMS OK 792 modules / 34,100
  declarations, only standard axioms; output SHA-256 56c2c96ccbf033bdddae45e64c9bfbc68ebfd973e2ce7de9ce84582d80baf55b.
  Name scan: all 35 new declarations occur once in the tree.

## S4 work order (start here next session)
The doom events to bound on J's transcript are `jcso_doom_of_not_rel`'s and `jcsi_doom_of_not_rel`'s `StgDoomAtV`
(`RunStgAlgRun.lean:448`: a doomed define sequence `stgDefSqV`, LogUp sequence `stgLkSqV`, or slot sub `slotSub` at a
reading `StgRd`). W16R2 bounds it by `stg_cover_rdV` (`RunStgAlgRun.lean:479`: doom at a reading → `RcSome (rtKo …)`,
an entrant of `RtKData` at part `i` with `D.sls i`, `D.r0 i`, `D.lu i` the stage's sequences) inside `RtProf`. J's `JRt`
has fixed positions, so:
1. readings on J's trace: show `StgRd … (Rt.tr mS T) hdr core ch rs` for IN-C with `hdr` the bind prefix
   (`jInHead_ops`) and for OUT-C at the 26-block prefix (`jOutHead_ops`); this also gives `hpos` (`Rt.rootPos =
   hdr.length + 1 < hdrLen + 4`) and `hX` (`jXv_run`).
2. a J entrant family (or an `RtKData` instance with one part per stage) carrying `stgDefsV`, `[stgLkSqV …]`,
   `stgSchedV` at J's head positions; the per-entrant bounds are the existing `.Rbr` lemmas (`jcsi_lu_rbr`,
   `stgLkSqV`/`stgDefSqV` round lemmas) through `Lib/FSChain`.
3. the composed bound with explicit errors; fixtures with a bad-event member evaluated below 1.
Then S5 (OUT-C after its head) as planned above, consuming Sol's `decodeJointOutBytes` and `Bookends`.

## S4a (session 4, 2026-12-05): the stage readings on J's run, `hpos` and `hX` discharged
Base: main line merged first (fast-forward to `ff7cd7935`). `bf42e6172` adds `Stages/RunRd.lean` (namespace
`...Stages.RunRd`); `bb3b325fc` touches ONLY the root import line.
* `jcsr_preOps0` (J's operations up to IN-C's end = bind prefix ++ `Rt.inOps`), `jcsr_bind_fit`.
* **`jcsr_inc_rd`**: on every `JTrace` and every tail `rest` within `L`, `opTrace (Rt.preOps mS T 0 ++ rest)` is a
  `StgRd` of IN-C with header `Rt.bindPre T ++ jIncFrameOps Vi` (`Rt.hdr.length + 4` operations), core
  `T.inSeg.1.core`, `Pof ch := Vi.bp (incCtx Vi.pub ch)`, `m := incHeadDraws Vi.pub`, `bga` zero. Premises: `hin`
  (`Rt.inOps` is IN-C's step list: `rfl` at `jRtInst`), `hcan` (canonical core).
* `jcsr_canon_in`: `hcan` from J's decoder `jDecIn` (`jTrace_decIn`, `decodeJointIn_stage`, `rs_decodeStage_canon`).
* **`jcsr_hX`**: on any list `Rt.bindPre T ++ rest`, `jXv xJ Rt.rootPos (view) = jcXr …` (`jXv_run`, `jcXr_hXJ`).
* **`jcsr_inc_doom_run`**: refused `jcsInRel` at `jcXr` → the IN-C reading above AND `StgDoomAtV` at that transcript
  (hdrLen `Rt.hdr.length + 4`, pos `Rt.rootPos`); S3b's `hpos` and `hX` DISCHARGED; added `hm : incHeadDraws Vi.pub = 15`.
* OUT-C: `jcsr_outFrame_ops`, `jcsr_outC_ok`, **`jcsr_outc_rd`** (`opTrace (preOps 26 ++ rtOutcFrame ++ stageRootOps Vo.bp
  core 2 ++ fullOps Vo.bp 0 slots ++ rest)` is a `StgRd` of OUT-C, header `preOps 26 ++ rtOutcFrame`, hdrLen
  `(preOps 26).length + 2`; premises `hcanO`, `hshO` (OUT-C decoder's guarantee, abstract in J1), `hfitB` (block fit,
  `jpre_fit`'s), J's `jst_ops` instance facts `hPm`/`hgeom`/`hdecS`), **`jcsr_outc_doom_run`** (refused `jcsOutRel` at
  `jcXr` → that reading AND OUT-C's doom; W16R2's family `F := fun _ => Vo`, so `hW` is `rfl`; S2's `hpos`, `hX`
  DISCHARGED; premise (d) `b ≤ 1` still named).
* Non-vacuity: `ncrView` (the view at root position `1` on a concrete bind prefix), `ncr_read`, `ncr_zero`, `ncr_one`
  (two roots, matrices `0` and `1`), `jcsr_bind_fit` at `2^20`. S4a creates no probability bound.
* Name scan: all 18 new declarations occur once in the tree. No `sorry`/`axiom`.
* Gate j7s-g5 on `bb3b325fc`: PASSED (advisory skipped), NONVACUITY OK 72 owned typed witnesses, AXIOMS OK 803 modules /
  34,486 declarations, only standard axioms; output SHA-256
  17ebcf62babb8c3a1c113836ea05692832f85bceef92b0019dcee71816a4eae8.

## Material from Astra for `hXI` / `hepX` / `hepL` (copy with attribution when used; never import /private/tmp)
* `J7EndpointOnRun.lean` SHA-256 58a933751c5c757c3075959d088691fc60d426d4c3fbc8819f06bd3f5646aaea (log 02:39:31Z):
  `hXI_of_closeIn` (:24), `hXI_on_JRt` (:68) (supersedes `J7EndpointHeaderRead.lean` 1d15e8d0…a8a0, 02:36:34Z).
* `J7StageEndpointSemantics.lean` SHA-256 5b0cbaebf4e9341d15d24d101818b053d25e5822364ff62efc15501691131e97 (02:42:11Z):
  `hXI_at_stage_prefix` (exactly `jcsr_inc_doom_run`'s cut at `Rt.preOps mS T 0 ++ rest`, `k = 0`, `tailOps = rest`),
  `endpointClaim := claimSem U 6 8 256 (epUxV …)`, `endpointClaim_spec` (→ `hepX`), `endpointClaim_loc` (→ `hepL` for
  every `1 < n`); header premise `Rt.hdr = clsHdrOf hw s` (`rfl` at `jRtInst`). With these `hXI`, `hepX`, `hepL`
  reduce to `CloseIn` (`Rr := 6`). `EpOkP` and the global FS bound stay open (Astra's caveat).

## S4b work order (start here next session)
1. (small, first) `Stages/RunEp.lean`: copy Astra's three lemmas with attribution (imports `RunShieldInstP`,
   `RunStgShieldInXRun`), then `jcsr_inc_doom_run_cl`: `jcsr_inc_doom_run` with `epX := endpointClaim`, `XI := epUxV`,
   `tokX` the decoded message row, `hXI`/`hepX`/`hepL` discharged, `CloseIn` the one named premise.
2. The stage prover: block 0's replay `rep 0` (closure lane, `hrep`) outputs `preOps T 0 ++ jStageOps 0 (bdig0 0)`, i.e.
   `jcsr_inc_rd`'s transcript at `rest := jStageOps 0 …`; for OUT-C a replay of `preOps 26 ++ frame ++ head ++ slots`
   (needs the closure lane's replay through block 26 plus OUT-C's frame/head/slots from the OUT-C segment).
3. The FS bound of `reading ∧ StgDoomAtV` at the prover's transcript: define draws and LogUp by
   `fs_sq_knowledge_pos` (`RelW16Pos.lean:91`, `sxs := stgDefsV … ++ [stgLkSqV …]`, `hR` from `stgDefSqV_rbr` and
   `jcsi_lu_rbr`, `hstab` from `stgDefSqV_cut`/`stgLkSqV_cut` with every window after the root position), slots by
   `exec_sumchecks_fs_knowledge` (`ExtractW16Slots.lean:148`) at header `hdr ++ stageRootOps`. Each needs the
   "alive at the end" conjunct from acceptance (W16R2's `StgDefAtV`/`StgLkAtV`/`StgTermAt` facts: `stg_def_rd`,
   `stg_lk_rd`, `stg_sl_rd`), which for J come from IN-C's/OUT-C's slot-phase acceptance (`jIncVerify_ok`,
   `jOutcVerify_ok`) and W16R2's per-outcome algebra.
4. Fixtures: a bad-event member with an evaluated bound below 1 connected to the composed theorem (also answers Astra's
   02:03:12Z qualification on S2's fixture: a concrete admitted reading in the full doom event).
Then S5 (OUT-C after its head), then `hIn`/`hOut` discharged in a `jrun_knowledge_stages` variant.

## S4b step 1 (session 5, 2026-12-05): IN-C's endpoint premises reduced to `CloseIn`
Base: main line merged first (fast-forward to `657ff0288`, includes the four-cut layer). `8a825d7a1` adds
`Stages/RunEp.lean` (namespace `...Stages.RunEp`); `bede79663` touches ONLY the root import line.
* Copied with attribution from Astra (SHA-256 verified before copying; proofs unchanged): `hXI_of_closeIn`
  (`J7EndpointOnRun.lean` 58a93375…aaea), `hXI_at_stage_prefix`, `endpointClaim`, `endpointClaim_spec`,
  `endpointClaim_loc` (`J7StageEndpointSemantics.lean` 5b0cbaeb…1e97).
* **`jcsr_inc_doom_run_cl`**: `jcsr_inc_doom_run` at `epX := endpointClaim`, `XI := epUxV … 6`, `tokX` the decoded input
  message (concrete, ruling (b)); `hXI`, `hepX`, `hepL` DISCHARGED; named endpoint premise `hcl` (`CloseIn`, ruling (c))
  and `hhdr : Rt.hdr = clsHdrOf hw s` (`rfl` at `jRtInst`). Implementation note: `tokX` is written inline; a separate
  `def` abstracts the commitment's `msg_place` proof (`_proof_1`) and its unification with Astra's statement then hits
  the recursion limit or 32 GiB.
* **`jcsr_hX4`** (coordinator request 03:1xZ): `jcsr_hX` at `Lg := jcLg4 …`, `segs := jcSegs Adv`, concluding with
  `jcX4`: the stage lemmas instantiate at the four-cut matrix with no new proof (all of them take `Lg` free and read the
  matrix as `jcXr xJ absOf Lg E R segs`, of which `jcX4` is an `abbrev`).
* Non-vacuity: `ncep_close_zero` / `ncep_far_one` (`CloseIn` holds and fails on a concrete code), `ncep_n_ok`.
* Gate j7s-g6 on `bede79663`: PASSED (advisory skipped), NONVACUITY OK 108 owned typed witnesses, AXIOMS OK 839 modules /
  35,850 declarations, only standard axioms; output SHA-256
  d8c49a4e95ef45c8b3921149a8b8958e15de26056dce01d3c2139553c97da0e9. Name scan: all 11 new names occur once.

## S4b step 2 design (finding, 2026-12-05)
`fs_sq_knowledge_pos` and `exec_sumchecks_fs_knowledge` need `hstab`: each state frozen once the chain's first `s`
entries are logged, `s` strictly before every window. The stage states read the VIEW (cuts at every header position), so
`hstab` holds when the polynomial reads the view below `s` (`VwLoc s`): cuts at positions `< s` are of roots the chain
logged (`cutO_stable`). Windows: LogUp at `hdrLen + 4`, define draw `k` at `stgDefPos = hdrLen + (7 + m) + defOff k`
(slot 0's at `hdrLen + 7 + m`). So LogUp and the define draws take SEPARATE applications (two `s`), and each needs a
`VwLoc` lemma of `jcsi_ΛI` / `sshΦIC` (and `sshΦO`, `shd_ΛO`) at a bound below its first window: to check against
the positions they read (data roots at `hdrLen`, `hdrLen + 4 + m`, mask root). The alive-at-end conjuncts come from
`StgDefAtV`/`StgLkAtV`/`StgTermAtV` through `stg_def_rd`/`stg_lk_rd`/`stg_sl_rd` in `subSt` form; a variant of
`fs_sq_knowledge_pos` with that event (`jcsf_sq_alive`, proof copied, final step without `sq_event`) avoids a converse
of `sqSub_alive`. Then: the stage provers from the replay (`jcRep`, four-cut `jcLg4` log), the per-outcome facts
(`StgDefAtV` etc. on J from slot acceptance), and the bound fixture.

## S4b step 2a (session 5): stage FS bounds at a reading on any prover's transcript
`91a7111d4` adds `Stages/RunFS.lean`; `6995ad8f8` root import only. Gate j7s-g7 PASSED (109 witnesses, 840 modules /
35,865 declarations, standard axioms; output SHA-256 03425a7b97e0149b434bbbfdeb58bdb0a72053dc678ce150df38eab83f563ed0).
* `jcsf_sq_event`, `jcsf_sq_alive` (`fs_sq_knowledge_pos` with the alive conjunct in `subSt` form, proof copied),
  `jcsf_absAt`, `jcsf_vw_stab` (a `VwLoc s` reader is stable: `cutO_stable`), `jcsf_defs_stab`, `jcsf_lk_stab`.
* **`jcsf_defs_bound`**: Pr[`StgRd` at the prover's transcript ∧ a doomed define draw ∧ `StgDefAtV`] ≤
  `(q·emax + Σ draws_k·dg_k)/|K|·(1 + p/2^128)² + collBound (q+ℓ+1) + collBound (q+ℓ+2)`; since `cd94d511f` it takes the
  per-slot `Rbr` (W16R2's IN-C/OUT-C draws are sound through canonical histories, `ssh_inc_rbrC`, not plain degree).
* **`jcsf_lk_bound`**: the same for LogUp with `StgLkAtV`, `(q·e + m·e)/|K|·… `.
* Fixtures: `jcsf_lk_doom_fix` (doom conjunct inhabited at S3b's concrete IN-C reading), `jcsf_term_lt_one`
  (`(2^64·2^19 + 15·2^19)/|K| < 1`, `[K : GF] = 2`), `jcsf_vw_stab_const`.

## S4b step 2b (session 5): IN-C's two bounds on J
`cd94d511f` adds `Stages/RunFSJ.lean` (and the `Rbr` generalization above); `3deb791c6` root import only. Gate j7s-g8 on
`3deb791c6`: PASSED (110 witnesses, 841 modules / 35,874 declarations, standard axioms; output SHA-256
84ef3e501f0ccc3a723a59c3933bf5639ff24f4438516c8133f9d54a7e2ebfd1). Name scan: all 6 new names occur once.
* `jcsf_vwLoc_dataK`, `jcsf_vwLoc_ΛI` (J's IN-C data/LogUp read the view below `n > iA, pos`), `jcsf_vwLoc_ΦIC`
  (`sshΦIC` below `n > hdrLen + 4 + m`, `n0 ≤ n`, IO semantics local).
* **`jcsf_inc_lk_bound`**: `jcsf_lk_bound` at `jcsi_ΛI`, `m = 15`, `e = 2^19`, `s = hdrLen + 1` (`jcsi_lu_rbr`), premise
  `pos < hdrLen + 1` (on J's run `Rt.rootPos = Rt.hdr.length + 1 < Rt.hdr.length + 4 + 1`).
* **`jcsf_inc_defs_bound`**: `jcsf_defs_bound` at `sshΦIC … csIO`, `dg := sshDgI`, `s = hdrLen + 20`
  (`ssh_inc_rbrC`); premises `hIOl : VwLoc (hdrLen + 20) csIO` (for `jCsIOI … endpointClaim`: `vwLoc_jCsIOI` +
  `endpointClaim_loc`), `hn0 : n0 ≤ hdrLen + 20`, `hIO0`/`hIO1` (S3a's `jcsi_ioDeg`).

## S4b remaining work order (start here next session)
1. OUT-C twins: `VwLoc` of `shd_ΛO` (roots at `hdrLen`) and `vwLoc_sshΦO` (exists, `hdrLen + 9`; OUT-C's first define
   window is `hdrLen + 9 + defOff 0 k`, so `s = hdrLen + 8` needs `VwLoc (hdrLen + 8)`: check `sshΦO`'s H root
   `hdrLen + 6 < hdrLen + 8`, re-prove at `hdrLen + 8`), `ssh_outc_rbr`, LogUp `Rbr` of `shd_ΛO`; then
   `jcsf_outc_lk_bound`, `jcsf_outc_defs_bound`.
2. The slot disjunct: `exec_sumchecks_fs_knowledge` at `stgSchedV` (statements `stgSlotV` read the view through `F` and
   `tSeenS`; stability needs `VwLoc s` of `F` with `s` before slot 0's window), alive from `StgTermAtV` (`stg_sl_rd`,
   `stg_allSt_V`); then the three disjuncts' union bounds `StgDoomAtV` at a reading.
3. The stage provers: IN-C: `jcProver Adv (rep 0)` (closure's `hrep` at `k = 0` gives `preOps T 0 ++ jStageOps 0 …`, i.e.
   S4a's reading at `rest := jStageOps 0 …`); OUT-C: a replay through block 26 and OUT-C's frame/head/slots. The log of
   these provers extends the common log `jcLg4` (four-cut `jcRep_log_pre`), so the doom at `Lg := jcLg4` transfers to
   the prover's log by the same `VwLoc` stability (cuts below `s` are logged in `jcLg4`'s prefix: to prove).
4. The per-outcome facts `StgDefAtV`/`StgLkAtV`/`StgTermAtV` on J's run from IN-C/OUT-C acceptance (W16R2's
   `ssh_hDIC`-family at `jCsIOI`/`jCsIOO`).
5. Compose into `hIn`/`hOut` of `jrun_knowledge_stages` with explicit errors; then S5 (OUT-C after its head, consuming
   `OutWire`/`Bookends`).

## S4b steps 2c-2e (session 6, 2026-12-05)
Base: main line merged first (`d13f9a432`, clean merge of `1c8b87fd7`).
* 2c, `726c017ee` adds `Stages/RunFSO.lean`, root import only `435088f13`. Gate j7s-g9 PASSED (125 witnesses, 856 modules /
  36,152 declarations, standard axioms; output SHA-256 e579ca0a45e1fe67b2a602d85ed15c0f856397cce291a3b5e170cddc6ca751ba;
  Astra J10 PASS 03:46:07Z). `jcsf_vwLoc_ΛO`, `jcsf_vwLoc_ΦO` (general `n`; `vwLoc_sshΦO`'s `hdrLen + 9` is slot 0's
  window, so `n = hdrLen + 8`), **`jcsf_outc_lk_bound`** (`(q·2^16 + 2·2^16)/|K|·…`, `stgLkOut_rbr`, `s = hdrLen + 1`),
  **`jcsf_outc_defs_bound`** (`sshΦO … (jCsIOO U jcsEv xJ pos)`, `sshDgO`, `ssh_outc_rbr` + `jcso_ioDeg`, `s = hdrLen + 8`,
  premises `pos < hdrLen + 8`, `n0 ≤ hdrLen + 8`, the family's `StgSame`/`lt` at every index). Fixtures `jcsf_vwLoc_fixO`,
  `jcsf_termO_lt_one` (no doomed OUT-C state exhibited).
* 2d, `90eaccb29` adds `Stages/RunDoom.lean`, root import only `0f9ad62bf`. Gate j7s-g10 PASSED (126 witnesses, 857 modules
  / 36,162 declarations; output SHA-256 087fb26e99cfa3367fc69529fc71869c24504f9b132a7a89d49dcf4b1d5a2dd8). FINDING: both
  stage covers (`jcsi_hdinX_gen`, `jcso_doomAt`, and the run lemmas built on them) hold for EVERY `hostOf`, `F`; at
  `jcsfF0` (slot polynomial the constant `C_k/2^{n_k}`) every slot state holds before its first round (`jcsf_sl_alive0`),
  so the doom is a doomed define draw or LogUp run (`jcsf_doom2`) and **`jcsf_doom_bound`** = defs bound + LogUp bound
  (union; no slot term). Fixtures `jcsf_sl_alive0_fix`, `jcsf_doom_fix` (doom at `jcsfF0` inhabited at S3b's IN-C reading).
* 2e, `a5bafaf05` adds `Stages/RunSl.lean`, root import only `ff15ab4c3`. Gate j7s-g11 PASSED (127 witnesses, 858 modules / 36,171 declarations, standard axioms; output SHA-256 5aa071d113297f577db5ac764ca2312fbf6199f4a8e0179839e631c00bfb48c8). **`jcsf_sl_bound`**:
  Pr[reading ∧ some slot state fails before its first round, at the REAL slot polynomial `F` ∧ `StgTermAtV`] ≤
  `(q+ℓ+1)·dmax/|K|·(1 + p/2^128)² + collBound (q+ℓ+1) + collBound (q+ℓ+2)` (`fs_code_chain_sound_sched_log` at
  `stgSchedV`; premises: degrees `< p`, `≤ dmax`, `VwLoc s` of `F`, `s` before every slot window, shape facts within `L`,
  `hostOf`, `81 ≤ L`); `jcsf_slotStart_of` (outside that event, `StgSlotStartAt`, the form `ssh_defAtV` consumes).
  Fixtures `jcsf_sl_doom_fix` (a slot over `GF` whose state fails), `jcsf_slterm_lt_one` (`2^64·2^10/|K| < 1`).

## S4b remaining work order (start here next session)
Why a slot bound is still needed: W16R2 derives the per-outcome fact `StgDefAtV` (`ssh_hDI`/`ssh_hDO`,
`RunStgShieldInst.lean:70`) from `StgSlotStartAt` at the REAL slot polynomial (`stgFstI`/`stgFstO` = `stgFR … (stgRv …)`)
and `StgTrueAt` (`ssh_defAtV`), and `StgTermAtV` from `StgTrueAt` (`RunStgAlgPoly.lean`, after `StgTrueAt`).
1. `StgTrueAt` on J at each stage, by W16R2's split (`RunStgShieldTrue.lean:84`, `ssh_trueAt_of_split`): reader part
   (`ssh_readI` constant; `ssh_readO` from the verdict byte), claims part `StgClaimsAt` (A/H claims true of the
   extracted data; the IO claims are exactly what `JStageIOV`, a conjunct of the `hIn`/`hOut` event, supplies), `M` part
   (`ssh_MAt`/`ssh_run_M`: the mask table extraction, W16R2's Merkle event and `M` entrant, to port at J's stage roots).
   Then `StgTermAtV` and `StgDefAtV` at J (`ssh_defAtV` with `hslot` from `jcsf_slotStart_of`), and `StgLkAtV` (W16R2's
   `ssh_hLI`-family).
2. Stage provers: IN-C's is `jcProver Adv (rep 0)`, whose ops are `preOps T 0 ++ jStageOps 0 (bdig0 0)` (`hrep`, `o.1.1`),
   i.e. `jcsr_inc_rd`'s reading at `rest := jStageOps 0 …`. Its log is `jcLg4 G ++ R` (`jcProver_log`, `jcRep_log_pre`).
   Apply `jcsr_inc_doom_run_cl` with `Lg :=` the prover's log; to meet `hIn` (stated at `jcX4`/`jcLg4`) show
   `jcXr` and the endpoint reading `tokX` (`epxAt … s.inRoot`) agree on `jcLg4 G` and `jcLg4 G ++ R`: J's root and the input
   root are queried inside `jcLg4 G` (`jcPreR_mem`; the header is in `jcPreR`), so the cuts agree (`cutLog` of an append,
   `FSOpening.lean` near line 350). OUT-C: a replay through block 26 and OUT-C's frame/head/slots.
3. Compose `jcsf_doom_bound` + `jcsf_sl_bound` + the `StgTrueAt` failure events into `hIn`/`hOut` of
   `jrun_knowledge_stages` with explicit errors; `CloseIn` stays a named premise (for every `G`), `EpOkP` open,
   `vdChk_le` named.
4. Then S5 (OUT-C after its head, consuming `OutWire`/`Bookends`).

## S4b step 3, IN-C (session 7, 2026-12-05): the stage prover on the four-cut chain
Base: main line merged first (`5abe11a1e`, clean merge of `03f4395df`). `c2f07e545` adds `Stages/RunPv.lean` (namespace
`...Stages.RunPv`); `d1dad53b8` touches ONLY the root import line.
* `jcsp_hdr_mem`, `jcsp_pre_inRoot`: the common replay at the header `clsHdrOf hw s` asks the `expected-IO` absorb, a
  query that reads (under `abRdIn`) as `s.inRoot` (needs `143 ≤ L`).
* **`jcsp_cut_in`** / `jcsp_epxAt` / `jcsp_epxOps`: the cut at the input root (hence the endpoint extractor and `tokX`)
  is the same on `jcLg4 G` and on `jcLg4 G ++ Rx`; **`jcsp_cut_root`** / **`jcsp_jcXr`**: on every trace the same for
  J's root, so `jcXr` at any extension is `jcX4`; `jcsPvLog`, `jcsp_log`: every block prover's log is `jcLg4 G ++ Rx`.
* **`jcsp_close_ext`**, **`jcsp_rel_ext`**: `CloseIn` and a refused `jcsInRel` at the four-cut chain transfer to every
  extension. **`jcsp_inc_doom_pv`**: on every trace, refused `jcsInRel` at `jcX4` (token words at `jcLg4`) plus `CloseIn`
  at `jcLg4` gives IN-C's reading on block `0`'s prover transcript and IN-C's doom over its log (step 2 for IN-C DONE).
* **`jcsp_inc_bound`**: Pr[run accepts ∧ `CloseIn`(jcLg4) ∧ `jcsInRel` refused at `jcX4` ∧ `StgDefAtV` ∧ `StgLkAtV` of
  block `0`'s prover] ≤ IN-C's define-draw bound + LogUp bound at `q = qa + (1 + (|hdr| + (2 + inLen)))`,
  `ℓ = |hdr| + (2 + inLen) + 2` (`hIOl`, `hIO0`, `hIO1`, locality discharged). Named: `hcanT` (`jcsr_canon_in`), `hn0`.
* Lesson (kernel): passing the prover's log as `fun G => …` into the stage lemmas leaves a beta-redex inside the inline
  `tokX`; the kernel's check then exceeded 32 GiB. A named log family (`jcsPvLog`) avoids it.
* Fixtures: `jcsp_cut_fix`, `jcsp_inRoot_read`; the doom at `jcsfF0` inhabited (`jcsf_doom_fix`) and the leading term
  below `1` (`jcsf_term_lt_one`).
* Gate j7s-g12 on `d1dad53b8`: PASSED (advisory skipped), NONVACUITY OK 141 owned typed witnesses, AXIOMS OK (874 modules
  in scope), only standard axioms; output SHA-256 ec7978cd78d961301daa7637f7e7aa4836f6de77b52b6467e3f196afb1e95f53.
  Name scan: all 18 new names occur once.

## FINDING (S4b step 1, per-outcome facts on J): what `StgDefAtV` / `StgLkAtV` need
W16R2's lemmas apply on J unchanged (they are generic in the run): `ssh_defAtVC` + `ssh_trueAtC_of_split` reduce IN-C's
`StgDefAtV` (at `sshΦIC`) to (i) slot start at the real slot polynomial `stgFstIC` (`jcsf_sl_bound` /
`jcsf_slotStart_of`, DONE), (ii) `StgReadAt` (IN-C's reader is constant: `ssh_readI`'s argument), (iii) `StgClaimsAH`
(the stage's `A`/`H` claims true of the data extracted at its roots), (iv) `StgClaimsIOS` (the define's IO claims; the
`B_in` half is `JStageIOV`'s, the endpoint half is the endpoint opening), (v) `StgMAt` (the stage's `M` functionals true of
its extracted mask table). `StgLkAtV` (W16R2's `shd_hLI_of_rd_w16`, J twin to write with `jcsiDataK`) reduces to the
define draws vanishing (from (i)-(v)) plus `ShdIncSumAt` (the `H` table's LogUp sum facts = truth of `H`'s
`logupSumClaim`, part of (iii)). (iii), (v) and the endpoint half of (iv) are the soundness of the openings `jIncVerify`
checks itself (`pcsVerify` at `aRoot`/`hRoot`, `maskVerify`, `epVerify`); J's tower does not open them. W16R2 proves them
on its run profile (`ssh_AHAtI`, `ssh_run_M`: outside the Merkle extraction event `EvXR` and with no doomed `opA`/`M`
entrant, `RtProf`/`RtKData`), which J does not have. Options: (a) port the two opening arguments to J's stage roots as
direct per-stage bounds at a reading on the stage prover's transcript (as RunFS did for define draws/LogUp): Merkle
extraction at the stage's `A`/`H`/`M` roots plus the opening FS entrants; ESTIMATE 1,500-3,000 lines; (b) name the two
opening events per stage as probability premises `εInOpen`, `εOutOpen` (as J names `hM`/`hFirst` for blocks), discharged
later by (a). OUT-C is the same with `sshΦO`, `ssh_hDO`'s `StgHostTrueAt`, and `shd_ΛO`.

## Remaining work order (start here next session)
1. Ruling on the finding above; then the per-outcome facts.
2. OUT-C's prover: a replay through block 26 then OUT-C's frame/head/slots (needs the closure lane's `jcLoop` at `k = 26`
   and OUT-C's decoder guarantee `hcanO`/`hshO`); then `jcsp_outc_doom_pv` / `jcsp_outc_bound` (twins of IN-C's, with
   `jcsr_outc_doom_run` and `jcsf_outc_defs_bound` / `jcsf_outc_lk_bound`; premise (d) `b ≤ 1` named).
3. Compose into `hIn`/`hOut` once (1) is ruled; then S5. Owed: a doomed OUT-C state fixture (from 2c).

## Ruling on the per-outcome-facts finding (coordinator 2026-12-05 04:26:30Z): option (b) first, then (a)
Named per-stage opening bounds `εInOpen` / `εOutOpen`; option (a) (their discharge by porting the opening arguments to
J's stage roots) runs in parallel in the J7 opening lane (wt-lean-j7f, its own `StageOpen/*.lean` files).

## Session 8 (2026-12-05): opening events, OUT-C's prover
Base: main line merged first (`1664c6476`, clean merge of `94c11f553`).
* `b04cbea99` adds `Stages/OpenEv.lean`, `fbdaeecac` root import only. Gate j7s-g13 PASSED (154 witnesses, 885 modules /
  36,693 declarations, standard axioms; output SHA-256 0beb1e5d8f8a878bcd457b91820036935cf6e6d003d501c2d23a70979a8e2c4d).
  `JcsOpenOk` (W16R2's `StgClaimsAH` at `stgCsv … (fun _ _ _ => 0)` and `StgMAt` at `stgMsv … S (hdrLen + 3)`),
  `StgClaimsEpS` (the `.inp` half of `StgClaimsIOS`), `JcsOpenInOk` (+ endpoint claims at `endpointClaim`),
  `JcsOpenOutOk`, events `jcsOpenEvIn` (RunAcc ∧ CloseIn at the prover's log ∧ ¬ JcsOpenInOk) / `jcsOpenEvOut`, the named
  premises `JcsOpenBndIn … εInOpen` / `JcsOpenBndOut … εOutOpen` (`prH event ≤ ε`), at a generic stage prover `A`, `ops`.
  Fixtures `jcsoe_noRd`, `jcsoe_ok_nil`, `jcsoe_M_fail`, `jcsoe_C_fail`.
* AMENDMENT (this session, see below): `JcsOpenOk` gains the `H` opening's LogUp sum claim (`lsc`, the layout's
  `logupSumClaim`) true at the reading's view: W16R2's LogUp sum facts (`ssh_run_lscI` / `ssh_run_lscO` →
  `ShdIncSumAt`, `OutCSum`) come from that opening, so the per-outcome fact `StgLkAtV` needs it.
* `6dac51166` adds `Stages/RunPvO.lean`, `fccbda9cb` root import only (gate j7s-g14). OUT-C's prover:
  `jcsRepO` (the replay through `nb` blocks, OUT-C's segment `nb + 1` decoded, output the operations through the blocks
  then OUT-C's frame, head and slots; `nb` a parameter so the kernel never unfolds `jcLoop` at the literal `26`),
  `jcsRepO_bounded` (`1 + |hdr| + (2 + inLen) + Σ_{j<nb} qb j`), `jcsRepO_log_pre`, `jcsRepO_run` (at `nb = 26`: the
  trace's `preOps 26 ++ rtOutcFrame ++ stageRootOps core 2 ++ fullOps 0 core.slots`); `jcspo_dec_shape`,
  **`jcspo_canon_out`** (`hcanO`/`hshO` from Sol's `decodeJointOutBytes`, unmodified); `jcspo_slots_len`,
  `jcspo_slots_fit`, `jcspo_fitlen`; `jcspo_log`; **`jcspo_outc_doom_pv`**; **`jcspo_outc_bound`**: Pr[run accepts ∧
  `jcsOutRel` refused at `jcX4` ∧ OUT-C's prover meets `StgDefAtV` (sshΦO … jCsIOO) and `StgLkAtV` (shd_ΛO) over its log,
  header length `H = |hdr| + 2 + inLen + jBlksLen (jBlkLen J mS cntA cntH) 26 + 2`] ≤ OUT-C defs bound + OUT-C LogUp bound
  at `q = qa + (1 + (|hdr| + ((2 + inLen) + Σ_{j<26} qb j)))`, `ℓ = H + 9 + shapeLen Vo.bp 0 Vo.bp.geom.slots`. Named:
  `hfitT` (`jinst_hfitB`), `hcanT`/`hshT` (`jcspo_canon_out`), `hn0`, `hgeomLO` (OUT-C's slot widths within `L`),
  premise (d) `hb`. Fixture (owed since 2c): `jcspo_lk_doom_fix`: a doomed OUT-C LogUp state at `stgLkOut` (limb plane
  constantly `256`, not a byte), with `jcsf_termO_lt_one`.

## Remaining work order (start here next session)
1. Per-outcome facts on J from the opening facts (outside `jcsOpenEv*`), at a reading on the stage prover's transcript:
   * OUT-C `StgDefAtV` by W16R2's `ssh_defAtV` (as in `ssh_hDO`): slot start `StgSlotStartAt` at `stgFstO … (vdWout
     (fun _ => Vo)) … S csIO` from `jcsf_slotStart_of` (outside `jcsf_sl_bound`'s event); `StgTrueAt` by
     `ssh_trueAt_of_split`: reader (`vdWout` of a constant family: `rfl`), claims (`StgClaimsAt` = `ClaimsTrue` on all
     four lanes: `.a`/`.h` from `JcsOpenOk`'s `StgClaimsAH` (the IO argument of `stgCsv` is irrelevant on `.a`/`.h`),
     `.inp` from the census (`JStageIOV` via `jStageIOV_of` at `X := jcX4`), `.out` empty (`jOutcVerify_ok`)), `M` from
     `StgMAt`; `hhf` from `ssh_hostAt_of_M`. The `.inp` / `.out` lanes need the reading's `hdr`/`core`/acc to be the
     trace's (a reading-uniqueness lemma on `opTrace`: to check whether W16R2 has one, e.g. in `RunStgRun` /
     `RunStgShieldRd`).
   * OUT-C `StgLkAtV` by `shd_hLO_of_slotsT`: `ShdOutcSlotsT` from the define draws NOT doomed at the reading (the
     complement of `jcsf_doom2`'s first disjunct; W16R2's `shd_outc_slots_run` from `¬ rtKR0.Dm`) and the sum facts from
     `lsc` (`shd_outcSum_of_lsc`, and its `Σ … = 0` twin).
   * IN-C the same with `ssh_defAtVC` (`StgTrueAtC`, `StgClaimsIOS` = `.inp` from `StgClaimsEpS`, `.out` from the census)
     and `shd_hLI_of_rd_w16`'s J twin (S3b's `jcsi_inc_qt` gives `hqt`; `ShdIncSumAt` from `lsc`).
2. Compose: Pr[hOut event] ≤ defs + LogUp (`jcspo_outc_bound`) + slots (`jcsf_sl_bound` at the real `stgFstO`) +
   `εOutOpen`; Pr[hIn event] likewise with `jcsp_inc_bound` and `εInOpen`; then a `jrun_knowledge_stages` variant at
   the four-cut chain with `hIn`/`hOut` discharged. `CloseIn` stays named (inside `jcsOpenEvIn`), `EpOkP` open,
   `vdChk_le` named.
3. S5 (OUT-C after its head: census finish, claims, final tower, trailer; consume `OutWire`/`Bookends`).
   Reading uniqueness (needed for the census lanes `.inp`/`.out` of `StgClaimsAt` / `StgClaimsIOS`, which quantify over
   EVERY reading at `τ` while `JStageIOV` speaks of the trace's accumulator): no such lemma in W16R2 (`stg_rd_head`,
   `stg_rd_def`, `stg_rd_slot`, `stg_rd_chal` only). Route: `opTrace` determines its operation list item by item
   (absorb items carry label and bytes, squeeze items the counter), `hdr.length = hdrLen` fixes the header, and
   `stageSlots` reads the core only through `aRoot`, `maskRoot`, `hRoot` (absorbed by `stageRootOps`) and `core.slots`
   (`stageSlots_eq`; rounds and terms absorbed by `fullOps`), so two readings at one `τ` have the same `ch`, `rs` and
   accumulator. ESTIMATE 200-400 lines; check first whether `SlotProof` has fields `fullOps` does not absorb.
   Checked: `SlotProof` = `scalar`, `rounds`, `terms`, all absorbed (`slotPreOps`' `pb-scalar`, `scOps`, `termOp`) as
   `Fp2.toBytes`, injective on canonical values (`CoreCanon`, a conjunct of `StgRd`).

Gates (session 8): j7s-g14 on `fccbda9cb` PASSED (155 witnesses, 886 modules / 36,714 declarations; output SHA-256
5be923fabb3918ea8f9c27c0dffa6b32109a2b896f12ebdf5067f0155a60fa0c); j7s-g15 on `9cbf9d408` (OpenEv amendment) PASSED
(155 witnesses, 886 / 36,714; output SHA-256 17ef5e4b1badd704619f5d0c4ffcbffaad0a423d74a6a280b876cefe76ba89d9).
Lesson: the gate builds EVERY `.lean` file under `formal/`, imported or not; never move or add files there while a
gate runs (a moved draft failed j7s-g13's first run).

## Session 9 (2026-12-05): readings agree; OUT-C's per-outcome facts
Base: main line already merged (`94c11f553` is an ancestor of the head). `57d3bf3e0` adds `Stages/RdUniq.lean` and
`Stages/PerOutO.lean`; `b67975d12` touches ONLY the root import lines (gate j7s-g16, below).
* **`RdUniq`** (the census lemma of item 1): `jcsuOp`, `jcsu_opTrace_ops` / `jcsu_opTrace_inj` (a trace determines its
  operations), `jcsu_flat_inj` (canonical `Fp2` lists by their bytes), `jcsu_scOps_len`, `jcsu_scOps_inj`,
  `jcsu_slotPre_len`, `jcsu_slot_inj`, `jcsu_full_inj` (the slots' operations determine canonical slot proofs of given
  round counts), `jcsu_ch_eq`, **`jcsu_rd_unique`** (two readings of one transcript: equal header, head challenges,
  slot proofs, root operations and slot-phase result; premise `hgt` only), **`jcsu_acc_eq`** (equal records and
  accumulator). Cores may differ only in their openings, which the slot phase does not read. No new premise.
* **`PerOutO`**: **`jcspd_outc_trueAt`** (W16R2's `StgTrueAt` for OUT-C at every reading of `τ`, from `JcsOpenOutOk`
  (A/H claims, `M`), the census's `B_out` half at the run's own reading (`hinp`, at views of `hdr0 ++ rest`), and
  `accW.claims.out = []` (`jOutcVerify_ok`); the reader by `ssh_readO` at the constant family, `rfl`),
  **`jcspd_outc_defAt`** (`StgDefAtV` at `sshΦO`, `ssh_defAtV` as in `ssh_hDO`, slot start a premise: it is the
  complement of `jcsf_sl_bound`'s event via `jcsf_slotStart_of`), **`jcspd_outc_termAt`** (`StgTermAtV` at `stgFstO`,
  `stgFR_termAt`, define polynomials canonical by `stg_hpolyOut` at the constant family), `jcspd_ioo_value`.
  Fixtures: `jcspd_ok_nil`, `jcspd_true_nil` (opening facts and `StgTrueAt` at the transcript with no reading).
* Gate j7s-g16 on `b67975d12`: PASSED (advisory skipped), NONVACUITY OK 157 owned typed witnesses, AXIOMS OK 888 modules
  / 36,745 declarations, only standard axioms; output SHA-256
  8a1bd23edd43f8d7cfa94339a537d5d57f04f2ba0c974f2080ae337f18215ef4. Name scan: all 21 new names occur once.

## Remaining work order (start here next session)
1. OUT-C composition (`Stages/ComposeO.lean`): Pr[`hOut` event at `jcX4`/`jcLg4`, `ev := jcsEv`] ≤ `εOutOpen` +
   `jcsf_sl_bound` (at `F := stgFstO … (vdWout (fun _ => Vo)) …`, `P0`) + defs bound + LogUp bound, at OUT-C's prover
   `jcProver Adv (jcsRepO … 26)` (ops `id`, header length `H` as in `jcspo_outc_bound`). Event split, pointwise in `G`:
   (a) `¬ JcsOpenOutOk` at the prover's log/transcript → `jcsOpenEvOut` (premise `JcsOpenBndOut … εOutOpen`);
   (b) else `jcspd_outc_trueAt` (trace reading from `jcsr_outc_rd`; `hW` from `jOutcVerify_ok` with
   `jcsr_outFrame_ops` and `jOutHead_ops` as in `jcsr_outc_rd`'s proof; `hout` from the same; `hinp` from `JStageIOV`'s
   OUT-C half (the hOut event carries it at `Lg := jcLg4`) moved to the prover's log by `jcsr_hX` at both logs and
   `jcsp_jcXr` (`jCsIOO` reads only `jXv` at `Rt.rootPos`; `preOps 26 = bindPre T ++ _`, `JRt.preOps_bindPre`)), then
   `jcspd_outc_termAt` gives `StgTermAtV`; if some slot fails at its start → `jcsf_sl_bound`'s event; else
   `jcsf_slotStart_of` → `jcspd_outc_defAt` → `StgDefAtV`;
   (c) the doom (`jcspo_outc_doom_pv` at `jcsfF0`, `jcsf_doom2`): a doomed define draw → defs event (`StgDefAtV` in hand);
   a doomed LogUp run with NO doomed define draw → `StgLkAtV` by `shd_hLO_of_slotsT`, whose `ShdOutcSlotsT` is
   `shd_outc_slots_run`'s proof (`RunStgShieldOutAt.lean:37`) with `hzk` from "slot `k`'s define state not doomed at
   the reading" (W16R2 gets it from `¬ rtKR0.Dm` through `stg_outc_def_zero_tau`; at J the per-reading complement of
   `jcsf_doom2`'s first disjunct, all readings agreeing by `jcsu_rd_unique`), and `hsum` from `JcsOpenOk`'s third
   conjunct (`lsc`) by `shd_outcSum_of_lsc` (needs `Vo.lay = outcLay O 14`, the claim's value `0`, `stgCsv … .h` =
   `claimSem … stgIOX`) and its `Σ … = 0` twin. So the proof of `jcspo_outc_bound` is re-run with the defs/LogUp
   case split inside the event inclusion (the existing statement asks both per-outcome facts at once).
2. IN-C twin (`PerInC.lean`, `ComposeI.lean`) with `ssh_defAtVC`, `ssh_trueAtC_of_split` (`StgClaimsIOS`: `.inp` from
   `JcsOpenInOk`'s `StgClaimsEpS`, `.out` from the census's IN-C half), `shd_hLI_of_rd_w16`'s J twin (`jcsi_inc_qt`
   gives `hqt`; `ShdIncSumAt` from `lsc`), `jcsp_inc_bound`, `εInOpen` (`CloseIn` inside `jcsOpenEvIn`).
3. The `jrun_knowledge_stages` variant at the four-cut chain with `hIn`/`hOut` discharged (premises `JcsOpenBndIn`,
   `JcsOpenBndOut` named; `EpOkP` open; `vdChk_le` named); then S5.

## Session 10 (2026-12-05): OUT-C composed; IN-C per-outcome facts (first piece)
Base: main line current (origin `94c11f553` is an ancestor; nothing to merge).
* `0ca098ef3` adds `Stages/ComposeO.lean`; `f58cc2540` root import only. Gate j7s-g17 PASSED (advisory skipped), NONVACUITY OK
  158 owned typed witnesses, AXIOMS OK 889 modules / 36,754 declarations, standard axioms only; output SHA-256
  103288b2137fb084a95f3431f9f151835c577d5a6d8a983f9a7393f2896f5ca3. Name scan: all 7 new names occur once.
  **`jcsc_outc_bound`**: Pr[run accepts ∧ `JStageIOV` at `Lg := jcLg4`, `ev := jcsEv` ∧ `jcsOutRel` refused at `jcX4`]
  ≤ `εOutOpen` + slot bound (`jcsf_sl_bound` at the real `stgFstO`) + define-draw bound + LogUp bound (`RunFSO`), at
  `AO := jcProver Adv (jcsRepO … 26)`, for any `q ≥` AO's budget and `ℓ ≥` AO's operation count (premises `hq`, `hℓ`).
  This is `hOut`'s event without `CensusOK` (larger), so `hOut` at `jcLg4` follows by `prH_mono`. Named: `hopen :
  JcsOpenBndOut … AO id εOutOpen`, premise (d) `hb`, `hcanT`/`hshT`, `hfitT`; new instance facts `Vo.pub.ltab = 12`,
  `Vo.pub.lt = 12`, `O.llo = O.ldo = O.ltab = 12`, `7 < |P0 slots|`, `hN`/`hN64`, slot degrees `< p`, `≤ dmax` (`hdeg`).
  Helpers: `jcsc_outc_slots` (W16R2's `shd_outc_slots_run` with the R0 entrant replaced by per-reading alive define
  states), `jcsc_outc_sum` (`OutCSum` from `lsc` by `shd_outcSum_of_lsc`; zero sum by `ssh_defAllB` slot 7 +
  `shd_zsO_of_phi`), `jcsc_hinp` (census `B_out` half from `jcLg4` to the prover's log), `jcsc_vwLoc_FstO`,
  `jcsc_prH_four`. Fixtures: `jcsf_sl_doom_fix`, `jcspo_lk_doom_fix`, `jcsc_lead_lt_one` (three leading terms < 1).
* `28c52348b` adds `Stages/PerInC.lean`; `13965b550` root import only. Gate j7s-g18 PASSED (159 witnesses, 890 modules /
  36,762 declarations, standard axioms; output SHA-256 c65386b3dd67bf2832bbe62d0ac1ea2a637905955baf3431330b909e1718c530).
  Name scan: all 6 new names occur once. No probability bound.
  **`jcspi_ios`** (IN-C's per-slot IO claims `StgClaimsIOS` at every reading: `.inp` from `StgClaimsEpS`, `.out` as claims of
  the code-width slot loop's accumulator `accW` (`ssh_stSlotsLoop_mem`), true by the census (`hout`); readings agree by
  `jcsu_rd_unique`/`jcsu_acc_eq`; replaces W16R2's `rsAccInc` route), **`jcspi_inc_trueAtC`** (`ssh_trueAtC_of_split`;
  premise `hcI`: `csIO .inp = endpointClaim`, `rfl` at `jCsIOI … endpointClaim`), **`jcspi_inc_defAt`** (`ssh_defAtVC` at
  `sshΦIC`, slot start a premise), **`jcspi_inc_termAt`** (`stgFR_termAtC` at `stgFstIC`; premise `hIOv`).

* `2f8d52214` (PerInC, second piece; no new root import). Gate j7s-g19 on `2f8d52214` PASSED (159 witnesses, 890 modules / 36,764
  declarations, standard axioms; output SHA-256 dea17edf90d08d3c0f6df9be71dfa562c41a9989f47fee67ffe9b6064678aa79); name scan: 2 new names, once each: `jcspi_inc_zero`
  (alive define state at a reading → `sshΦIC` vanishes at every draw at `τ`'s view), **`jcspi_inc_lkAt`** (the J twin of
  `shd_hLI_of_rd_w16`: `StgLkAtV` at `jcsi_ΛI` from `hqt` and `hsum := ShdIncSumAt` at the readings; premise `hpos`).
  So item 1 below is DONE up to assembling `hqt` (`jcsi_inc_qt` with `hz1`/`hz2 := jcspi_inc_zero` at slots 1, 2) and
  `hsum` (`IncSum` by `shd_incSum_of_lsc`, zero-sum row), which belong in `ComposeI`.

## Remaining work order (start here next session)
1. (mostly done, see above) IN-C LogUp per-outcome fact, `jcspi_inc_lkAt` (J twin of `shd_hLI_of_rd_w16`, ~60 lines): `stgLkAtV_of_luInK` (RunStgShieldLuK)
   ∘ `shdLuInAtK_of_slotsT` (RunStgShieldIncJoin) at `Dof := jcsiDataK … hdrLen xJ pos`, `Lv := jcsiLay …`,
   `hd := shdIncHd … rH (hdrLen + 4 + 15)`; head: `stg_rd_head` + `vw_take` + `RunFSJ.jcsf_vwLoc_dataK` (`pos < hdrLen + 4`);
   `hqt` per reading from `InCSat.jcsi_inc_qt` with `hz1`/`hz2` from per-reading alive define states at slots 1, 2
   (`stg_def_zero_of_alive` + `vw_take` + `RunFSJ.jcsf_vwLoc_ΦIC`, as `ComposeO.jcsc_outc_slots`'s `hzk`); `hsum` =
   `ShdIncSumAt`: `IncSum` from `JcsOpenInOk.1.2.2` (`lsc`) by `shd_incSum_of_lsc` (needs `Vi.lay = incLay Vi.pub 14`,
   `tiLog = 12`, `vocLog = 17`, `lt = 12`; the claim's value `0` by `Fp2.toK_zero`), zero-sum row `Σ u = 0` from slot 3's
   define polynomial (`ssh_defAll`-family at slot 3 + W16R2's `shd_zs_of_phi`, which is stated at W16R2's instance
   `shdP_incV …`: either J's `Vi` is that instance (check `jRtInst`'s IN-C verifier) or port the lemma generically).
2. `Stages/ComposeI.lean` (twin of `ComposeO`): Pr[`RunAcc ∧ JStageIOV ∧ ¬ jcsInRel` at `jcX4`/`jcLg4`, `tokX` inline as in
   `RunPv.jcsp_inc_bound`] ≤ `εInOpen` + slot bound (`jcsf_sl_bound` at `stgFstIC`, `hostOf := stgHostIn`) + IN-C defs
   bound + IN-C LogUp bound (`jcsp_inc_bound`'s, prover `jcProver Adv (jcRep … 0)`, ops `fun o : JOut => o.1.1`), with
   `hcl : ∀ G, CloseIn … (jcLg4 … G)` NAMED (ruling (c); `jcsp_close_ext` moves it to the prover's log, as `jcsOpenEvIn`
   requires it there). Census `.out` half: `JStageIOV`'s IN-C half gives the code loop at `jIncFrame …`; rewrite with
   `jIncFrame_ops`, `jInHead_ops`, `runOps_append` (as `jcsr_inc_rd`'s proof) to get `hloop` at the trace reading
   (its `ch` is `(Vi.headCh … (runOps hdr0)).1`, its records `recs` from `jIncVerify_ok`; equate with `JStageIOV`'s by
   determinism), and move the truth from `jcLg4` to the prover's log as `ComposeO.jcsc_hinp` (`jCsIOI .out` reads only
   `jXv`). `hIOv` for `jCsIOI … endpointClaim`: `cases cm` (`.inp` = `claimSem`, check it ignores `value`).
3. The `jrun_knowledge_stages` variant at `Lg := jcLg4`, `ev := jcsEv`, `π := piB`, `pix0 := jcsPix0`, `tokX` inline, with
   `hIn`/`hOut` discharged by `ComposeI`/`ComposeO` (+ `prH_mono` dropping `CensusOK`); named `JcsOpenBndIn`,
   `JcsOpenBndOut`, `CloseIn` (∀ G), `vdChk_le`; `EpOkP` open.
4. S5 (OUT-C after its head; consume `OutWire`/`Bookends`/`Readback` on the main line).

## Session 11 (2026-12-05): IN-C composed; the stage bounds at the H-tower; hIn/hOut in the endpoint's shapes
* `4d8dcf45d` adds `Stages/ComposeI.lean`, `0916e6c6d` root import only. Gate j7s-g20 PASSED (160 witnesses, 891 modules /
  36,774 declarations, standard axioms; output SHA-256 0493deb3d06743471bcc1f42e6e778e08b0680d0dc9099a065d095248626ab1b).
  **`jcsci_inc_bound`**: Pr[run accepts ∧ `CloseIn` at `jcLg4` ∧ `JStageIOV` at `jcLg4` (any `epX`) ∧ `jcsInRel` refused
  at `jcX4`] ≤ `εInOpen` + slot bound (`stgFstIC`) + IN-C define-draw + IN-C LogUp, at block `0`'s prover, any `q`, `ℓ` at
  least its own. J's `Vi` is NOT `shdP_incV` (a run parameter): `jcsci_zs_of_phi` ports W16R2's `shd_zs_of_phi` to any
  `Vi` with `bLogN = 14`, `lt = 12`. Helpers `jcsci_inc_rdW`, `jcsci_hout`, `jcsci_vwLoc_FstIC`, `jcsci_inc_sum`,
  `jcsci_inc_qtAt`; fixture `jcsci_lead_lt_one`. New instance facts: `hlt12`, `h3`, `hN`/`hN64`, `hdeg`, `hgeomLI`.
* Main line merged at `9132362bb` (origin `0272192c3`, clean; brings `RunBrM4H`, `BridgeH.Rep4`).
* `3309930c1`: the stage bounds GENERALIZED to the H-tower (first rung `fH (liftH G)` at oracle `G`, premise
  `Rep4.JcBlkRepH`, `jcRep_runH`, `jcLoop_traceH`): `RunPv.jcsp_inc_doom_pv`, `jcsp_inc_bound`, `RunPvO.jcsRepO_run`,
  `jcspo_outc_doom_pv`, `jcspo_outc_bound`, `ComposeO.jcsc_outc_bound`, `ComposeI.jcsci_inc_bound` (old forms are
  `fH := fun _ => first`, `jcBlkRepH_const`, `Iff.rfl`). `ComposeI`'s `hq` now `qa + (1 + (|hdr| + (2 + inLen))) ≤ q`
  (the opening lane's form). Adds `Stages/EndH.lean`: **`jcsst_hIn_of`**, **`jcsst_hOut_of`** lift the two bounds to
  `jrun_knowledge_4bNHM`'s exact `hIn`/`hOut` events (`RunAcc ∧ CensusOK (ev := jcsEv, X := jcX4) ∧ ¬ InSat/OutSat`)
  via `jStageIOV_of` with `hX` by `jcXr_hXJ`; `hcl : ∀ G, CloseIn …` named. `97b22bc6c` root import only. Gate j7s-g21 on `97b22bc6c` PASSED (196 witnesses, 927 modules / 37,471
  declarations, standard axioms; output SHA-256 2fe4082b9cc8040d6ba3a96e717b071061ab85d1eda9219749adaecac9f2efe6).
  Plug-in: `InSat := fun G => jcsInRel Rp piB jcsPix0 tokX (jcX4 …) G`, `OutSat := fun G => jcsOutRel … b (jcX4 …) G`,
  `hIn := jcsst_hIn_of … (jcsci_inc_bound … hopenIn) hcl`, `hOut := jcsst_hOut_of … (jcsc_outc_bound … hopenOut)`.
* `hopenIn` by the opening lane's `StageOpen.BndI.jso_bndI` (wt-lean-j7f): same prover, ops, header length; it is
  stated at a FIXED rung (`JcBlkRep … first`, `jcRep_run`), so it instantiates `jcsci_inc_bound` at
  `fH := fun _ => first` today; at the endpoint's `F.fH` it needs the same three replacements (`first` → `fH (liftH G)`
  in `T`/`hcanT`/`hcanXT`/the tower, `JcBlkRep` → `JcBlkRepH`, `jcRep_run` → `jcRep_runH`; it uses `hblk` only there).

## Remaining work order (start here next session)
1. The single composed theorem `jrun_knowledge_stages` (`jrun_knowledge_4bNHM` with the plug-in above) once `jso_bndI`
   is at the H-tower; its stage premises at J's installed instance (`Vi` numerics, `hgeomLI`, `hN`, `hdeg`, OUT-C's) are
   instance facts to discharge at `jRtInst`.
2. S5 (OUT-C after its head; consume `OutWire`/`Bookends`/`Readback` on the main line).

## Session 12 (2026-12-05): S5 finding; stage numbers discharged at the installed instance; the composed statement
Base: main line merged first (`d353f5464`, clean merge of `408dc93e5`).
* **S5 FINDING (OUT-C after its head): no remaining stage obligation.** After OUT-C's head and slots (covered by
  `jcsf_sl_bound` and the define/LogUp bounds), J's OUT-C verifier runs `M`, refuses output claims, opens `A` and `H`
  (`jOutcVerify`); then the run refuses unless `ic` is empty, finishes the census, checks the joint tower and the
  trailer. The openings are `JcsOpenOutOk`, i.e. `εOutOpen` (the opening lane's OUT-C route (a)-(e), approved
  05:46Z+); `ic` and the census are used where the bound needs them (`jOutcVerify_ok`, `jrun_stages_io_S`: every
  `B_out` claim true of plane 26, no premise); the census and the tower are `hJ` (closure/tower lanes); the trailer is a
  decoder check (`decodeJointOutBytes`, consumed here for `hcanT`/`hshT` via `RunPvO.jcspo_canon_out`). `jcsOutRel`
  (verdict `b`, plane 26 at `Rp.row`) is fully bounded by `jcsc_outc_bound`; nothing after OUT-C's head enters it.
  Sol's `OutWire` is consumed (`decodeJointOutBytes`, `jOutStageGeom`); `Bookends` / `Readback*` are honest-prover
  (completeness) files and carry no soundness content for the stage terms.
* `Stages/InstJ.lean`: `jcsViJ` (W16R2's `shdP_incV` with `embFoldL`), `jcsVoJ` (U1's `shdU1_outcV` at verdict `b`),
  `jcsj_inc_deg`, `jcsj_inc_ep`, `jcsj_outc_deg`, `jcsj_outGeom` (OutWire's `jOutStageGeom` at the registered public data
  is the verifier's geometry, `rfl`), **`jcsj_hIn`**, **`jcsj_hOut`**: the endpoint's exact `hIn`/`hOut` at the installed
  stages and the closure endpoint's blocks (`jInstJ`, `jCfgV2`, `F.fH`, `M` size 23, `jcBlkJH`/`jcQbJH`), every stage
  number discharged (list in the module header; `dmax = 4`/`5`, `emax = 2`/`12`), `hcanT` from `jDecIn`
  (`jcsr_canon_in`), `hcanT`/`hshT` OUT-C from `decodeJointOutBytes`, `hfitT` (`jcInst_hfitBH`), block facts from the
  closure lane's lemmas. Fixtures `jcsj_lead_lt_one` (both installed bounds' leading terms < 1 at `2^64`),
  `jcsj_hb_fix`.
* `Stages/KnowJ.lean`: `jcsEpsInJ`, `jcsEpsOutJ` (the two stage errors), **`jrun_knowledge_stagesJ`**:
  `jrun_knowledge_4bNHM` at the installed stages with `InSat`/`OutSat` fixed to `jcsInRel`/`jcsOutRel` at `jcX4` and
  `hIn`/`hOut` DISCHARGED. Named: `hopenIn`, `hopenOut`, `hcl`, `hb`, `hPV`, `hPvO`, `hVV`, decoder equations `hdI`,
  `hRo`, `hhdr`, `hinI` (`rfl` at `jRtInst`), `hn0I`/`hn0O`, budgets; `EpOkP` open.
* Commits `b977df376` (InstJ, KnowJ), `5c25de4c1` (root import lines only). Gate j7s-g22 on `5c25de4c1`: PASSED (advisory
  skipped), NONVACUITY OK 202 owned typed witnesses, AXIOMS OK 933 modules / 37,576 declarations, only standard
  axioms; output SHA-256 9e5da2dc2d860e7e6493587385c662abe006063f351fe8f7b3d79bc25d02b2ba. Name scan: all 13 new names
  occur once.

## Session 12, continued: both opening premises discharged in the composed statement
* `3b78f8af3` adds `Stages/KnowJO.lean`, `0b0eb2318` root import only; `d3bee23aa` merges `claude/lean-j7-fourcut` at
  `751c0ad30`. Gate j7s-g23 on `d3bee23aa`: PASSED, NONVACUITY OK 214, AXIOMS OK 945 modules / 37,699 declarations,
  standard axioms; output SHA-256 d40e9d9a34495d3c206a8bdc93511409c1e4e32b9539fcf01c435a3ad58c2416.
  `jcsPJ`, `jcsGsJ`, `jcsIcJ` (the installed IN-C contract, `shdP_Iin`), `jcsj_sqs`, `jcsj_pH_rows`, `jcsj_Ic_nums`,
  `jcsj_Ic_pcs`, `jcsj_openIn` (`jso_bndIH` with every instance premise discharged; `hcanXT` by `jso_canonX_in`),
  **`jrun_knowledge_stagesJO`** (`εInOpen := jsoEpsIn qI`; named added `hep`, `hsq`, `hlen`, `hq102`).
* `b744e05e1` adds `Stages/KnowJF.lean`, `3d799cb42` root import only. Gate j7s-g24 on `3d799cb42`: PASSED, NONVACUITY OK 215,
  AXIOMS OK 946 modules / 37,713 declarations, standard axioms; output SHA-256
  0395710dd3d22d1bbb83478e75b6ad8c1971ef6654bbedcba2c981a7ee91723f. Name scan: all 10 new names occur once. `jcsPAO`, `jcsPHO` (OUT-C's
  `A`/`H` contracts: `rcPcsAt` at the verifier's `pcsVerify`), `jcsPOJ` (OUT-C's profile part, U1's claim counts 29/10),
  `jcsj_PAO_rows` (76), `jcsj_PHO_rows` (38), `jcsj_Oc_pcs`, `jcsj_PO_sqs`, `jcsj_outGroups` (decoded group counts from
  `decodeJointOutBytes`), `jcsj_openOut` (`jso_bndO` with every instance premise discharged; `hsqT` by
  `StageOpen.SqO.jso_preSq26` with the IN-C count `hin` and the block count 1091, `jcInst_blkCountH`),
  **`jrun_knowledge_stagesJF`**: the endpoint with `hIn`, `hOut` AND both opening premises discharged; errors
  `jcsEpsInJ … (jsoEpsIn qI)` and `jcsEpsOutJ … (jsoEpsOut qO)`. Named: `hcl`, `hb`, `hep`, `hPV`, `hPvO`, `hVV`,
  decoder equations `hdI`, `hRo`, `hhdr`, `hinI`, header fits `hsq`, `hlen`, `hsqO`, `hlenO`, budget ranges `hq102`,
  `hq102O`, free positions; the closure lane's `hJ`, `hFirst`, `hLater`, `f`; `EpOkP` open.
* KERNEL LESSON: `rw [hcard, ZMod.card]` (modulus left to unification) at `Fintype.card GF` exceeded 32 GiB in the
  kernel; `have hgP : Fintype.card GF = gP := ZMod.card gP; rw [hcard, hgP]` checks in seconds. Also: a `have`-bound
  structure (`have hOo := shdU1_Oout …`) hides its data fields (`hOo.nA` is not `29`); use the term for data fields.

## Remaining work order (start here next session)
1. The closure lane's run-level Fiat-Shamir design (approved 06:21Z) will ask this lane for the define/LogUp draw
   window cores behind `jcsst_hIn_of` / `jcsst_hOut_of` (`RunFSJ`/`RunFSO`'s `jcsf_*_defs_bound`, `jcsf_*_lk_bound`);
   keep `q` a parameter.
2. Optional: discharge the header-size fits (`hsq`, `hlen`, `hsqO`, `hlenO`) from the closure lane's `hRtL`/`hRtS`
   if the numbers allow (they do not directly: `26·1091 > 28210`).
