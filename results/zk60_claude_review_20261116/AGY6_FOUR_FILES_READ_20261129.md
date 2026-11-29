# Reading C: the four files the first reading did not read in substance (2026-11-29)

Independent second reading, read-only, of the branch agy/lean-w16r2-shield-run at ff2073acb: the branch's RunW16Hal.lean, RunBlkU1Doom.lean, RunStgShieldU1InAlg.lean, RunStgShieldU1OutAlg.lean, and the branch's RunW16ExtractClose.lean only where those are used. Nothing was built or compiled; type-checking is taken from the author's report.

## Verdicts
1. Headers, main theorems, hypotheses discharged: stands with a limit (the stage-slot hypotheses hS0/hS1 and hterm stay open in these files, and their discharge further up was not followed).
2. Vacuity: stands. None found in the parts read (listed under "not covered").
3. Numeric statements: stands with a limit. These files prove no probability bound. The count bound 80 * 451 is the R13 figure, loose for W16R2 (finding 1).
4. Uses of decide: stands. 13 tactic uses. Each decides a fact about a named profile definition or a typed list; none hides a parameter change (finding 4).
5. Long placeholder runs and deep projections: stands. In 7 sampled proofs the statement is the one the docstring describes.

## Findings, most serious first
1. A per-slot draw bound is copied from R13 and is loose for W16R2. The branch's RunBlkU1Doom.lean 829 proves `shieldDraws_u1_le_451` (every slot below 23 has at most 451 draws) by decide. The W16R2 list (main tree BlockInstW16Shield.lean 41-42) has a maximum of 39 and a total of 426; 451 is the R13 total (ExecBlockR13.lean 403). The bound feeds the squeeze kinds' budget n*e <= 80*451 = 36,080 (RunBlkU1Doom.lean 853-855, 881-883, 911-913, 926-929; the kinds' parameters `80 (80 * 451)` at RunW16Hal.lean 669-687 and RunBlkU1Doom.lean 72-90). The largest actual n*e is 39*80 = 3,120, so the budget is about 11.6 times the need. This is sound, being an upper bound, but it is an R13 constant in a W16R2 statement. Not determined: whether the run's error budget (eb_bud_w16u1, outside these files) inherits the factor. Reading that budget's definition would settle it.
2. The generic opening theorems drop the geometry's conditions. RunW16Hal.lean 1403-1520 (rh_blk_opAG_seg), 1547 (rh_blk_opHG_seg) and 1524/1678 take only `0 < g.Q` and `(g.Q+3)/4 = g.mI`, not OGeo.Ok. W16R2 cannot meet OGeo.Ok: its column term is 2^-113, and Ok asks for 2^-126 (main tree RunOpenGeo.lean 93-99; the branch's RunW16Kinds.lean 48-53 adds OkW with 113). The theorems are correct as stated. Any radius or error claim must therefore come from OkW wherever these are used, which I did not follow beyond RunW16ExtractClose.lean 573/503/537.
3. Six public theorems in RunW16Hal.lean are not used anywhere in the branch: rh_hal_opBW 157, rh_hal_MW 219, stg_hal_doomW 936, bnd_hsl_evB_of_argsW 1334, rh_blk_opAG 1524, rh_blk_opHG 1678. Their hypotheses carry no weight in the top theorem.
4. The decide uses, listed by script:
   - RunBlkU1Doom.lean 829: each slot's draws are at most 451, over the shieldDraws definition.
   - RunBlkU1Doom.lean 940 and 971: (w16r2RelKs 0) is sorted.
   - RunBlkU1Doom.lean 941: [21, 22] is sorted (a literal list).
   - RunBlkU1Doom.lean 952: (w16r2RelKs 1) is sorted.
   - RunBlkU1Doom.lean 958-960: 5 is in w16r2RelKs 2, 5 is in w16r2RelKs 3, and 11 is in w16r2RelKs 2.
   - RunStgShieldU1InAlg.lean 483, 491, 656, 664, 1188: 0 < ogStage.lc. This is the hlc/hlc0 argument of stgTabK_priv_cptS (RunStgShieldIncTab.lean 148) and ssh_inc0_Φ_tok (RunStgShieldInX.lean 59-62).
   - There are none in RunW16Hal.lean or RunStgShieldU1OutAlg.lean. The other 18 matches of the word are the Boolean `decide (ctlPos P t = 1)` in the hcq hypotheses (RunStgShieldU1InAlg.lean 266, 340, 420, ...).

   Each decides over a named definition (shieldDraws, w16r2RelKs, ogStage), so a change to that definition would be re-checked. Two lists are typed as literals rather than derived: the I/O slots [21, 22] (RunBlkU1Doom.lean 784, 941; the same as ks in RunBlkWireDoom.lean 85) and the h0 list [(2,5),(3,5),(2,11)] (RunBlkU1Doom.lean 803-805, documented as w16r2RelKs 2 = [5, 11] and 3 = [5], which matches main tree CoverW16Target.lean 204-205). Not determined: whether adding a slot to w16r2RelKs 2 or 3 would break the membership proof in RunBlkU1Alive.lean (after 1660) or pass silently. Reading that branch of the proof settles it.
5. The boundary geometry is typed as literals, but it is tied to ogW16. RunStgShieldU1InAlg.lean 53, 105, 170 and RunStgShieldU1OutAlg.lean 39 write `14 15 280 8052` rather than ogW16's fields. The plane identities take hypotheses `(D.opX _).h = 15 ∧ .lc = 14 ∧ .Q = 280 ∧ .e = 8052` (RunBlkU1Doom.lean 1116-1117, 1139, 1227, 1256). These are discharged by rfl from rkW16 = rkAt ogW16 (RunW16Kinds.lean 392; RunBlkU1RkD.lean 866-878), so a change of ogW16 would break the build rather than pass silently. Q = 280 matches the Rust (private_block/run.rs 178; w16r2_tests.rs 4039-4040, which also gives rows 2504/2606 = the dXof literals at RunBlkU1Doom.lean 440, 725). 8052 and h = 15 do not occur as literals in the Rust I searched. Not traced.
6. The radius fact is proved three times: bin_radius_w16 (RunStgShieldU1InAlg.lean 39, private, 2*8052 < 2^15 - (2^14 + 280 - 1), that is 16,104 < 16,105, by norm_num), a private twin in RunW16Kinds.lean 44, and main tree w16r2_unique_radius (BlockJoinGF.lean 133). They agree.
7. RunBlkU1Doom.lean re-declares as private four theorems that RunW16Hal.lean declares publicly with the same names and statements: rd_some_sqW 102/659, rd_defB_someW 111/740, rd_luB_someW 141/769, rd_cover_of_sqW 160/787. Both files are imported together by RunStgShieldU1Run, RunBlkU1Alive and RunShieldU1OpenShell. Because the copies are private there is no public clash. This is duplication only.
8. shd_inSat_of_goodK_w16 (RunStgShieldU1InAlg.lean 384-392) takes `hP : P.Valid` and does not use it (`have _ := hP`). That is a harmless extra assumption.
9. A literal instance that is harmless: rdBlkU1B_shield passes `shieldU1_draws_21 0 0` / `_22 0 0` (RunBlkU1Doom.lean 450, 496, 501; 768). The bound nD(cfgU1 cnA cnM) <= draws 21/22 does not depend on cnA and cnM (RunBlkU1Spec.lean 221-226).

## Item 1 detail: headers, main theorems, discharge
- **RunW16Hal (header 1-25):** W16R2 twins of the alive, doom-cover, wire and opening theorems.
  - ra_hal_slBW 457 (slot kind alive): assumes hterm, hS0 (part 0) and hS1 (part Lb+1). Its only use, shdU1_inst_KslW_al (RunBlkU1Alive.lean 1950-1970), still takes hS0/hS1 as hypotheses.
  - stg_hal_doomVW 987 (stage doom gives a doomed entrant): the hS0/hR0/hL0/hS1/hR1/hL1 shape equations are supplied at RunStgShieldU1Run.lean 1351/1809.
  - wr_hsemW 1090 (claims and masks true on non-doomed runs): hAH, hX, hMW are discharged by rx_parts_AHGW/MGW at RunW16ExtractClose.lean 874-900, except that the boundary part hX1 comes from that theorem's own hypotheses.
  - rh_blk_opAG_seg/opHG_seg/M_seg (finding 2).
- **RunBlkU1Doom (header 1-10):**
  - rd_blk_doomBW 209: block not on its relation gives a doomed entrant at part k+1. Its proof passes Op and Cl := True to block_doom_w16, which is benign: RunChainCover.lean 264-280 never uses Op or Cl in its conclusion.
  - rd_hdblkU1B 378: its hlink hypothesis (a bundle per accepted run) is discharged by shdU1_hblk (RunBlkU1Alive.lean 1573-1641) through ShieldU1BlkRunData (529-579, a Prop with one existential, built there from ShieldU1RunAtD, BlkLists and ShieldU1BlkIO_D).
  - shdU1_hblkIO 1314: the block I/O tie holds by construction, because Xin/Xout are the extracted boundary planes k and k+1, so adjacent blocks share a plane.
  - blkLists_u1_rkSqOk 917 (squeeze certificates).
- **RunStgShieldU1InAlg (1-24):**
  - shd_inSat_rd_w16 1194 (InSat at an alive reading).
  - shd_hdinX_gen_w16 1278 (not InSat gives stage IN-C doom): hpl is discharged by epxIOEW_hpl, and hXI and the numeric facts by shdN_* (RunStgShieldU1Run.lean 1753-1800). hVV (P.V = 131072) is passed from that file's hypotheses; not followed.
  - shd_inc_qt_w16 736; shd_hLuStg_w16 67.
- **RunStgShieldU1OutAlg (1-16):**
  - shd_outc_sat_rd_w16 276 (OutCSat on B_out's verdict row).
  - shd_outc_doomAt_w16 361: htie is discharged by bndPlanesW_tau and hIOl/hIO by vwLoc_csIOO_w16/ssh_hIOOm (RunStgShieldU1Run.lean 1312-1349).

No hypothesis was found that restates its conclusion.

## Item 3 detail: numbers in these files
None of these files proves a probability bound; BadEvW16 and its bound are in RunW16ExtractClose.lean 1619-1643.
- Degree bound e <= 80: proved in the main tree (algSp_dg BlockAlgInst.lean 283, helperU1_dg BlockW16U1Help.lean 459).
- Draw bound 451: decided over a literal list (finding 1).
- LogUp budget eL = 2^26 and n*e <= 3*2^26: from he_u1, a cardinality count (BlockW16U1LookBase.lean 298).
- Stage budgets shdP_eI = 2^19 and shdP_eO = 2^16: definitions typed as literals in RunStgShieldLu.lean 47-50, reused from R13. The bounds shdP_eI <= 2^26, 15*shdP_eI <= 3*2^26 and shdP_eO <= 2^26 are restated in RunStgShieldU1InAlg.lean 72-75.
- Field size: hcard 78 < |K| is a hypothesis.
- Radius: 16,104 < 16,105 (finding 6).

## Item 5 detail: sampled proofs (statement against docstring)
All seven match their docstrings:
- RunBlkU1Doom.lean 1314-1338: the 11-deep projection at 1325 is the 12th conjunct, dPos = dPos0, of 651-663.
- RunBlkU1Doom.lean 363-375: 38 bundle fields are passed to rd_blk_doomBW.
- RunBlkU1Doom.lean 667-673: projections .2.2.1 and .2.2.2.1 give logCols = 14 and endpointLogN = 14.
- RunStgShieldU1InAlg.lean 776-786: the 8 projections follow the 8 conjuncts of 425-430 in order.
- RunStgShieldU1InAlg.lean 1194-1273.
- RunStgShieldU1OutAlg.lean 276-357.
- RunW16Hal.lean 1403-1520, a 30-field destructure at 1428-1429: the root positions +5, +12 and +8 agree with rx_dblkG_pos 64-69.

## Not covered
- RunW16Hal.lean 160-380, 520-640, 840-930 and 1256-1380 were read for signatures only.
- RunBlkU1Doom.lean 120-170.
- RunStgShieldU1InAlg.lean 560-735 and 840-1125 were read for declarations only.
- No line-by-line comparison with the R13 twin files.
- No trace of 8052 or h = 15 to the Rust.
- The discharge of hS0/hS1/hterm and hX1 further up the branch was not followed.
- Whether the error budget uses 80*451.
