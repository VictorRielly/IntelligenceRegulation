# ZK-D2 lane record: `D2` of piece [D] (`ZkSAsm.DPartA.D2`), J v2

Branch `claude/seal-zkd2` (from `claude/seal-zkd` @ 11cc24f95, merged `claude/seal-zk` record 06c40c31c).
Files owned: `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkSD2*.lean`, this record, untracked `drafts/`.

## Target

`D2 W v verdict s : ShdSegL2Data GF shdP_K (AdmissibleFor R verdict) (JNativeL1Coins ..) (JNativeL1View ..)
(D1 W v verdict).view (shdSegKind s) (shdSegHosts (astHostCoeffs (hdOf W v)) s) shdP_U 7 (shdP_L2Spec s) (astQs s)`,
with `astQs s = 256`. J's block slots are `W16R2.shieldSlots = R13.shieldSlots` (`JRunInst.jPk_slots`), so
`shdP_L2Spec` is J's geometry.

## Field inventory (value at S, source, status)

| field | value at S | source | status |
|---|---|---|---|
| `hd`, `hdc` | slot degree bounds | `shdP_L2_slot_bounds` | done (`segL2`) |
| `c` | `toK` of slot t's CFS challenge `slotC` (after the define draws and `pb-slot`) | reader from `v` | public half done (`SegPub.spec` takes `cs`); reader open |
| `hc` | `c t ≠ 0` | code refusal `slotProve`: `(slotC ..).isZero` (HonestClassifyBlock.lean:139); `toK_ne_zero` | done given `isZero = false` |
| `ρ` | `vecK` of the slot's sumcheck challenges (`ρ ‖ e`; `e ∉ {0,1}` also code-checked, line 141) | reader | public half done; reader open |
| `θ` | `toK` of the mask opener's `θ` squeeze (`maskProveR`, `mTheta`) | reader | public half done; reader open |
| `P` | `mPub256 s fs θ rs idx`: `G_512`, pads after `L_s`, weights of the code functionals, ALL 256 drawn points (repeats kept) | `segMOpenPub` fields | done |
| `hm`, `hmF`, `hy`, `hsum`, `hpad` | | `shdP_M_pub_facts` (pad lemma at ANY sample map) | done |
| `hW`, `hlay` | | `segMOpenPub_hW/_hlay`, `slotAcc_codeFuns_hW_hlay` at the geometry carrier `specBP s` | done (`CodeFsAt.spec`, draft, gate pending) |
| `w` | `segMaskW s` | | done |
| `f` | J's installed slot polynomial (`ConcreteSlots.slotPolynomial`; = legacy `slotPolyK` off the selected lane, `LoopArithJ.slotPolynomial_none_eq`; selected lane: J plane terminal, `PlaneTermJ`) at the tables of the input and the Level-1 coins | | OPEN |
| `hf`, `hstd` | individual degree; standalone cube sums 0 | `IncSlotsJ.inc_legacy_facts`, `OutcSlotsJ.outc_sa_maskArith`, `BlkSlotsJ.blk_sa_maskArith`, under the code-checked α guards (D66(3)) | OPEN |
| `hsumH` | host identity | `SlotKindsJ.host_maskArith`, `BlkHostJ` | OPEN |
| `T`, `hterm` | slot terminal formula on the claims read off `D1.view` (endpoint view: Sol's; tower view: `withEp_view`, rfl) | sumcheck terminal identity (precedent `incU1SlotPolyK_at_vecK_eq_fromView`) | OPEN (largest) |

## Audit requirements, stated

1. **Every `v` and verdict.** `segPick good act` is the actual data where the answer-vector condition `good`
   holds and `segIdle` elsewhere (`c = 1`, `ρ = 0`, `θ = 0`, zero weights, so `hlay` is `0 = mfComb 0 .. = 0`;
   `f = 0`, `T = 0`). Neither needs an element of `Dt`, so verdicts with no admissible input are covered
   (`nonVacuity`: idle data over `Empty`). At refused `v` the build ignores the views (the refusal lane's
   `model_refused_at`).
2. **Fixed count 256.** The deployed opener `LeafRuleProver.maskProveR` maps over ALL 256 drawn indices with no
   deduplication; `mPub256` has one point per drawn index, `x q = 7·ω₁₂^(idx q)`, so `qOpen = 256 = astQs s` is the
   deployed opening at EVERY `v`, repeated indices included. `hpad` holds at any index map
   (`shdP_M_pub_facts`' pad lemma takes any `smp : Fin q → Fin 4096`, `q ≤ 256`). Failure control
   `nonVacuity_discriminates`: the W16R2 deduplicated count at 256 repeats of one index is 1, not 256.
3. **No x-dependent refusal.** `good` will hold only code-checked answer-vector conditions: slot challenges not
   zero, extension challenges not in `{0, 1}`, the α guards (`incAlphaBad`, `outcAlphaBad`, `jBlkTabBad`). The
   input half's facts must hold at EVERY admissible input under `good`.

## Gates and commits

- szkd2-b0: base build green (5791 jobs).
- szkd2-g1 PASSED: `ZkSD2Pub.lean` (510 L); 2444 sources, AXIOMS OK 2360 modules / 70394 decls standard 3,
  NONVACUITY OK 1627. Interfaces: `mPub256` (+ `_y _π _Wre _Wim _x _hy _hsum _hpad _hW _hlay`), `CodeFsAt`,
  `CodeFsAt.ofSlotAcc`, `SegPub`, `SegPub.ofCode`, `SegPub.idle`, `SegInp`, `SegInp.idle`, `segL2`, `segL2_view`
  (rfl), `segIdle`, `segPick` (`_pos`, `_neg`), `d2Fam`, `d2A` (exact `ZkSDAsm.dPartA_of` `D2` type).

- szkd2-g2 PASSED: `ZkSD2Code.lean` (246 L); 2445 sources, AXIOMS OK 2361 modules / 70418 decls standard 3,
  NONVACUITY OK 1628. Interfaces: `slotKindOf`, `specBP` (`_kind`, `_slotShape`), `shdSegHosts_lt`, `specDfs`
  (`_hosted`), `specTerms`, `specFs` (`_terms`), `CodeFsAt.spec` (`_fs`), `slotC_toK_ne_zero`, `SegPub.spec`
  (`_P`: `mPub256 s (specFs s ν cs rhos) θ rs idx`). The block `α` guard: `BlkTabBridgeJ.blkU1AlphaBad_false_of_tab`
  turns the code check `jBlkTabBad = false` into the legacy guard the block arithmetic carries.

- szkd2-b1 (session 2): merged `claude/seal-zkd` @ 736df202d (root imports: kept both); build of the merged tower
  modules and own modules green (4965 jobs).
- szkd2-g3 (session 2): `ZkSD2Acc.lean` (slot checks of an accepted owned slot loop), `ZkSD2Stg.lean` (per-stage:
  IN-C, block, OUT-C), `ZkSD2Run.lean` (whole run from `jAccepts`). Interfaces: `ZkSD2Acc.slotCPos`, `slotRPos`,
  `slotRhoFull`, `SlotChecks` (`c_ne`, `e_ok`, `c_canon_ne`), `ownedSlotStep_some`, `ownedSlots_some`;
  `ZkSD2Stg.slotChecks_of_stgSame`, `incHeadCh`, `incSlotBase`, `jIncGen_some`, `blkBga`, `blkSlotBase`,
  `jBlkGen_some`, `outcHeadCh`, `outcSlotBase`, `jOutcGen_some`; `ZkSD2Run.chain_some`, `tailOf_some`, `tail_some`,
  **`jAccepts_checks`** (every code-checked condition of D2 from `jAccepts .. v`: IN-C `incAlphaBad = false` + 4 slot
  checks, every block `shieldBad .. k (blkBga ..) = false` + 23 slot checks, OUT-C `outcAlphaBad = false` + 8 slot
  checks, at every admissible `x` and coins). So `good v := jAccepts .. v` needs NO added condition: NO FINDING.

- szkd2-g3 commits: proof `c0d5e427a`, root import `5faefd1cd` (git diff empty).
- szkd2-g4 (session 2): `ZkSD2Fun.lean` (`termsK`, `fwtK`, `fwt_termsK`, `sum_get_map`, `sum_fin_map`,
  **`mPub256_congr_terms`**: equal `termsK` lists give equal `mPub256`, values ignored) and `ZkSD2Rd.lean` (`segBlk`,
  `segP`, `segSlot0`, `segSlotPos`, `segCs`, `segRhos`, `segP_slotN` (decide: J's slot variable counts are
  `shdP_L2Spec`'s), `segRhos_length`, **`segChecks`**, **`segCs_ok`**, `segMaskBase`, `segTheta`, `segRs`, `segSq`,
  `segIdx`, `segPubAt` (`_P`), **`pubOfAcc`**).

- szkd2-g5 (session 3) PASSED (2373 modules, NONVACUITY OK 1638): `ZkSD2Def.lean` (473 L). Commits `a77ff069c`
  (proof) + `72959dda2` (root import), `git diff` empty. Interfaces: `slotDr`, `loopDr`, `loopHist`, **`DefOk`**,
  `ownedSlotStep_def`, **`ownedSlots_def`**, `jIncGen_def`, `jBlkGen_def`, `jOutcGen_def` (at the configuration's OWN
  parameters `C.input.bp (incCtx ..)`, `C.middle k`, `C.output.bp`, not the `StgSame` twins), **`jAccepts_defs`**
  (`jAccepts .. v` gives `DefOk` at all `4 + 26·23 + 8` slots), `loopDf` / `loopDf_spec` (each slot's definition as a
  function of `v`: `define` on the history of the earlier slots' v-read draws). NO FINDING: `define` success is a
  consequence of `jAccepts`, and the history holds only draws.
- szkd2-g6 (session 3) PASSED (2374 modules, NONVACUITY OK 1639), commits `073025483` + `d3d068432` (root import),
  `git diff` empty: `ZkSD2InC.lean` (299 L; IN-C slot arithmetic at J's own parameters). The watch item is met by a
  GENERIC bridge: `IncV.bp` carries the verifier's `maskVerify` / `pcsVerify` (so J's rule-`lr` IN-C slot parameters
  are NOT equal to `shdVi`'s; a direct `rfl` timed out at whnf, as the hazard predicts). `withV B mv pv` replaces only
  those two fields; `draws/define/slotD/slotN/stgPrivVals/slotPolyK/slotPolynomial_withV` (generic `rfl` / induction:
  none reads them); `incV_bp_withV` (two `IncV`s with equal `pub`, `geo`, `blk` have equal `bp` up to `withV`; proved
  by destructuring the records, no concrete record unfolded); one-sided normal forms `incVR_*_nf` / `incV_*_nf`;
  `jIn_premises` (J's IN-C verifier has `shdVi`'s `pub`/`geo`/`blk` at the config pin `hEmbFold`). Generic over `V`:
  **`v_unsel_facts`** (slots 0, 2, 3), **`v_slot1_facts`** (slot 1 at a plane with `PlaneIsEmb` + fit and a canonical
  pair, via `inc_slot1_poly_eq` / `inc_slot1_arith` at the ghost randomness), `v_slotND` (= `shdP_L2Spec 0`).

- szkd2-g7 (session 3) PASSED (2375 modules, NONVACUITY OK 1640), commits `992a00353` + `fe4529af4` (root import),
  `git diff` empty: `ZkSD2BlkV.lean` (block bridge): `jNoLeg_withV` (generic), `covParamsW16R_withV`,
  `shdU1_Pk0R_withV` (branch by branch, generic over the option values), **`jPkR_withV`**: `jPkR lr .. k =
  withV (jNoLeg (shdU1_Pk0 .. k)) (maskFieldR lr tag 23) (pcsFieldR lr tag covRowsW16)`.

- szkd2-g8 (session 4) PASSED (2374 modules, AXIOMS OK 70697 decls, NONVACUITY OK 1641), commits `4958da047` (proof)
  + `430365ea9` (root import), `git diff` empty: `ZkSD2IncF.lean` (segment 0's input half `f`, `hf`, `hstd`,
  `hsumH`). AUDIT CHECK met, NO FINDING: the Level-1 pair coins `ω₁.2.1.2.1 : Fin sites → GF × GF` become canonical
  `Fp2` words through `pairToFp2`, so `PairsCanon` holds at EVERY coin (`pairsCanon_L1`); the coin space is not
  restricted. The run's IN-C cursor starts at the prepared source's start (`Bookends.freshJState`), and the take at
  `(.inC, .output)` returns the site-`0` pair (`incPair_take`), so `incPairL1 ω₁ := pairsL1 ω₁ 0`. Interfaces:
  `pairsL1`, `incPairL1` (`_canon`), `srcL1`, `pairsCanon_L1`, `incPair_take`, `incCfg`, `incChU`, `incBp`, `incEl`,
  `incB0`, `incDfU`, `incTraj`, `incPlaneL1` (`_emb`), `incRndL1` (Level-2 slot fixed to a parameter `l2₀`: it feeds
  only the `M` fields), `incAsgL1`, `incPolyL1`, **`incPolyL1_facts`**, `incN_eq`, **`incFL1`** (cast to
  `shdP_L2Spec 0`), `seg0_kind`, **`incFL1_facts`**, **`incFL1_hsumH`**, `admOf`, `verdictOf_admOf`,
  **`inc_premises_of_jAccepts`**. Premise `hPins : JConfigPinsS R cfg` (public pins; satisfiable at the deployed
  configuration, `FinSl9`'s non-vacuity).

- szkd2-g9 (session 4) PASSED (2375 modules, AXIOMS OK 70710 decls, NONVACUITY OK 1642), commits `37b83d3d1` (proof)
  + `0c546a74f` (root import), `git diff` empty: `ZkSD2BlkF.lean`: `pJV` (normal form `withV (jNoLeg (shdU1_blkParams ..))
  ..`; `define_pJV`, `slotD_pJV`, `slotN_pJV` by `rfl`), **`blk_unsel_facts`** (generic), `blk_lt`, `jMid_eq` (`rfl`),
  **`jMid_withV`** (`jPkR_withV`, then `shdU1_Pk0_eq_blkParams` at `R` after `P.statement = R`), **`jMid_endpointLogN`**
  (= 14: the plan's check), **`jBlk_unsel_facts`** (IndDegLE at every unselected slot; cube sum 0 at 3, 19, 20 under the
  code guard `jBlkTabBad R k bga = false`, through `blkU1AlphaBad_false_of_tab`). NO FINDING.
- szkd2-g10 (session 4): `ZkSD2BlkG.lean` (block objects at every input and Level-1 coin: `blkSeg`, `blkSeg_ns`,
  `segP_segOf`, `segP_slotD` (decide), `drL1`, `pairAt`, `blkW`, `blkBgaU`, `blkB0`, `blkHistU`, `blkDfU`,
  `blkPlaneL1`, `blkPolyL1`, `blkN_eq`, `blkD_eq`, `blkBga_canon`, **`blkPolyL1_unsel`**) PASSED (2376 modules,
  AXIOMS OK 70734 decls, NONVACUITY OK 1643), commits `8867a1586` (proof) + `517121408` (root import), `git diff` empty.

- szkd2-g11 (session 5) PASSED (2377 modules, AXIOMS OK 70767 decls, NONVACUITY OK 1644), commits `2d3092019` (proof)
  + `3a48cfca1` (root import), `git diff` empty: `ZkSD2BlkH.lean` (block premises and HOST slots 2, 14-18).
  **`blk_premises_of_jAccepts`** (block guard `shieldBad .. = false` and `DefOk` at all 23 slots, every block, from
  `jAccepts .. v` at every verdict with an admissible input); `mid_vd`, `blkDfU_vd` (J's block parameters and the
  answer-read definitions do not depend on the verdict: `dInstStatic` changes only `verdict`, `H`, `tokenRoot`);
  `mid_define`; generic `mkRecs`, `histOf_mkRecs`, `spSum_take`, **`host_cube_legacy`** (legacy
  `blkU1_host_cubeSum_eq_hosted` on the records of the answer-read draws, hosted sums identified with the hosted slots'
  own polynomials through `blkPoly_eq_polyS`), **`blk_host_cube`** (normal form `pJV`), **`jBlk_host_cube`** (J's own
  parameters, code guard); `loopDr_take`, `loopDr_getD`, `blkHistU_eq`, `blkDfU_spec`, **`blkPolyL1_host`**;
  **`νBlkOf cfg u`** (host coefficients read from the answers, verdict-free: `blkDfU cfg 0`), **`blkFL1`** (block segment
  `f`, cast to `shdP_L2Spec (k + 1)`), **`blkFL1_hsumH`** (via the legacy `blkU1_hosted_align`, at any `hc` with
  `hc.νBlk = νBlkOf cfg u`: a definitional pin of `D2`'s free `hdOf`, rfl at assembly). NO FINDING.
- szkd2-g12 (session 5) PASSED (2378 modules, AXIOMS OK 70780 decls, NONVACUITY OK 1645), commits `050b31300` (proof)
  + `513710abb` (root import), `git diff` empty: `ZkSD2BlkS.lean` (block SELECTED slots 21, 22 and the block `hf` / `hstd`): generic
  `blk_io21_facts` / `blk_io22_facts` (through `BlkIoJ.io_poly_eq`, the plane bridge; legacy `blkU1_slot21/22_cubeSum`
  on the ghost boundary table), **`jBlk_io_facts`**, `pairAt_canon` (EVERY Level-1 coin), `blkPlane_in` / `blkPlane_out`
  (the lane plane holds the block's input / output state at every input: `BlkIoWireJ.planeIsOut_site`),
  **`blkPolyL1_io`**, `indDeg_castN`, `kind_sa`, **`blkFL1_facts`** (`hf` and `hstd` of every block segment). The tower
  lane's merge was not needed (the selection at slots 21, 22 is the public `Blk.selected`). NO FINDING.
- szkd2-g13 (session 5) PASSED (2379 modules, AXIOMS OK 70793 decls, NONVACUITY OK 1646), commits `58965fa53` (proof)
  + `b08cfc452` (root import), `git diff` empty: `ZkSD2OutV.lean`: **`outcV_bp_withV`** (generic, by destructuring;
  `OutcV.bp` does not read `bd`, `stageIndex`, `bVerify`), `jOutV_eq`, `outcVR_*_nf` / `outcV_*_nf`, **`jOut_bp_withV`**
  (`(shieldConfigR lrV2 P).output.bp = withV (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp ..`),
  `jOut_bLogN` (= 14). No OUT-C `bp` defeq is asked. NO FINDING.
- szkd2-g14 (session 6) PASSED (2380 modules, AXIOMS OK 70835 decls, NONVACUITY OK 1647), commits `cf70e36b5` (proof)
  + `f58edd5c5` (root import), `git diff` empty: `ZkSD2OutF.lean` (segment 27, OUT-C input half). Generic over an
  `OutcV` with the legacy public data (`vO_bp`, one-sided): `vO_slot0` (selected; `outc_slot0_poly_eq` on the ghost
  boundary table), `vO_priv` (1, 3: cube sum `outcPrivSum`), `vO_slot2` / `vO_slot4` (hosts: draw 5 / draw 14 times
  the hosted private sum), `vO_sa` (5, 6, 7); the guard `outcAlphaBad = false` gives `halphaNe` (`outcAlpha_ne_u8K`).
  Objects: `outChU`, `outB0`, `outBp`, `outHistU`, `outDfU`, `outWit` (`outcWitness_of_adm R hOut e.1`, `outWit_v`:
  `v = vd`), `outRndL1 = (drL1 ..).output`, `outAsgL1` (legacy `outcCsL`), `outPlaneL1`, `outPolyL1` (pair
  `pairAt ω₁ .outC (jOutcSel t)`), `jOut_log`, `outV_premises`. **Check met, NO FINDING**: `νOut2Of u`, `νOut4Of u`
  read draws 5 / 14 of slots 2 / 4 at the fixed schedule `cCfg.output.bp`; `outDr_fixed` (StgSame) shows J's draws sit
  there at EVERY verdict. `outPolyL1_facts`; segment: `segP_27`, `outN_eq`, `outD_eq`, `out_kind_sa`, `out_kind_host`,
  `out_hosts`, **`outFL1`**, **`outFL1_facts`** (hf, hstd), **`outFL1_hsumH`** (any `hc` with `hc.νOut₂ = νOut2Of u`,
  `hc.νOut₄ = νOut4Of u`), **`out_premises_of_jAccepts`**.
- szkd2-g15 (session 6) PASSED (2381 modules, AXIOMS OK 70843 decls, NONVACUITY OK 1648), commits `b865cf69c` (proof)
  + `66360e651` (root import), `git diff` empty: `ZkSD2RdO.lean` (T/hterm first lemma, endpoints): `outcCsL_l2`, `incCsL_l2` (the legacy
  readers do not read the Level-2 `M` coins, `rfl`), `outcCsL_stmt` (statement congruence by `subst`),
  **`jOutAssign_run`**, **`jInAssign_run`** (J's run readers at `dSampleStatic .. x cs` = the input half's readers at
  every `ω₁` with `ω₁.1 = cs.1.1.1`; IN-C off `.out`).
- szkd2-g16 (session 6) PASSED (2382 modules, AXIOMS OK 70848 decls, NONVACUITY OK 1649), commits `464abbe44` (proof)
  + `f4f7f05d2` (root import), `git diff` empty: `ZkSD2RdB.lean`: `blkRd_stmt` (generic, `subst`), **`jBlkAssign_run`**
  (`jBlkAssign (dSampleStatic .. x cs) k hist c z = blkRdJ (blkW .. k) ((drL1 dBase l2₀ ω₁).block k)
  ((drL1 dBase l2₀ ω₁).compact k) hist c z` at `ω₁ := jL1CoinsEquiv hJ hB cs.1.1`). NO FINDING.

- szkd2-b2 (session 7): merged `claude/seal-zkd` @ `b4e73c5aa` (merge `0e64c085d`'s parent) and `sol/seal-zkb` @ `f17d1b1c6`
  (merge `0e64c085d`), both clean; build of the merged dependencies green.
- szkd2-g17 (session 7) PASSED (2517 sources, AXIOMS OK 2433 modules / 72908 decls standard 3, NONVACUITY OK, names
  OK), commits `3816d830d` (proof) + `db872e942` (root import), `git diff` empty. `ZkSD2Trm.lean` (generic, no record
  of S or v1 meets another): `selWord`, `patchOpt`, `patchSelected_eqOpt`, **`slotPolyFromViewJ`**,
  **`slotPolynomial_at_vecK`** (J's slot polynomial at `vecK .. rhoFull` = `slotPolyFromViewJ P csView sel ow ..` given
  `hcs` at the queried claims and `ow = selWord ..`), **`slotPolynomial_at_vecK_sel`** (selected lane: `= slotPolyFromViewJ
  P csView none none ..` given `hs`, `hT`, `hf : tabs.filter (lanePriv lane) = [.priv p]`, canonical terminal value,
  `hcs` OFF the lane and `csView = toK (Tm.value pair)` ON the lane; the legacy boundary table is never read, via
  `PlaneTermJ.patchSelected_eq`). `ZkSD2Pln.lean`: `l1_pairs` (rfl), `prepare_msg`, `prepare_pairs`,
  **`srcL1_eq_prepOf`**, **`dss_prepared_L1`** (`(dSampleStatic .. (admOf y) cs).prepared = srcL1 (incTraj .. vd y)
  (jL1CoinsEquiv hJ hB cs.1.1)`), **`take_pairAt`** (every successful take of a cursor agreeing with `srcL1 traj ω₁`
  returns `pairAt ω₁ stage (some lane)`), `incPairL1_eq`. NO FINDING.

- szkd2-b3 (session 8): merged `claude/seal-zkd` @ `6a94531ed` (fast-forward) and `sol/seal-zkb` @ `f92027f40` (root
  imports kept both); build of the merged dependencies green (5042 jobs).
- szkd2-g18 (session 8) PASSED (2524 sources, AXIOMS OK 2442 modules, NONVACUITY OK, names OK), commits `216e3a62b`
  (proof) + `06d56bb5c` (root import), `git diff` empty. `ZkSD2TGn.lean` (generic): `csSel`, `sel_last`,
  `terminal_exists`, **`hterm_unsel`**, **`hterm_sel`** (the selected form takes the tower law as `hlaw`, an argument
  the caller fills with the gated law). `ZkSD2TIn.lean` (segment 0): `segRhos_canon`, `v_slot1_shape`,
  `v_slot1_tabs`, **`epTot`** (`nativeEndpointsTotal .. hPins.hV ..`), `epRdOf`, **`incTv`**, **`inc_hterm`**
  (`InEpReads` off the lane, `selTermAt_inC` on it; both USED, no premise).
- szkd2-g19 (session 8) PASSED (2526 sources, AXIOMS OK 2444 modules), commits `c7d062061` + `f87a12bba` (root
  import), `git diff` empty. `ZkSD2TOu.lean` (segment 27): `vO_slot0_shape`, `vO_slot0_tabs`, **`outTv`**,
  **`out_hterm`** (`OutEpReads`, `selTermAt_outC`). `ZkSD2TBk.lean` (blocks): `blkCsV` (`blkCsA` / `blkCsH` / `0` on
  the endpoint commitments, which `readBlock` also reads as `0`), `jBlk_io_tabs` (one-sided `jMid_withV`), **`blkTv`**,
  **`blk_hterm`** (`blkClaimReadsA/H`, `selTermAt_blkIn/Out`). Every law fit as gated: NO MISMATCH, NO FINDING.
- szkd2-g20 (session 8) PASSED (2527 sources, AXIOMS OK 2445 modules), commits `f7434e575` (proof) + `57b77f083`
  (root import), `git diff` empty. `ZkSD2Asm.lean` (assembly): `blkSeg_segBlk`, `l2Fix`, `hdOfAt`, `goodAt`, `pubOfV`,
  `incInp`, `blkInp`, `outInp`, `inpCast`, `inpAt`, **`d2At`**, `d2At_pos`. **D2 READY.**

- szkd2-g21 (session 9) PASSED (5909 jobs, AXIOMS OK 2444 modules, +1 over g20), commits `4412e839b` (proof) +
  `5d5b03848` (root import), `git diff` empty. `ZkSD2BlkL2.lean` (BLK-L2, requested by the decomposition lane for
  `hdecomp_some`): `readBlock_congr`, `blkOfW_a`, `blkOfW_h`, `blkRdJ_congr`, `drL1_block_aMask` / `aProx` / `hURaw` /
  `hMask` / `hProx`, `drL1_compact` (one-sided `rfl`), `blkRdJ_drL1`, **`blkPolyL1_l2`**, **`blkFL1_l2`** (no premise
  beyond the run objects). Inventory: `blkPolyL1` reads `drL1 dBase l2 ω` only through `blkRdJ w (.block k) (.compact k)`
  = `readBlock` of `blockOfWitness`, which reads only the `a` / `h` source words: `aMask`, `aProx`, `hMask`, `hProx`,
  `hURaw` and the compact coins; `jBlkL2ToRand` installs `l2` only into the `M` fields. Reuses
  `ZkSDBRaw.taData_congr` / `thData_congr`. NO FINDING.

## Plan for the rest (session 9, replaces the session-8 list)

1. DONE (g21): BLK-L2, `ZkSD2BlkL2.blkFL1_l2` / `blkPolyL1_l2`; the session-8 watch item 3 is CLOSED (whole-polynomial
   independence of the Level-2 coins holds, unconditionally).
2. Items 1, 2 and 4 of the session-8 list are unchanged: `d2At` is done; it goes to the `DPartA` assembly.

## Plan for the rest (session 8, replaces the session-7 list)

1. DONE (g18-g20): `T` / `hterm` of all 28 segments and the assembly `d2At B hdom hsh hx0 hPins` at exactly
   `ZkSD2Pub.d2A`'s (so `DPartA.D2`'s) type, at `S := towSideAt B hdom hsh hx0`, `ep := epTot B hdom hsh hPins`,
   `hdOf := hdOfAt B`, `good := goodAt` (= `jAccepts .. (vJ B W v)`).
2. Premises of `d2At` (all public or chain-wide): the run objects, `B : BPartA ..` (piece [B]), `hdom`, `hsh` (public
   length bounds, already premises of `jAccepts`), `hx0 : Nonempty (JAdmInput R)`, `hPins : JConfigPinsS R cfg`
   (public pins; `hPins.hV` feeds `nativeEndpointsTotal`). No named law remains: `InEpReads`, `OutEpReads`,
   `selTermAt_*`, `blkClaimReadsA/H` are applied inside `inc_hterm` / `out_hterm` / `blk_hterm`.
3. Watch item for `hdecomp_some` (other lane): `f` is stated at the fixed Level-2 slot `l2Fix` in the table
   randomness; the IN-C / OUT-C readers do not read it (`ZkSD2RdO.incCsL_l2` / `outcCsL_l2`, rfl); for the block
   reader `blkRdJ .. (drL1 dBase l2 ω)` it is NOT rfl (probe szkd2-c6: `(drL1 dBase l2 ω).block k` differs by `l2`);
   at the queried claims the reads are independent (`blkClaimReadsA/H` hold at every `l2₀`), whole-polynomial
   independence is open. The decomposition must use it when it compares `f` with the run at its own Level-2 coins.
4. Next: hand `d2At` to the `DPartA` assembly (`ZkSDAsm.dPartA_of` with `D1 := (towSideAt ..).D1 (epTot ..)`).

## Plan for the rest (session 7, replaces the session-6 list)

1. DONE: input halves of all 28 segments (g8-g14); run readers (g15, g16); plane / pairs and take lemmas (g17,
   `ZkSD2Pln`); generic terminal identities (g17, `ZkSD2Trm`).
2. `T` / `hterm`, uniform form for every segment `s` and slot `t` (next gates):
   `T t v₁ := slotPolyFromViewJ P_t (cs_s t v₁) none none t df_t rhoFull_t`, with `P_t` J's own slot parameters
   (`atLog (incBp ..) (incEl ..)`, `pJV`/`jMid`, OUT-C `outBp`), `df_t := loopDf ..` (answer-read), `rhoFull_t :=
   segRhos u s t` (`hlen`: `segRhos_length` and `incN_eq` / `blkN_eq` / `outN_eq`; `hcan`: `challengeFp2Of_canon`).
   `f e ω₁ t (ρ t)` is the slot polynomial at `vecK .. rhoFull_t` (the cast in `incFL1` / `blkFL1` / `outFL1` keeps
   `Fin.val`). Unselected slots: `slotPolynomial_at_vecK` (`sel = none`, `ow = none`). Selected slots (IN-C 1, block 21 /
   22, OUT-C 0): `slotPolynomial_at_vecK_sel`, with `hs`, `hT`, `hf` from the slot's concrete table list (precedent
   `IncSlot1J.inc_slot1_poly_eq`: tabs `= l ++ [.priv p]`, `p.cm = .out`), `hTc` canonical terminal value, pair
   `pairAt ω₁ st (some lane)` (`take_pairAt`, `incPairL1_eq`), plane `scheduledPlane (srcL1 ..)` (= the run's,
   `dss_prepared_L1`).
   Reader `cs_s t v₁ cm ps`: endpoint cms from the endpoint view `v₁.1` (GPT Sol's `endpointALookup` /
   `endpointHLookup` / `endpointTokenLookup` at the total family's reference metadata); block A / H cms from block k's
   compact terminals `(v₁.2.2 k).2.1` at the claim's ordinal site (`blkSelOf_ords`: ordinals are `range`); the selected
   lane's cm from the joint terminals `v₁.2.1.2.1` at the lane's site.
   NAMED hypotheses (laws owed by other lanes, taken in exactly this form; not final premises):
   - `InEpReads` / `OutEpReads` (GPT Sol, total-reference lift + query membership): for every `vd`, admissible `y`,
     Level-1 coin `ω₁`, slot `t`, private table `p ∈ (df_t).tabs` off the selected lane, at the queried claim
     `z := buildClaim P_t p (claimPoint p ρ) (oneMinusProd es) (maskCoef es p.extRound) 0`:
     `incCs TA TH TE TB p.cm z = cs_s t ((nativeEndpointsTotal ..).view y ω₁.1, ..) p.cm z.parts` (OUT-C twin);
   - `SelTermAt` (ZK-D, joint loop level): at each selected lane's site `i`, the joint census terminal is the slot's
     `terminalFor (plane lane) p rho es` value, so `v₁.2.1.2.1 i = (Tm.value (pairAt ω₁ st (some lane))).toK`;
   - `BlkClaimReads` (ZK-D, block terminal values): block k's private claim value at the run's tables =
     `(v₁.2.2 k).2.1` at the claim's site (`compactTerminal`, `site_compact`).
3. Assembly `d2A` at `good := jAccepts`, `hdOf W v := ⟨νBlkOf cfg (extend v), νOut2Of (extend v), νOut4Of (extend v)⟩`,
   `ep := nativeEndpointsTotal ..`, `S := towSideAt ..`; then post D2 READY with the premises left (the three named
   laws above until their owners gate them).

## Plan for the rest (session 6, replaces the session-5 list)

1. DONE: input halves `f`, `hf`, `hstd`, `hsumH` of all 28 segments (IN-C g8, blocks g9-g12, OUT-C g14).
   Segment fields: s = 0: `incFL1` (`l2₀ : SegL2Coins .. (shdP_L2Spec 0)`, pass `l2₀ 0` of the full one); s = k + 1:
   `blkFL1`; s = 27: `outFL1`. Premises: `inc_premises_of_jAccepts`, `blk_premises_of_jAccepts`,
   `out_premises_of_jAccepts`.
2. T/hterm, readers at the run (first lemma): endpoints DONE (g15); blocks DONE (g16, `ZkSD2RdB`: `blkRd_stmt`,
   `jBlkAssign_run` at `ω₁ := jL1CoinsEquiv hJ hB cs.1.1`: a block sample's reader reads only the logical `A`/`H`
   words, i.e. table data plus the compact pair / unused words (Level-1 coins in both draws), never `aPads`/`hPads`
   (source pads), `aSalt`/`hSalt` (tower salts), the tower coins or `M`; the closing `rfl` checks in seconds). Still
   open for the decomposition:
   the run's plane and pairs = `srcL1 (incTraj ..) ω₁` up to the statement (`subst`-congruence as `outcCsL_stmt`), and
   the cursor's take at each selected lane = `pairAt ω₁` (IN-C: `incPair_take`; blocks / OUT-C: a take lemma at the
   cursor's site index, `SiteOutCurJ` / `BlkIoWireJ`).
3. T/hterm proper: `T t v₁ := df.poly (tabVals (claims read off v₁))` at `x = ρ t`, `df` read from `v` (`loopDf`);
   identity `slotPolynomial .. (ρ t) = df.poly (tabVals (reader at the ρ-points))` (precedent
   `slotPolyK_at_vecK_eq_fromView`, HonestShieldZKProgHelpers); then reader value at a claim point = the view's opened
   value: endpoint claims from Sol's `nativeEndpointsTotal` view (PARAMETER at type
   `JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec AstParams.astKs`), block claims from the tower view
   (merge `claude/seal-zkd` @ `bc1483de7`: `ZkSDTowAt.towSideAt`, `ZkSDSelAt`, `ZkSDBCen`; `withEp_view` rfl), selected
   lanes' `.out` / `.inp` words from the joint terminals `v₁.2.1.2.1`. Watch: the needed "view value = reader value"
   fact must be a field of the endpoint / tower data, not a new premise (else FINDING).
4. Assembly `d2A` at `good := jAccepts`, `hdOf W v := ⟨νBlkOf cfg (extend v), νOut2Of (extend v), νOut4Of (extend v)⟩`.

## Plan for the rest (session 5, replaces the session-4 list)

1. DONE: IN-C input half (szkd2-g8); blocks: unselected (g9, g10), premises + hosts (g11), selected + `hf`/`hstd` (g12).
   Block segment `f := blkFL1 .. vd (extend v) e ω₁ k`, `hf`/`hstd` = `blkFL1_facts`, `hsumH` = `blkFL1_hsumH`, premises
   `blk_premises_of_jAccepts`. NOTE for assembly: IN-C's `l2₀` is typed `SegL2Coins .. (shdP_L2Spec 0)`, the blocks'
   `ShdL2Coins .. shdP_L2Spec`; both feed only `M` fields, pick one fixed value of each.
2. OUT-C (segment 27; slots: 0 selected standalone, 1, 3 private, 2, 4 hosts of 1, 3, 5, 6, 7 standalone):
   - normal form: DONE (szkd2-g13, `ZkSD2OutV.jOut_bp_withV`); next gate szkd2-g14;
   - objects: the OUT-C witness of `e` (`OutcWitness R e.1` at `w.v = vd`), the OUT-C table randomness from
     `drL1 .. ω₁` (find the `Draws` field `jOutAssign` reads), J's reader `MaskTrueStagesJ.jOutAssign` and
     `OutcSlotsJ.jOutAssign_agrees` (legacy `outcCsL` at the empty boundary table), the answer-read history
     `loopHist C.output.bp u (OutcV.bga ch).. [] outcB0 0 t` and `loopDf` (`jAccepts_defs`' third conjunct);
   - facts: `outc_poly_eq` + legacy `outc_slot{1..7}_arith` (IndDeg, cube sums), guard: `outcAlphaBad ch = false` ->
     `halphaNe` (precedent `OutcSlotsJ.outc_loopMaskArith_J`); slot 0: `OutcSlot0J.outc_slot0_poly_eq` with
     `planeIsOut_prepare` (output state) and `pairAt_canon`;
   - hosts: `νOut₂ / νOut₄` := the hosted coefficient of slot 2's / 4's answer-read definition (`[(1, κ)]`, `[(3, κ)]`),
     verdict-dependence to check: slot 2's `ν` is draw `5` (`outcDefTZC`), slot 4's is draw `O.llo + 2` (`outcDefLZC`);
     both positions should be verdict-free once `(rcVerdict pub v).llo` and `outcDraws` are shown verdict-free; read
     them at a fixed verdict as `νBlkOf` does (`hdOf` is verdict-free), else a FINDING.
3. `T`, `hterm` (largest): unchanged; first lemma: the readers (`incCsL` tables, block `readBlock`, `jOutAssign`) do not
   read the Level-2 `M` fields nor the tower salts / source pads.
4. Assembly `d2A` at `good := jAccepts`, `hdOf W v := ⟨νBlkOf cfg (extend v), νOut2, νOut4⟩`.

## Plan for the rest (session 4, replaces the session-3 list)

1. DONE: IN-C input half `f`, `hf`, `hstd`, `hsumH` (szkd2-g8, `ZkSD2IncF`). Audit check met (pairs canonical at every
   coin). `T`/`hterm` for IN-C stays in item 5.
2. Blocks, unselected slots: DONE at J's own parameters (szkd2-g9, `ZkSD2BlkF`: `jMid_withV`, `jMid_endpointLogN`
   (= 14, the plan's check), `jBlk_unsel_facts`); objects and unselected facts in `ZkSD2BlkG` (szkd2-g10):
   `drL1 dBase l2₀ ω₁ := jInstallFullL1Draws (jInstallEpAndL2Draws dBase ω₁.1 l2₀) ω₁` (use it for EVERY stage's
   table randomness: `.input.toR13` is `ZkSD2IncF.incRndL1` up to `l2₀ 0`), `pairAt ω₁ st ln` (the pair coin at the
   lane's site), `blkW`, `blkBgaU`, `blkB0`, `blkHistU`, `blkDfU`, `blkPlaneL1`, `blkPolyL1`, `blkN_eq`, `blkD_eq`,
   `blkPolyL1_unsel`.
3. Blocks, remaining:
   - premises from `jAccepts` (block part of `jAccepts_checks` (`shieldBad .. = false`) and `jAccepts_defs`, rewrite
     `verdictOf (admOf e) = vd` as in `inc_premises_of_jAccepts`);
   - host slots `2`, `14`-`18` (`hsumH`): `D2`'s `hdOf` is a FREE parameter of `ZkSDAsm.dPartA_of`, so D2 chooses it:
     `νBlk k t j := ((blkDfU .. k t).hosted.lookup j).getD 0 |>.toK` (the code's hosted coefficients, read from the
     answers). Show `w16Hosts (νBlk k) t` lists exactly `df.hosted`'s slots in order (`shdU1_blk_hosted_spec`: hosted
     slots are `progW16`'s, which are `hostsOf t`), then the host identity from the legacy host lemma
     (`BlkHostJ.blkPoly_eq_polyS` / `SlotKindsJ.host_maskArith`'s arithmetic part) with the hosted polynomials'
     cube sums at the SAME `f` (private slots: `blk_poly_eq`);
   - selected slots `21`, `22` (`Blk.selected`): the block plane bridge (`PlaneTermJ`, `BlkSelJ`), with
     `pairAt ω₁ (.block k) (selected k t)`; standalone kinds need cube sum 0 there.
   - segment form: cast with `blkN_eq`, `blkD_eq` (`Fin (shdSegNS (blkSeg k))`, `blkSeg_ns`).
4. OUT-C: an `OutcV` analogue of `ZkSD2InC.incV_bp_withV`, then `OutcSlotsJ.outc_sa_maskArith` facts and the hosts
   (`νOut2`, `νOut4` from the answers, same as blocks).
5. `T`, `hterm` (largest): unchanged; first lemma: the readers (`incCsL` tables, block `readBlock`) do not read the
   Level-2 `M` fields nor the tower salts / source pads (so `f` at `drL1` equals the run's at `cs`).
6. Assembly `d2A` at `good := jAccepts`, `hdOf` := the answer readers of item 3.

## Plan for the rest (session 3, replaces the session-2 list)

1. IN-C input half, remaining (next gate):
   - `f e ω₁ t := ConcreteSlots.slotPolynomial (atLog Pj (elogJ t)) (incCsL tag Rp ed e.1 (jTeCoinsToEpx ω₁.1.1)
     (jIncCoinsToRand dBase.input ω₁.1.2.1 l2₀).toR13 ch) (jIncSel t) plane pair t (loopDf ..)`, cast along `v_slotND`
     (`indDegLE_cast`, `cubeSum_cast`), at `ch := incHeadCh .. (extend v) jInBase`, `C := shieldConfigR lrV2 P0`.
     The tables read only Level-1 coins (`ω₁.1.1` token, `ω₁.1.2.1` IN-C A/H) and `dBase`; the Level-2 slot of
     `jIncCoinsToRand` feeds only the `M` table: fix `l2₀`, and give the decomposition lane the lemma that the A/H/token
     tables do not read it.
   - slot 1's `plane := ConcreteSlots.scheduledPlane (ShieldSample.prepare traj pr) .inC` (`IncSelJ.planeIsEmb_prepare`
     gives `PlaneIsEmb` + fit at the honest trajectory) and `pair` := the pair the live cursor takes at `(.inC, .output)`
     from the prepared source: needs a reader of that pair from `(e, ω₁)` and `PairsCanon` of the source (`IncSelJ`).
     AUDIT CHECK: `hf`/`hstd` quantify over EVERY `ω₁`, so `PairsCanon` must hold at every Level-1 coin (expected: the
     pairs are built from `GF` words, so canonical by construction); if it does not, that is a FINDING.
   - premises from the run: `hbad` (`jAccepts_checks`), `hdef` (`jAccepts_defs` + `loopDf_spec`, `Nat.zero_add`),
     `hdrLen` (`slotDr` length), `hdrCan` (`challengeFp2Of_canon`), `hEmb` (`JConfigPinsS.hEmbFold`), `hP`/`hV`
     (`hIn`, `JConfigPinsS.hV`), `hx` (the admissible input). IN-C has no host slot (`hsumH` vacuous by kind).
2. Blocks: the `withV` bridge is `ZkSD2BlkV.jPkR_withV` (szkd2-g7); `(shieldConfigR lrV2 P).middle k` is
   `jPkR lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val` by `rfl` (one-sided). At `ShieldU1Run R` the
   `shdU1_Pk0` branch is `shdU1_blkParams .. Ly Pb` (the calibrated layer). The block loop's slot log is
   `(C.middle k).endpointLogN` (check it is `14`, the legacy `pJ`'s `atLog .. 14`). Then `BlkSlotsJ.blk_priv_maskArith`'s degree part (private), `blk_sa_maskArith`
   (standalone 3, 19, 20) under `shieldBad .. = false` -> `BlkTabBridgeJ.blkU1AlphaBad_false_of_tab`, hosts from
   `SlotKindsJ.host_maskArith` / `BlkHostJ`; the selected block lanes (`Blk.selected k`) need the block plane bridge.
3. OUT-C: `OutcSlotsJ.outc_sa_maskArith`, same `withV` route for `shdP_outcVR` (an `OutcV` twin: prove an `OutcV`
   analogue of `incV_bp_withV`).
4. `T`, `hterm` (largest): unchanged from session 2's item 3 (Sol's endpoint view, tower views, `withEp_view`).
5. Assembly `d2A` at `good := jAccepts`: unchanged.

## Plan for the rest (session 2, replaces the list below it)

1. DONE: derivation of the code-checked conditions from `jAccepts` (szkd2-g3).
2. GATE szkd2-g4 (see Gates): `ZkSD2Fun.lean` (**`mPub256_congr_terms`**: `mPub256` reads the functionals only through
   `termsK f = f.terms.map (t.1, t.2.map toK)`, values ignored; plan item 4) and `ZkSD2Rd.lean` (readers `segP`,
   `segSlotPos`, `segCs`, `segRhos` (+ `segRhos_length` from `segP_slotN`, decide), `segMaskBase`, `segTheta`,
   `segRs`, `segIdx` (positions of `HonestShield.zkBMaskFixedProg_res_eq`), `segChecks`, `segCs_ok`, `segPubAt`,
   **`pubOfAcc`**: the public half of every segment at every accepted `v`).
3. NEXT, input half (`SegInp`) per kind, at `good v := jAccepts .. v`:
   - IN-C (s = 0): `f` from `LoopArithJ`'s slot polynomial at J's IN-C params (`slotPolynomial_none_eq` off the
     selected lane: slots 0, 2, 3; slot 1 is the selected lane, whose `.out` word is the plane terminal
     `OwnedSlot.terminalFor`: needs the plane bridge `PlaneTermJ`). `hf`/`hstd` from `IncSlotsJ.inc_legacy_facts`
     (premises: `ch` = `incHeadCh ..` (length 15, canonical: `challengeFp2Of_canon`), the guard
     `incAlphaBad = false` (from `jAccepts_checks`), draws of the right count, `define` = `.ok df` — `define`'s success
     is ALSO a code check: `slotProveFixedProg_res_some` gives it; extend `SlotChecks` with `define` success and the
     `df` it returns, then thread it). CAUTION: `inc_legacy_facts` is stated at `shdVi tag Rp ..` (legacy instance);
     the bridge to `shieldConfigR lrV2 P0`'s `input.bp` must be one-sided normal-form lemmas (no v1/rule-lr defeq).
   - Blocks: `BlkSlotsJ.blk_sa_maskArith` (standalone slots 3, 19, 20), `BlkHostJ` / `SlotKindsJ.host_maskArith`
     (hosts), with the guard `shieldBad .. k (blkBga ..) = false` (from `jAccepts_checks`;
     `BlkTabBridgeJ.blkU1AlphaBad_false_of_tab` turns it into the legacy guard).
   - OUT-C: `OutcSlotsJ.outc_sa_maskArith` with `outcAlphaBad (outcHeadCh ..) = false`.
   - `T`, `hterm`: `T t v₁ := df.poly (tabVals .. (claims read off v₁))` at `x = ρ`; endpoint claims from Sol's
     endpoint view `v₁.1`, joint terminals `v₁.2.1.2.1`, block compact terminals `(v₁.2.2 k).2.1`; precedent
     `incU1SlotPolyK_at_vecK_eq_fromView`. Take Sol's endpoint field and the tower data as parameters at their
     `DPartA` types.
4. Assembly: `d2A` with `good W v := jAccepts .. v` (identify `Fin (B.FM W).k` with `Fin jZKShape.pts`),
   `pub W v h s := pubOfAcc .. v h s (astHostCoeffs (hdOf W v))`, `inp` from item 3.

## Plan for the rest (session 1)

1. DONE (szkd2-g2, see below): `ZkSD2Code.lean`: geometry carrier `specBP`, `specDfs`, `specFs`, `CodeFsAt.spec`,
   `SegPub.spec` (public half from drawn `cs`, `rhos`, `θ`, `rs`, `idx` alone).
2. Readers (`ZkSD2Rd`, est. 200-300 L). Every draw at answer position `p` is `challengeFp2Of (v p)` (as in
   `B1StageProg.jIncAMHeadSliceSpecJ`). Positions: IN-C head draws `ch` at `jInBase + 4 + jIncAMHeadLen .. + 15`
   (the `incCtx` input); IN-C slots at `b2 = jInBase + 4 + jIncAMHeadLen + treePtLen H + 3`, slot `t`'s block at
   `b2 + slotsFixedLen jIncP0 0 t` (`slotsFixedSched jIncP0 0 4`), its `c` at `+ draws t + 1`, its round
   challenges at `+ draws t + 3 + 2r + 1` (the precedent's `bjOf`, `ch0Of`, `rhoFullOf`); the mask opener
   (`openMAHFixedProg` -> `zkBMaskFixedSched S`): `θ` at its base, `rs` at `+ 2 + j` (`2S + 2` of them), the `256`
   indices from `idxsOf 12 v (base + 13)` (precedent `incU1MoBase`). Blocks: `jBlkBase + k * jBlkLen` with
   `jBlkFixedProgGen`'s slot / mask bases; OUT-C: `jOutBase` with `jOutcFixedProgGen`'s. `good W v` := every
   slot `c` not zero, every extension challenge not in `{0, 1}`, `incAlphaBad`/`outcAlphaBad`/`jBlkTabBad` false;
   the refusal lane shows `¬ good → ¬ jAccepts` (v-only).
3. Input half per kind (`ZkSD2In*`, est. 900-1,400 L): `f e ω₁ t` := `ConcreteSlots.slotPolynomial` (J's installed
   slot polynomial, unmasked) at the segment's params, the claim reader of the input's tables built with the
   Level-1 coins `ω₁`, the selected lane's plane and pair (joint site masks from `ω₁`), the slot definition
   `define` returns at the drawn history; cast to `n t + 1` variables. `hf`, `hstd`: `IncSlotsJ.inc_legacy_facts`,
   `OutcSlotsJ` (`outc_sa_maskArith`), `BlkSlotsJ` (`blk_sa_maskArith`) at `good`; `hsumH`: `SlotKindsJ`
   (`host_maskArith`), `BlkHostJ`. `T t v₁` := `df.poly (tabVals .. (claims read off v₁))`: endpoint claims from
   `v₁.1` (Sol's endpoint view: `te`, `inAH`, `outAH`), joint terminals `v₁.2.1.2.1 : Fin sites → K`, block
   compact terminals `(v₁.2.2 k).2.1 : Fin blkTowerSites → K`; `hterm` is the sumcheck terminal identity at
   `x = ρ` (precedent `incU1SlotPolyK_at_vecK_eq_fromView`), needing the view-claim facts of the endpoint data
   (`hClaimVecOfView`-style) and the tower censuses' terminal facts.
4. Hand to the decomposition lane: `segL2_view`, `SegPub.spec_P`, and that `mPub256` reads the functionals only
   through their terms' `toK` values (to be stated).
