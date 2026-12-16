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
