/-
D63 Item 6, Wave 1C (`RunBlkU1Spec.lean`): **concrete W16R2 Shieldstral-1.0-3B T128 (`export_u1`,
`W16R2_SHIELD_T128_H24`, `RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV`) block verifier spec,
single-block-to-run bridge lemmas, adversary-free lookup cover bridge, W16R2 Stage `OUT-C`
verifier, W16R2 run domain, and `shdU1_rtRun` / `shdU1_rtProf_valid`.**

Reuses `covDimW16`, `covRowsW16`, `covParamsW16`, `cov_isShieldW16`, `cov_layR_c0`, and
`cov_paths_agree` directly from `BlockW16U1Cover.lean` (see `shdU1_blkParams` below for the
field-by-field audit of placeholders), and keeps zero dependency on `RunW16Kinds`
or `RunStgShieldU1Alg`:

1. **`progW16_shieldU1` slot-count, IO-slot, and host-identity helpers**:
   `progW16_shieldU1_cntInp`, `progW16_shieldU1_cntOut`, `progW16_shieldU1_io_sums`,
   `progW16_shieldU1_no_io`, `polyS_congr_ah_u1`, `progW16_shieldU1_hosted_lt21`,
   `shieldU1_draws_21`, `shieldU1_draws_22`, `rawSlot21_u1`, `rawSlot22_u1`,
   `dArgs_sameAH_dXof_u1`, `formAt_ioDefSchedB_u1_of_sameAH`, `formAt_ioDefSchedB_u1`,
   `ioDefSchedB_u1_hIO`, `formAt_hosts_u1_raw`;
2. **Adversary-free `dofAU1B` & lookup cover bridge**:
   `dofAU1B`, `dofAU1B_aPl`, `AlkU1B`, `mlkU1B`, `hcov_u1B`, `hcov_shieldU1B`;
3. **Concrete W16U1 block verifier family & `RtBlk`**:
   `shdU1_blkDim`, `shdU1_rowsOf`, `shdU1_blkParams`, `shdU1_sgeom`, `ShieldU1BlkAtD`,
   `ShieldU1RunAtD`, `shdU1_Pk0` (`@[irreducible]`), `shdU1_Pk0_eq_blkParams`,
   `shdU1_Pk0_isShieldW16`, `shdU1_Pk0_logCols`, `shdU1_Pk0_endpointLogN`,
   `shdU1_Pk0_logupSumClaim`, `shdU1_shieldRunAtD`, `shdU1_blkPcs`, `shdU1_rtBlk_of`, `shdU1_rtBlk`;
4. **Concrete W16R2 Stage `OUT-C` verifier & W16R2 run domain**:
   `shdU1_outcV`, `shdU1_P0out`, `shdU1_Oout`, `shdU1_hPout`, `shdU1_P0out_slots`,
   `shdU1_hNout`, `shdU1_hN64O`, `shdU1_hwB`, `shdU1_outcPart_S`, `shdU1_outcV_pub`,
   `shdU1_outcV_tB`, `shdU1_outcV_bo`, `shdU1_outcV_lift`, `shdU1_runDomain` (`73` bytes of
   `"hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16r2-dev-only/2"`),
   `shdU1_runDomain_eq_ascii`, `shdU1_runDomain_start_none`, `shdU1_runDomain_start_le`;
5. **Concrete W16R2 `shdU1_runV`, `shdU1_rtRun`, and `shdU1_rtProf_valid`**:
   `shdU1_bndOpen`, `shdU1_bndPcs`, `shdU1_blockProf`, `shdU1_runV`, `shdU1_rtRun` (`@[irreducible]`),
   accessor equations (`shdU1_rtRun_hdr`, `shdU1_rtRun_σs`, `shdU1_rtRun_pf`, `shdU1_rtRun_rd`,
   `shdU1_rtRun_parts_length`, `shdU1_rtRun_off_0`, `shdU1_rtRun_off_blk`, `shdU1_rtRun_off_27`,
   `shdU1_rtRun_len`, `shdU1_rtRun_sq`), and `shdU1_rtProf_valid` (`168,890` squeezes `< 2^64`,
   `182,220` operations `≤ 2^21`).

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.BlockW16U1Cover

set_option autoImplicit false

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX ZK60.RunShape
open Code
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Cuts3 RootsO HdrX SlotRec SlotKind SlotS SlotDef PubTabs Seen Hist CmData
  defineS defineS_ok cmCount cmCountS cmCount_eval blockSlots_claims sumFrom slotShape slotTerms
  FormAt spSum polyS polyS_seenOf seenOf histOf dXof rowLog algHosts algSp tupK W16Query)
open ZK60.Exec.Block.Join (baseR)
open ZK60.Exec.Block.Join.W16 (aPl piB)
open ZK60.Exec.Block.Join.R13H (nD LayR PubR PrecR)
open ZK60.Exec.Block.Join.R13H.Help (drH)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 shU1 CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 offU1 xtU1
  algShapeU1 dtU1 xcU1 pwcU1 precR_shieldU1 dXof_base_w16U1 progW16_slot logupSumW16_cfgU1)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1 AlkU1 mlkU1 cover_xtU1_query)
open ZK60.Exec.Block.Join.W16U1.Cover (covDimW16 covRowsW16 covParamsW16 cov_isShieldW16 cov_layR_c0 cov_paths_agree)
open ZK60.Exec.Block.DefW16 (W16Cfg)
open ZK60.Layout (W16Layout W16Pub)
open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0 shieldShape zeroPub)
open ZK60.RunShape.ShieldU1 (shieldExportU1 shieldExportU1_length ShieldU1Run)

/-! ## 1. `progW16_shieldU1` slot-count, IO-slot, and host-identity helpers -/

section ProgU1Helpers

/-- Raw slot tables of `cfgU1 cnA cnM` are independent of `(cnA, cnM)` (only `SC_DZC`'s IR varies). -/
theorem rawSlot_shieldU1_tabs (cnA cnM s : ℕ) :
    (Exec.Block.DefW16.rawSlot (cfgU1 cnA cnM) s).tabs = (Exec.Block.DefW16.rawSlot c0 s).tabs := by
  by_cases h14 : s = 14
  · subst h14
    rw [Exec.Block.DefW16.rawSlot_shieldU1_14_eq]
  · rw [Exec.Block.DefW16.rawSlot_shieldU1_ne14 cnA cnM s h14]

/-- Raw slot hosted lists of `cfgU1 cnA cnM` are independent of `(cnA, cnM)`. -/
theorem rawSlot_shieldU1_hosted (cnA cnM s : ℕ) :
    (Exec.Block.DefW16.rawSlot (cfgU1 cnA cnM) s).hosted = (Exec.Block.DefW16.rawSlot c0 s).hosted := by
  by_cases h14 : s = 14
  · subst h14
    rw [Exec.Block.DefW16.rawSlot_shieldU1_14_eq]
  · rw [Exec.Block.DefW16.rawSlot_shieldU1_ne14 cnA cnM s h14]

theorem rawProg_shieldU1_cntInp_zero :
    (Exec.Block.DefW16.rawProg c0).map (fun s => cmCountS .inp s.tabs) = List.replicate 21 0 ++ [1, 0] := by
  decide +kernel

theorem rawProg_shieldU1_cntOut_zero :
    (Exec.Block.DefW16.rawProg c0).map (fun s => cmCountS .out s.tabs) = List.replicate 22 0 ++ [1] := by
  decide +kernel

/-- **Slot counts of `.inp` in `progW16 (cfgU1 cnA cnM)`**: `0` on slots `0..20`, `1` at slot `21`, `0` at slot `22`. -/
theorem progW16_shieldU1_cntInp (cnA cnM ioIn ioOut : ℕ) :
    (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).map (fun s => cmCountS .inp s.tabs)
      = List.replicate 21 0 ++ [1, 0] := by
  unfold Exec.Block.DefW16.progW16
  rw [Exec.Block.DefW16.numProg_cm]
  unfold Exec.Block.DefW16.rawProg
  rw [List.map_map]
  have hEq : List.map ((fun s => cmCountS .inp s.tabs) ∘ Exec.Block.DefW16.rawSlot (cfgU1 cnA cnM))
        (List.range Exec.Slot.W16R2.nSlots)
      = List.map ((fun s => cmCountS .inp s.tabs) ∘ Exec.Block.DefW16.rawSlot c0)
        (List.range Exec.Slot.W16R2.nSlots) :=
    List.map_congr_left fun s _ => congrArg (cmCountS .inp) (rawSlot_shieldU1_tabs cnA cnM s)
  rw [hEq, ← List.map_map]
  exact rawProg_shieldU1_cntInp_zero

/-- **Slot counts of `.out` in `progW16 (cfgU1 cnA cnM)`**: `0` on slots `0..21`, `1` at slot `22`. -/
theorem progW16_shieldU1_cntOut (cnA cnM ioIn ioOut : ℕ) :
    (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).map (fun s => cmCountS .out s.tabs)
      = List.replicate 22 0 ++ [1] := by
  unfold Exec.Block.DefW16.progW16
  rw [Exec.Block.DefW16.numProg_cm]
  unfold Exec.Block.DefW16.rawProg
  rw [List.map_map]
  have hEq : List.map ((fun s => cmCountS .out s.tabs) ∘ Exec.Block.DefW16.rawSlot (cfgU1 cnA cnM))
        (List.range Exec.Slot.W16R2.nSlots)
      = List.map ((fun s => cmCountS .out s.tabs) ∘ Exec.Block.DefW16.rawSlot c0)
        (List.range Exec.Slot.W16R2.nSlots) :=
    List.map_congr_left fun s _ => congrArg (cmCountS .out) (rawSlot_shieldU1_tabs cnA cnM s)
  rw [hEq, ← List.map_map]
  exact rawProg_shieldU1_cntOut_zero

private theorem io_replicate_sums :
    sumFrom (fun k => (List.replicate 21 0 ++ [1, 0]).getD k 0) 0 23 = 1
      ∧ sumFrom (fun k => (List.replicate 22 0 ++ [1]).getD k 0) 0 23 = 1 := by
  decide

/-- **The W16U1 program's `.inp` and `.out` table counts each sum to `1`.** -/
theorem progW16_shieldU1_io_sums (cnA cnM ioIn ioOut : ℕ) :
    sumFrom (fun k => ((Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).map
        (fun s => cmCountS .inp s.tabs)).getD k 0) 0 23 = 1
      ∧ sumFrom (fun k => ((Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).map
        (fun s => cmCountS .out s.tabs)).getD k 0) 0 23 = 1 := by
  rw [progW16_shieldU1_cntInp, progW16_shieldU1_cntOut]
  exact io_replicate_sums

/-- **Slots `0..20` of `progW16 (cfgU1 cnA cnM)` read neither `.inp` nor `.out`.** -/
theorem progW16_shieldU1_no_io (cnA cnM ioIn ioOut s : ℕ) (hs : s < 21) :
    cmCountS .inp ((Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).getD s SlotS.empty).tabs = 0
      ∧ cmCountS .out ((Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).getD s SlotS.empty).tabs = 0 := by
  have ei := Exec.Block.getD_map_dflt (fun sl : SlotS => cmCountS .inp sl.tabs) SlotS.empty
    (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) s
  have eo := Exec.Block.getD_map_dflt (fun sl : SlotS => cmCountS .out sl.tabs) SlotS.empty
    (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) s
  exact ⟨ei.symm.trans ((congrArg (fun l : List ℕ => l.getD s 0)
        (progW16_shieldU1_cntInp cnA cnM ioIn ioOut)).trans (getD_replicate_zero_append 21 [1, 0] s hs)),
    eo.symm.trans ((congrArg (fun l : List ℕ => l.getD s 0)
        (progW16_shieldU1_cntOut cnA cnM ioIn ioOut)).trans (getD_replicate_zero_append 22 [1] s (by omega)))⟩

/-- **Slots `0..20` of W16U1 `progW16` read only `.a` and `.h`, so `polyS` agrees across `SameAH D1 D2`.** -/
theorem polyS_congr_ah_u1 {K : Type} [Field K] [Algebra GF K] (U : K) (P : BlockParams)
    {D1 D2 : CmData K P} (h : SameAH D1 D2) (cnA cnM ioIn ioOut : ℕ) (pubs : PubTabs)
    (s : ℕ) (hs : s < 21) (sn : Seen) :
    polyS U P D1 (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs s sn
      = polyS U P D2 (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs s sn := by
  obtain ⟨hinp, hout⟩ := progW16_shieldU1_no_io cnA cnM ioIn ioOut s hs
  funext x
  unfold polyS
  congr 1
  rw [List.map_map, List.map_map]
  refine List.map_congr_left (fun ts hts => ?_)
  simp only [Function.comp_apply]
  refine tabK_congr_sameAH U P h _ _ x _ (fun p hp => ?_)
  cases ts with
  | eq _ _ => cases hp
  | pub _ => cases hp
  | priv ps =>
    simp only [Exec.Block.TabS.eval, Exec.Block.Tab.priv.injEq] at hp
    have hcm : p.cm = ps.cm := by rw [← hp]; rfl
    have hni := cmCountS_zero_no_cm .inp _ hinp ps hts
    have hno := cmCountS_zero_no_cm .out _ hout ps hts
    rw [hcm]
    cases hps : ps.cm with
    | a => exact Or.inl rfl
    | h => exact Or.inr rfl
    | inp => exact absurd hps hni
    | out => exact absurd hps hno

private theorem rawSlot_c0_hosted_lt21 :
    (List.range 23).all (fun s => (Exec.Block.DefW16.rawSlot c0 s).hosted.all (fun p => decide (p.1 < 21))) = true := by
  decide +kernel

private theorem numProg_length (aB hB ioIn ioOut : ℕ) :
    ∀ (a h : ℕ) (l : List SlotS), (Exec.Block.DefW16.numProg aB hB ioIn ioOut a h l).length = l.length
  | _, _, [] => rfl
  | a, h, x :: xs => by
    simp [Exec.Block.DefW16.numProg, numProg_length aB hB ioIn ioOut _ _ xs]

/-- **Every hosted slot in `progW16 (cfgU1 cnA cnM)` has index `< 21`** (in particular slots `21` and `22`
host nothing and are never hosted). -/
theorem progW16_shieldU1_hosted_lt21 (cnA cnM ioIn ioOut s : ℕ) (hist : Hist) (dr : List Fp2) (pubs : PubTabs)
    (df : SlotDef) (hok : defineS (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs s hist dr = .ok df) :
    ∀ hk ∈ df.hosted, hk.1 < 21 := by
  obtain ⟨-, hdf⟩ := defineS_ok hok
  intro hk hmem
  rw [hdf] at hmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
  by_cases hs23 : s < 23
  · obtain ⟨ak, hk', hslot⟩ := progW16_slot (cfgU1 cnA cnM) ioIn ioOut s hs23
    rw [hslot] at hp
    change p ∈ (Exec.Block.DefW16.rawSlot (cfgU1 cnA cnM) s).hosted at hp
    rw [rawSlot_shieldU1_hosted cnA cnM s] at hp
    have h1 := List.all_eq_true.mp rawSlot_c0_hosted_lt21 s (List.mem_range.mpr hs23)
    have h2 := List.all_eq_true.mp h1 p hp
    exact of_decide_eq_true h2
  · have hge : (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).length ≤ s := by
      unfold Exec.Block.DefW16.progW16
      rw [numProg_length]
      unfold Exec.Block.DefW16.rawProg
      rw [List.length_map, List.length_range]
      show 23 ≤ s
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hp
    simp [SlotS.empty] at hp

theorem shieldU1_draws_21 (cnA cnM : ℕ) (P : BlockParams)
    (hdr : P.draws = Exec.Block.W16R2.shieldDraws) :
    nD (cfgU1 cnA cnM) ≤ P.draws 21 := by
  rw [hdr]
  show shU1.lt + shU1.ld ≤ Exec.Block.W16R2.shieldDraws 21
  decide

theorem shieldU1_draws_22 (cnA cnM : ℕ) (P : BlockParams)
    (hdr : P.draws = Exec.Block.W16R2.shieldDraws) :
    nD (cfgU1 cnA cnM) ≤ P.draws 22 := by
  rw [hdr]
  show shU1.lt + shU1.ld ≤ Exec.Block.W16R2.shieldDraws 22
  decide

/-- Raw slot `21` (`SC_IO_IN`) at `export_u1`: equates `A` plane `X` (`offU1 8`) with `.inp`. -/
theorem rawSlot21_u1 (cnA cnM : ℕ) :
    Exec.Block.DefW16.rawSlot (cfgU1 cnA cnM) 21
      = ⟨[Exec.Block.TabS.eq (drH 21 0 19) 0,
          Exec.Block.TabS.priv ⟨.a, [(offU1 8, false)], 19, Exec.Block.DefW16.rhoC 0 19, 0, 0⟩,
          Exec.Block.TabS.priv ⟨.inp, [(0, false)], 19, Exec.Block.DefW16.rhoC 0 19, 0, 0⟩],
        Exec.Slot.Build.ioIr Exec.Block.DefW16.cstS 0 1 2, [], []⟩ :=
  (Exec.Block.DefW16.rawSlot_shieldU1_ne14 cnA cnM 21 (by decide)).trans rfl

/-- Raw slot `22` (`SC_IO_OUT`) at `export_u1`: equates `A` plane `X2` (`offU1 26`) with `.out`. -/
theorem rawSlot22_u1 (cnA cnM : ℕ) :
    Exec.Block.DefW16.rawSlot (cfgU1 cnA cnM) 22
      = ⟨[Exec.Block.TabS.eq (drH 22 0 19) 0,
          Exec.Block.TabS.priv ⟨.a, [(offU1 26, false)], 19, Exec.Block.DefW16.rhoC 0 19, 0, 0⟩,
          Exec.Block.TabS.priv ⟨.out, [(0, false)], 19, Exec.Block.DefW16.rhoC 0 19, 0, 0⟩],
        Exec.Slot.Build.ioIr Exec.Block.DefW16.cstS 0 1 2, [], []⟩ :=
  (Exec.Block.DefW16.rawSlot_shieldU1_ne14 cnA cnM 22 (by decide)).trans rfl

theorem shieldW16Slots_21_22 (P : BlockParams) (hsl : P.geom.slots = Exec.Block.W16R2.shieldSlots) :
    (slotShape P 21).1 = 19 ∧ (slotShape P 22).1 = 19 := by
  simp only [slotShape, hsl]
  decide

/-- **`dArgs` at W16U1 `A`/`H` openings (`h = 15, lc = 14, Q = 280, e = 8052`, rows `2504 / 2606`)
satisfies `SameAH` with `dXof` (`encGL_14`).** Parametric in any `oA, oH : RtOpen K Lq` carrying those
five geometry numbers, so no dependency on `RunW16Kinds`. -/
theorem dArgs_sameAH_dXof_u1 {K : Type} [Field K] [Algebra GF K] (tag : MTag) {Lq : ℕ}
    (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (hlc : P.logCols = 14)
    (oA oH oI oO : RtOpen K Lq)
    (hAh : oA.h = 15) (hAlc : oA.lc = 14) (hAQ : oA.Q = 280) (hAe : oA.e = 8052) (hAr : oA.rows = 2504)
    (hHh : oH.h = 15) (hHlc : oH.lc = 14) (hHQ : oH.Q = 280) (hHe : oH.e = 8052) (hHr : oH.rows = 2606)
    (hoA : oA.lc = rowLog P .a) (hoH : oH.lc = rowLog P .h)
    (hoI : oI.lc = rowLog P .inp) (hoO : oO.lc = rowLog P .out)
    (rE QE : Cm → ℕ) (XE : Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (cu : Cuts3 Lq) (rt : RootsO) (hx : HdrX Lq) (pi po : ℕ) :
    SameAH (dArgs tag Lq h64 P oA oH oI oO hoA hoH hoI hoO cu rt hx pi po)
      (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu rt) := by
  cases oA with
  | mk hA lcA QA eA rA nCA mIA hQmA clA UxA vposA =>
    cases oH with
    | mk hH lcH QH eH rH nCH mIH hQmH clH UxH vposH =>
      dsimp only at hAh hAlc hAQ hAe hAr hHh hHlc hHQ hHe hHr
      subst hAh hAlc hAQ hAe hAr hHh hHlc hHQ hHe hHr
      intro cm hcm
      rcases hcm with rfl | rfl
      · refine ⟨rfl, rfl, fun i t => ?_⟩
        dsimp only [dArgs, rowsOfArgs, qOfArgs, bndTab, Exec.Block.dXof, Exec.Block.rowsOfX,
          Exec.Block.qOfX, Exec.Block.xOfX, Link.xAof, Exec.Block.colCast]
        rw [encGL_14 15 280]
        exact congrArg₂ _ (Fin.ext rfl) (Fin.ext rfl)
      · refine ⟨rfl, rfl, fun i t => ?_⟩
        dsimp only [dArgs, rowsOfArgs, qOfArgs, bndTab, Exec.Block.dXof, Exec.Block.rowsOfX,
          Exec.Block.qOfX, Exec.Block.xOfX, Link.xHof, Exec.Block.colCast]
        rw [encGL_14 15 280]
        exact congrArg₂ _ (Fin.ext rfl) (Fin.ext rfl)

/-- **`FormAt` for `ioDefSchedB` at `export_u1` (generic `SameAH` version)**: on `dArgs` sharing
`A`/`H` planes with `D`, slots `21` (`SC_IO_IN`) and `22` (`SC_IO_OUT`) have `ioDefSchedB`'s polynomial
(over `D`'s `A` planes at `offU1 8` / `offU1 26` and `bndPl`) as their standalone unmasked sum. -/
theorem formAt_ioDefSchedB_u1_of_sameAH {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (cnA cnM : ℕ) (P : BlockParams) (rowsOf : Cm → ℕ) (hP : IsShieldW16 P tag rowsOf)
    (hlc : P.logCols = 14) (hep14 : P.endpointLogN = 14)
    (hk21 : P.kind 21 = SlotKind.standalone) (hk22 : P.kind 22 = SlotKind.standalone)
    (ioIn ioOut : ℕ) (pubs : PubTabs)
    (oA oH oI oO : RtOpen K Lq)
    (hoA : oA.lc = rowLog P .a) (hoH : oH.lc = rowLog P .h)
    (hoI : oI.lc = rowLog P .inp) (hoO : oO.lc = rowLog P .out)
    (Dof : Cuts3 Lq → RootsO → CmData K P)
    (cu : Cuts3 Lq) (rt : RootsO) (hx : HdrX Lq) (pi po : ℕ)
    (hsame : SameAH (dArgs tag Lq h64 P oA oH oI oO hoA hoH hoI hoO cu rt hx pi po) (Dof cu rt))
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) :
    ∀ s ∈ [21, 22],
      FormAt U P
        (polyS U P (dArgs tag Lq h64 P oA oH oI oO hoA hoH hoI hoO cu rt hx pi po)
          (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs)
        (fun s' h => (ioDefSchedB P (nD (cfgU1 cnA cnM))
          (shieldU1_draws_21 cnA cnM P hP.hdr) (shieldU1_draws_22 cnA cnM P hP.hdr)
          (fun cu' rt' b => aPl U P (Dof cu' rt') (offU1 8) (nD (cfgU1 cnA cnM)) b)
          (fun cu' rt' b => aPl U P (Dof cu' rt') (offU1 26) (nD (cfgU1 cnA cnM)) b)
          (bndPl U tag Lq h64 oI pi (nD (cfgU1 cnA cnM)))
          (bndPl U tag Lq h64 oO po (nD (cfgU1 cnA cnM)))).Φ cu rt hx s' h)
        bga rs s := by
  have hrlA : 0 < rowLog P .a := by show 0 < P.logCols; rw [hlc]; norm_num
  have hrlI : 0 < rowLog P .inp := by show 0 < P.endpointLogN; rw [hep14]; norm_num
  have hrlO : 0 < rowLog P .out := by show 0 < P.endpointLogN; rw [hep14]; norm_num
  have hn19 : nD (cfgU1 cnA cnM) = 19 := rfl
  obtain ⟨hs21, hs22⟩ := shieldW16Slots_21_22 P hP.hsl
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · intro r df hr _
    refine Or.inl ⟨hk21, ?_⟩
    obtain ⟨ak, hk, hslot⟩ := progW16_slot (cfgU1 cnA cnM) ioIn ioOut 21 (by norm_num)
    unfold spSum
    have hc := ioR_cube U P
      (dArgs tag Lq h64 P oA oH oI oO hoA hoH hoI hoO cu rt hx pi po)
      .inp hrlA hrlI 21 (slotShape P 21).1 (slotShape P 21).2.1
      (offU1 8)
      (Exec.Block.DefW16.aDataRows (cfgU1 cnA cnM) + 2 * ak) ioIn
      (by omega) (histOf bga.1 bga.2.1 bga.2.2 (rs.take 21)) r.draws
      (pubs 21 (histOf bga.1 bga.2.1 bga.2.2 (rs.take 21)) r.draws)
      (polyS U P _ (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs 21 (seenOf bga rs 21))
      (fun x => by
        rw [polyS_seenOf U P _ _ _ bga rs 21 r hr x, hslot, rawSlot21_u1]
        congr 2
        rw [hs21]
        rfl)
    rw [hc, hs21]
    unfold ioDefSchedB
    simp only [↓reduceDIte]
    rw [hn19]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [aPl_congr_sameAH U P hsame, planeZ_dArgs_inp]
  · intro r df hr _
    refine Or.inl ⟨hk22, ?_⟩
    obtain ⟨ak, hk, hslot⟩ := progW16_slot (cfgU1 cnA cnM) ioIn ioOut 22 (by norm_num)
    unfold spSum
    have hc := ioR_cube U P
      (dArgs tag Lq h64 P oA oH oI oO hoA hoH hoI hoO cu rt hx pi po)
      .out hrlA hrlO 22 (slotShape P 22).1 (slotShape P 22).2.1
      (offU1 26)
      (Exec.Block.DefW16.aDataRows (cfgU1 cnA cnM) + 2 * ak) ioOut
      (by omega) (histOf bga.1 bga.2.1 bga.2.2 (rs.take 22)) r.draws
      (pubs 22 (histOf bga.1 bga.2.1 bga.2.2 (rs.take 22)) r.draws)
      (polyS U P _ (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs 22 (seenOf bga rs 22))
      (fun x => by
        rw [polyS_seenOf U P _ _ _ bga rs 22 r hr x, hslot, rawSlot22_u1]
        congr 2
        rw [hs22]
        rfl)
    rw [hc, hs22]
    have hne : ¬ (22 = 21) := by decide
    unfold ioDefSchedB
    simp only [hne, ↓reduceDIte]
    rw [hn19]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [aPl_congr_sameAH U P hsame, planeZ_dArgs_out]

/-- **`FormAt` for `ioDefSchedB` at `export_u1` over `dXof`** (W16U1 twin of `RunBlkAliveR13.formAt_ioDefSchedB`,
with `offU1 8` for `X` and `offU1 26` for `X2`). -/
theorem formAt_ioDefSchedB_u1 {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (cnA cnM : ℕ) (P : BlockParams) (rowsOf : Cm → ℕ) (hP : IsShieldW16 P tag rowsOf)
    (hlc : P.logCols = 14) (hep14 : P.endpointLogN = 14)
    (hk21 : P.kind 21 = SlotKind.standalone) (hk22 : P.kind 22 = SlotKind.standalone)
    (ioIn ioOut : ℕ) (pubs : PubTabs)
    (oA oH oI oO : RtOpen K Lq)
    (hAh : oA.h = 15) (hAlc : oA.lc = 14) (hAQ : oA.Q = 280) (hAe : oA.e = 8052) (hAr : oA.rows = 2504)
    (hHh : oH.h = 15) (hHlc : oH.lc = 14) (hHQ : oH.Q = 280) (hHe : oH.e = 8052) (hHr : oH.rows = 2606)
    (hoA : oA.lc = rowLog P .a) (hoH : oH.lc = rowLog P .h)
    (hoI : oI.lc = rowLog P .inp) (hoO : oO.lc = rowLog P .out)
    (rE QE : Cm → ℕ) (XE : Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (cu : Cuts3 Lq) (rt : RootsO) (hx : HdrX Lq) (pi po : ℕ)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) :
    ∀ s ∈ [21, 22],
      FormAt U P
        (polyS U P (dArgs tag Lq h64 P oA oH oI oO hoA hoH hoI hoO cu rt hx pi po)
          (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs)
        (fun s' h => (ioDefSchedB P (nD (cfgU1 cnA cnM))
          (shieldU1_draws_21 cnA cnM P hP.hdr) (shieldU1_draws_22 cnA cnM P hP.hdr)
          (fun cu' rt' b => aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
            (offU1 8) (nD (cfgU1 cnA cnM)) b)
          (fun cu' rt' b => aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
            (offU1 26) (nD (cfgU1 cnA cnM)) b)
          (bndPl U tag Lq h64 oI pi (nD (cfgU1 cnA cnM)))
          (bndPl U tag Lq h64 oO po (nD (cfgU1 cnA cnM)))).Φ cu rt hx s' h)
        bga rs s :=
  formAt_ioDefSchedB_u1_of_sameAH U tag h64 cnA cnM P rowsOf hP hlc hep14 hk21 hk22 ioIn ioOut pubs
    oA oH oI oO hoA hoH hoI hoO
    (fun cu' rt' => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
    cu rt hx pi po
    (dArgs_sameAH_dXof_u1 tag h64 hL20 P hlc oA oH oI oO hAh hAlc hAQ hAe hAr hHh hHlc hHQ hHe hHr
      hoA hoH hoI hoO rE QE XE cu rt hx pi po)
    bga rs

/-- **Boundary IO plane tie at `export_u1`** (W16U1 twin of `RunBlkWireDoom.ioDefSchedB_r13_hIO`, with
`offU1 8` for `X` and `offU1 26` for `X2`). -/
theorem ioDefSchedB_u1_hIO {K : Type} [Field K] [Algebra GF K] {Lq : ℕ} (U : K) (P : BlockParams)
    (Dof : Cuts3 Lq → RootsO → CmData K P)
    (h21 : nD c0 ≤ P.draws 21) (h22 : nD c0 ≤ P.draws 22)
    (bIn bOut : HdrX Lq → (Fin (nD c0) → Bool) → K)
    {S : BlockShape} (Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (cu : Cuts3 Lq) (rt : RootsO) (hx : HdrX Lq) (h21_hist h22_hist : Hist)
    (Xin Xout : S.Pos → GF)
    (hXin : ∀ p, Xin p = piB K (bIn hx (Fin.append (Lay.dPos p).1 (Lay.dPos p).2)))
    (hXout : ∀ p, Xout p = piB K (bOut hx (Fin.append (Lay.dPos p).1 (Lay.dPos p).2)))
    (hg21 : (ioDefSchedB P (nD c0) h21 h22
      (fun cu' rt' b => aPl U P (Dof cu' rt') (offU1 8) (nD c0) b)
      (fun cu' rt' b => aPl U P (Dof cu' rt') (offU1 26) (nD c0) b) bIn bOut).Gd cu rt hx 21 h21_hist)
    (hg22 : (ioDefSchedB P (nD c0) h21 h22
      (fun cu' rt' b => aPl U P (Dof cu' rt') (offU1 8) (nD c0) b)
      (fun cu' rt' b => aPl U P (Dof cu' rt') (offU1 26) (nD c0) b) bIn bOut).Gd cu rt hx 22 h22_hist) :
    Xin = (fun p => (xtU1 U P (Dof cu rt)).X (Lay.dPos p))
      ∧ Xout = (fun p => (xtU1 U P (Dof cu rt)).X2 (Lay.dPos p)) := by
  refine ⟨funext fun p => ?_, funext fun p => ?_⟩
  · rw [hXin p, ← hg21.1 rfl (Fin.append (Lay.dPos p).1 (Lay.dPos p).2)]
    rfl
  · rw [hXout p, ← hg22.2 rfl (Fin.append (Lay.dPos p).1 (Lay.dPos p).2)]
    rfl

/-- **Direct `Dof`-parametric version of `BlockW16U1Hosts.formAt_hosts_u1`** (W16U1 twin of
`BlockR13StmtHosts.formAt_hostsR`): takes `hslots` directly with no `AccT` or adversary wrapper. -/
theorem formAt_hosts_u1_raw {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
    {S : BlockShape} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hcard : 78 < Fintype.card K)
    (Pb : BlockPublic S) (Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : W16Pub S Pb Lay)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws)
    (hsl : P.geom.slots = Exec.Block.W16R2.shieldSlots)
    (cnA cnM : ℕ) (hcnA : cnA < 2 ^ 63) (hcnM : cnM < 2 ^ 63)
    (ioIn ioOut : ℕ) (pubs : PubTabs)
    (hdef : P.define = defineS (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs)
    (Dof : Cuts3 L → RootsO → CmData K P) (hX : ∀ cu rt i t, (Dof cu rt).X .a i t ∈ baseR K)
    (hrl : 0 < rowLog P .a)
    (hS : PrecR (cfgU1 cnA cnM) S) (hLay : LayR Lay) (hpub : PubR U c0 pubs Pb Lay B)
    (cu : Cuts3 L) (rt : RootsO) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (hslots : ∀ j r, rs[j]? = some r → ∃ df, P.define j (histOf bga.1 bga.2.1 bga.2.2 (rs.take j)) r.draws
      = .ok df ∧ (P.kind j = SlotKind.host ↔ df.hosted ≠ [])) :
    ∀ k ∈ algHosts, FormAt U P (polyS U P (Dof cu rt) (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs)
      (fun k h => (algSp U (algShapeU1 P hdr)
        (dtU1 Pb Lay B P hdr (fun cu' rt' => xtU1 U P (Dof cu' rt'))
          (xcU1 U P Dof Pb Lay B) (pwcU1 U P Dof Pb Lay B))
        hcard 0 cu rt k h).Φ)
      bga rs k := by
  intro k hk
  simp only [algHosts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Exec.Block.Join.W16U1.Tzc.formAt_tzcU1 U hcard Pb Lay B P hdr hsl cnA cnM ioIn ioOut pubs hdef (Dof cu rt)
      (hX cu rt) hrl hS hLay hpub _ cu rt
      (fun bga' κ t => by
        show (if (κ : ℕ) < Exec.Block.relCount 2 then _ else _) = _
        rw [ite_eq_left (by have := κ.isLt; show (κ : ℕ) < 6; omega)]
        rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) bga rs hslots
  · exact Exec.Block.Join.W16U1.Dzc.formAt_dzcU1 U hU hcard Pb Lay B P hdr hsl cnA cnM hcnA hcnM ioIn ioOut pubs hdef
      (Dof cu rt) (hX cu rt) hrl hS hLay hpub _ cu rt
      (fun bga' κ b => by show (if (κ : ℕ) < Exec.Block.relCount 14 then _ else _) = _; rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) bga rs hslots
  · exact Exec.Block.Join.W16U1.Qkv.formAt_qzcU1 U hU hcard Pb Lay B P hdr hsl cnA cnM ioIn ioOut pubs hdef (Dof cu rt)
      (hX cu rt) hrl hS hLay hpub _ cu rt
      (fun bga' κ b => by show (if (κ : ℕ) < Exec.Block.relCount 15 then _ else _) = _; rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) bga rs hslots
  · exact Exec.Block.Join.W16U1.Qkv.formAt_kvzcU1 U hU hcard Pb Lay B P hdr hsl cnA cnM ioIn ioOut pubs hdef
      (Dof cu rt) (hX cu rt) hrl hS hLay hpub _ cu rt
      (fun bga' κ b => by show (if (κ : ℕ) < Exec.Block.relCount 16 then _ else _) = _; rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) bga rs hslots
  · exact Exec.Block.Join.W16U1.Szc.formAt_szcU1 U hU hcard Pb Lay B P hdr hsl cnA cnM ioIn ioOut pubs hdef (Dof cu rt)
      (hX cu rt) hrl hS hLay hpub _ cu rt
      (fun bga' κ b => by show (if (κ : ℕ) < Exec.Block.relCount 17 then _ else _) = _; rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl bga rs hslots
  · exact Exec.Block.Join.W16U1.Fzc.formAt_fzcU1 U hU hcard Pb Lay B P hdr hsl cnA cnM ioIn ioOut pubs hdef (Dof cu rt)
      (hX cu rt) hrl hS hLay hpub _ cu rt
      (fun bga' κ b => by show (if (κ : ℕ) < Exec.Block.relCount 18 then _ else _) = _; rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) bga rs hslots

end ProgU1Helpers

/-! ## 2. Adversary-free `dofAU1B` & lookup cover bridge -/

section LookBridgeU1

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **Adversary-free committed data read directly off the `(cut, rtA)` pair `lkSqB` provides**
at `export_u1` (`(h, Q, e, rA, rH) = (15, 280, 8052, 2504, 2606)`). -/
noncomputable def dofAU1B (tag : MTag) (hL20 : 2 ^ 20 ≤ L) (P : BlockParams) (hlc : P.logCols = 14)
    (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (cr : List (QB L × Dig) × Option (List UInt8)) : CmData K P :=
  dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE (cr.1, [], []) (cr.2, none, none)

/-- **The `A` planes of `dofAU1B (cu.1, rt.1)` are definitionally `dXof cu rt`'s `A` planes (`rfl`).** -/
theorem dofAU1B_aPl (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ L) (P : BlockParams) (hlc : P.logCols = 14)
    (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (cu : Cuts3 L) (rt : RootsO) (off log : ℕ) (b : Fin log → Bool) :
    aPl U P (dofAU1B tag hL20 P hlc rE QE XE (cu.1, rt.1)) off log b
      = aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu rt) off log b := rfl

/-- **Adversary-free W16U1 lookup list** over `(cut, rtA)` (`lkSqB`'s `Alk`). -/
noncomputable def AlkU1B (U : K) (P : BlockParams) {S : BlockShape}
    (Pb : BlockPublic S) (Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub S Pb Lay)
    (DofB : List (QB L × Dig) × Option (List UInt8) → CmData K P)
    (cr : List (QB L × Dig) × Option (List UInt8)) :
    SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K :=
  AlkU1 U P Pb Lay B (fun _ => DofB cr) cr.1

/-- **Adversary-free W16U1 multiplicity vector** over `(cut, rtA)` (`lkSqB`'s `mlk`). -/
noncomputable def mlkU1B (U : K) (P : BlockParams)
    (DofB : List (QB L × Dig) × Option (List UInt8) → CmData K P)
    (cr : List (QB L × Dig) × Option (List UInt8)) : TbIxU1 → K :=
  mlkU1 U P (fun _ => DofB cr) cr.1

/-- **Adversary-free W16U1 lookup coverage**: every `W16Query` of `xtU1` on `dXof` is hit by `AlkU1B`
on `dofAU1B (cu.1, rt.1)`. -/
theorem hcov_u1B (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ L) (P : BlockParams) (hlc : P.logCols = 14)
    (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    {S : BlockShape} (Pb : BlockPublic S) (Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub S Pb Lay) {cnA cnM : ℕ} (hS : PrecR (cfgU1 cnA cnM) S) (cu : Cuts3 L) (rt : RootsO) :
    ∀ q, W16Query Pb Lay B (xtU1 U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu rt)) q →
      ∃ l, AlkU1B U P Pb Lay B (dofAU1B tag hL20 P hlc rE QE XE) (cu.1, rt.1) l = tupK q := by
  intro q hq
  exact cover_xtU1_query U P Pb Lay B
    (fun _ => dofAU1B tag hL20 P hlc rE QE XE (cu.1, rt.1))
    cu.1
    (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu rt)
    (fun off log b => dofAU1B_aPl U tag hL20 P hlc rE QE XE cu rt off log b)
    (dXof_base_w16U1 tag hL20 P hlc rE QE XE cu rt) hS hlc q hq

/-- **Adversary-free W16U1 lookup coverage at any layer `Ly ∈ shieldExportU1`**, discharging `precR_shieldU1`. -/
theorem hcov_shieldU1B (Ly : ShieldLayer) (hLy : Ly ∈ shieldExportU1)
    (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ L) (P : BlockParams) (hlc : P.logCols = 14)
    (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay) (cu : Cuts3 L) (rt : RootsO) :
    ∀ q, W16Query Pb Lay B (xtU1 U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu rt)) q →
      ∃ l, AlkU1B U P Pb Lay B (dofAU1B tag hL20 P hlc rE QE XE) (cu.1, rt.1) l = tupK q :=
  hcov_u1B U tag hL20 P hlc rE QE XE Pb Lay B (precR_shieldU1 Ly hLy) cu rt

end LookBridgeU1

/-! ## 3. Concrete W16U1 Shieldstral block verifier family (`shdU1_blkParams`, `shdU1_Pk0`, `shdU1_rtBlk`) -/

section ConcreteBlocksU1

/-- The W16R2 block/boundary `Dim` (`Dim::new(14, 2, 280)` = `⟨280, 2^14 + 280, 2^15, 15⟩`), reused
directly from `BlockW16U1Cover.covDimW16`. -/
abbrev shdU1_blkDim : Exec.Block.Dim := covDimW16

/-- Row counts per commitment for a W16U1 Shieldstral block (`A = 2504`, `H = 2606`, endpoints `38`),
reused directly from `BlockW16U1Cover.covRowsW16`. -/
abbrev shdU1_rowsOf : Cm → ℕ := covRowsW16

/-- Connects the `A` (`2504`) and `H` (`2606`) commitment row counts in `shdU1_rowsOf` directly to
the derived data-row and site counts from `BlockDefineW16Shield.dataRows_shieldU1` and
`BlockInstW16Shield.cnt_sums_w16_shield`: `2504 = 2280 + 222 + 2` (`2 * 111` site rows + `2` prox)
and `2606 = 2516 + 88 + 2` (`2 * 44` site rows + `2` prox). -/
theorem shdU1_rowsOf_derived (cnA cnM : ℕ) :
    shdU1_rowsOf .a = Exec.Block.DefW16.aDataRows (cfgU1 cnA cnM)
        + 2 * Exec.Block.sumFrom (fun k => Exec.Link.aCntW16Shield.getD k 0) 0 23 + 2
      ∧ shdU1_rowsOf .a = 2280 + 222 + 2
      ∧ shdU1_rowsOf .h = Exec.Block.DefW16.hDataRows (cfgU1 cnA cnM)
        + 2 * Exec.Block.sumFrom (fun k => Exec.Link.hCntW16Shield.getD k 0) 0 23 + 2
      ∧ shdU1_rowsOf .h = 2516 + 88 + 2 := by
  have hd : Exec.Block.DefW16.aDataRows (cfgU1 cnA cnM) = 2280
      ∧ Exec.Block.DefW16.hDataRows (cfgU1 cnA cnM) = 2516 :=
    Exec.Block.DefW16.dataRows_shieldU1 cnA cnM
  have hs := Exec.Link.cnt_sums_w16_shield
  exact ⟨by show 2504 = _; omega, rfl, by show 2606 = _; omega, rfl⟩

/-- Concrete `BlockParams` for one W16U1 Shieldstral layer `(Ly, Pb)`, reused directly from
`BlockW16U1Cover.covParamsW16`. Field-by-field note on the three fields flagged in
`BlockW16U1Cover.lean:34-38`:
* `preChecks := .ok ()` strictly widens the Lean block verifier (accepting any input accepted by a
  verifier with extra pre-checks), which is sound for soundness/knowledge statements;
* `checkOpening` is kept as an explicit parameter here and instantiated at the top-level run
  verifier (e.g., `checkField shdU1_blkOpenGeom`);
* `covRowsW16` maps endpoint commitments to `38` (the Rust code's row count on internal boundaries
  `B_0..25`; the two external endpoints have `37`), which is never read by `blockVerify`
  (`ExecBlockVerify.lean:403-407` invokes `P.pcsVerify` only on `.a` and `.h`);
* `name s := toString s` is a diagnostic label only. -/
abbrev shdU1_blkParams := covParamsW16

/-- Concrete W16R2 segment geometry for block `k`: `l = 28 = 26 + 2`, segment index `k + 1`,
incoming boundary `Dim` = `shdU1_blkDim` (`280` checks, path `15`), `38` rows, `2` sites. -/
def shdU1_sgeom (Hdr : Type) (Pk : ℕ → BlockParams) (_ : ClsStmt Hdr) (k : ℕ) : Exec.Block.SegGeom :=
  ⟨(Pk k).geom, shdU1_blkDim, 0, 28, k + 1, 38, 2⟩

/-- **Per-block W16U1 Shieldstral verifier bundle with pinned `tag` and carrier coordinate map `dPos0`.** -/
def ShieldU1BlkAtD (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (P : BlockParams) (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) : Prop :=
  ∃ (rowsOf : Cm → ℕ)
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay) (ioIn ioOut : ℕ),
    IsShieldW16 P tag rowsOf
      ∧ P.define = defineS (Exec.Block.DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut)
          (Exec.Block.Join.W16U1.Tab.pubsU1 Pb Lay B (shieldShape Ly).nG)
      ∧ P.logCols = 14 ∧ P.endpointLogN = 14
      ∧ P.kind 3 = SlotKind.standalone ∧ P.kind 19 = SlotKind.standalone ∧ P.kind 20 = SlotKind.standalone
      ∧ P.kind 21 = SlotKind.standalone ∧ P.kind 22 = SlotKind.standalone
      ∧ P.logupSumClaim = Exec.Block.DefW16.logupSumW16 (cfgU1 Ly.cnA Ly.cnM)
      ∧ LayR (c := c0) Lay
      ∧ Lay.dPos = dPos0

/-- **Run-level W16U1 Shieldstral bundle across `Lb` layers of `shieldExportU1`.** -/
def ShieldU1RunAtD (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    {S0 : BlockShape} (Pk : ℕ → BlockParams) (blks : List (RunBlock S0)) (Lb : ℕ) : Prop :=
  ∀ k, k < Lb → ∃ (Ly : ShieldLayer) (b : RunBlock S0) (Pb : BlockPublic (shieldShape Ly)),
    shieldExportU1[k]? = some Ly ∧ blks[k]? = some b ∧ b.cal = shieldCal Ly ∧ HEq Pb b.pub
      ∧ ShieldU1BlkAtD tag dPos0 (Pk k) Ly Pb

theorem shdU1_blkParams_shieldBlkAtD (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    ShieldU1BlkAtD tag shieldDPos0 (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb) Ly Pb :=
  ⟨shdU1_rowsOf, shdP_bitLay Ly, shdP_w16Pub Ly Pb, ioIn, ioOut,
    cov_isShieldW16 tag ioIn ioOut checkOpening Ly Pb,
    rfl, rfl, rfl,
    show shdP_slotKind 3 = SlotKind.standalone from by decide,
    show shdP_slotKind 19 = SlotKind.standalone from by decide,
    show shdP_slotKind 20 = SlotKind.standalone from by decide,
    show shdP_slotKind 21 = SlotKind.standalone from by decide,
    show shdP_slotKind 22 = SlotKind.standalone from by decide,
    rfl, cov_layR_c0 Ly, shdP_bitLay_dPos Ly⟩

/-- **Concrete 26-layer W16U1 `Pk0 : ℕ → BlockParams`** read directly from `Rp : ClassifyRunPublicP shieldS0`
(clamped at `min k 25` over `shieldExportU1`, mirroring `shdP_Pk0`). -/
noncomputable def shdU1_Pk0 (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) : BlockParams := by
  classical
  exact match shieldExportU1[min k 25]?, Rp.blks[min k 25]? with
    | some Ly, some b =>
        if hcal : b.cal = shieldCal Ly then
          shdU1_blkParams tag ioIn ioOut checkOpening Ly
            (cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) hcal) b.pub)
        else
          shdU1_blkParams tag ioIn ioOut checkOpening Ly (zeroPub (shieldShape Ly))
    | _, _ =>
        let Ly0 : ShieldLayer := ⟨7, 7, 16, 8, 20, 848, 1716, 3⟩
        shdU1_blkParams tag ioIn ioOut checkOpening Ly0 (zeroPub (shieldShape Ly0))

/-- Because `shdU1_Pk0` already indexes at `min k 25`, `shdP_clampPk` is the identity on `shdU1_Pk0`. -/
theorem shdU1_clampPk_Pk0 (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) :
    shdP_clampPk (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) = shdU1_Pk0 tag ioIn ioOut checkOpening Rp := by
  funext k
  simp only [shdP_clampPk, shdU1_Pk0, Nat.min_assoc, Nat.min_self]

/-- Block list length `Rp.blks.length = 26` from `hR : ShieldU1Run Rp`. -/
theorem shdU1_blks_length {Rp : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run Rp) :
    Rp.blks.length = 26 := by
  have hm := congrArg List.length hR
  simp only [List.length_map, shieldExportU1_length] at hm
  exact hm

/-- Block `k`'s calibration equals `shieldCal shieldExportU1[k]` for `k < 26` under `hR : ShieldU1Run Rp`. -/
theorem shdU1_blk_cal_eq {Rp : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) :
    (Rp.blks[k]'(by rw [shdU1_blks_length hR]; exact hk)).cal =
      shieldCal (shieldExportU1[k]'(by rw [shieldExportU1_length]; exact hk)) := by
  have hk_exp : k < shieldExportU1.length := by rw [shieldExportU1_length]; exact hk
  have hk_blk : k < Rp.blks.length := by rw [shdU1_blks_length hR]; exact hk
  have hcal_opt : (Rp.blks.map RunBlock.cal)[k]? = (shieldExportU1.map shieldCal)[k]? :=
    congrArg (fun l => l[k]?) hR
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk_blk, List.getElem?_eq_getElem hk_exp,
    Option.map_some, Option.some.injEq] at hcal_opt
  exact hcal_opt

/-- Every index `k : ℕ` of `shdU1_Pk0` is a `shdU1_blkParams` instance (even without `ShieldU1Run`). -/
theorem shdU1_Pk0_exists_blkParams (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    ∃ (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)),
      shdU1_Pk0 tag ioIn ioOut checkOpening Rp k = shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb := by
  classical
  unfold shdU1_Pk0
  cases h1 : shieldExportU1[min k 25]? with
  | none => exact ⟨_, _, rfl⟩
  | some Ly =>
    cases h2 : Rp.blks[min k 25]? with
    | none => exact ⟨_, _, rfl⟩
    | some b =>
      by_cases hcal : b.cal = shieldCal Ly
      · exact ⟨Ly, cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) hcal) b.pub, by simp [hcal]⟩
      · exact ⟨Ly, zeroPub (shieldShape Ly), by simp [hcal]⟩

/-- Exported equation giving `shdU1_Pk0 ... k` (`k < 26`) as `shdU1_blkParams` at block `k`'s layer and public data. -/
theorem shdU1_Pk0_eq_blkParams (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) :
    shdU1_Pk0 tag ioIn ioOut checkOpening Rp k =
      let Ly := shieldExportU1[k]'(by rw [shieldExportU1_length]; exact hk)
      let b := Rp.blks[k]'(by rw [shdU1_blks_length hR]; exact hk)
      shdU1_blkParams tag ioIn ioOut checkOpening Ly
        (cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) (shdU1_blk_cal_eq hR k hk)) b.pub) := by
  classical
  have hk_min : min k 25 = k := Nat.min_eq_left (by omega)
  have hk_exp : k < shieldExportU1.length := by rw [shieldExportU1_length]; exact hk
  have hk_blk : k < Rp.blks.length := by rw [shdU1_blks_length hR]; exact hk
  have hLy : shieldExportU1[k]? = some (shieldExportU1[k]'hk_exp) := List.getElem?_eq_getElem hk_exp
  have hb : Rp.blks[k]? = some (Rp.blks[k]'hk_blk) := List.getElem?_eq_getElem hk_blk
  have hcal := shdU1_blk_cal_eq hR k hk
  unfold shdU1_Pk0
  simp only [hk_min, hLy, hb, dite_eq_left hcal]

/-- Every block `k : ℕ` of `shdU1_Pk0` satisfies `Link.IsShieldW16`. -/
theorem shdU1_Pk0_isShieldW16 (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    IsShieldW16 (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) tag shdU1_rowsOf := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]
  exact cov_isShieldW16 tag ioIn ioOut checkOpening Ly Pb

theorem shdU1_Pk0_logCols (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).logCols = 14 := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]; rfl

theorem shdU1_Pk0_endpointLogN (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).endpointLogN = 14 := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]; rfl

theorem shdU1_Pk0_kind (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).kind = shdP_slotKind := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]; rfl

theorem shdU1_Pk0_logupSumClaim (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).logupSumClaim = Exec.Block.DefW16.logupSumW16 c0 := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]
  exact logupSumW16_cfgU1 Ly.cnA Ly.cnM

theorem shdU1_Pk0_paths_agree (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.blk.path
        = (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).aPath
      ∧ (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.blk.path
        = (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).hPath := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]
  exact cov_paths_agree tag ioIn ioOut checkOpening Ly Pb

theorem shdU1_Pk0_geom_blk (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.blk = shdU1_blkDim := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]; rfl

/-- Given `hR : ShieldU1Run Rp`, `shdU1_Pk0` satisfies `ShieldU1RunAtD tag shieldDPos0 (shdU1_Pk0 ...) Rp.blks 26`. -/
theorem shdU1_shieldRunAtD (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) :
    ShieldU1RunAtD tag shieldDPos0 (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) Rp.blks 26 := by
  intro k hk
  have hk_exp : k < shieldExportU1.length := by rw [shieldExportU1_length]; exact hk
  have hk_blk : k < Rp.blks.length := by rw [shdU1_blks_length hR]; exact hk
  let Ly := shieldExportU1[k]'hk_exp
  let b := Rp.blks[k]'hk_blk
  have hLy : shieldExportU1[k]? = some Ly := List.getElem?_eq_getElem hk_exp
  have hb : Rp.blks[k]? = some b := List.getElem?_eq_getElem hk_blk
  have hcal : b.cal = shieldCal Ly := shdU1_blk_cal_eq hR k hk
  let Pb : BlockPublic (shieldShape Ly) :=
    cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) hcal) b.pub
  have hPb : HEq Pb b.pub := cast_heq _ b.pub
  refine ⟨Ly, b, Pb, hLy, hb, hcal, hPb, ?_⟩
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]
  exact shdU1_blkParams_shieldBlkAtD tag ioIn ioOut checkOpening Ly Pb

attribute [irreducible] shdU1_Pk0

private theorem shdU1_shieldGeom_bounds :
    ∀ j, j < Exec.Block.W16R2.shieldSlots.length →
      1 ≤ (Exec.Block.W16R2.shieldSlots.getD j (0, 0, 0)).2.2
        ∧ 56 + 16 * ((Exec.Block.W16R2.shieldSlots.getD j (0, 0, 0)).2.2 + 1) ≤ 2 ^ 20
        ∧ 55 + 16 * Exec.Block.W16R2.shieldTerms.getD j 0 ≤ 2 ^ 20 := by
  decide

private theorem shdU1_map_getD_cmCountS (cm : Cm) (prog : List SlotS) (k : ℕ) :
    cmCountS cm (prog.getD k SlotS.empty).tabs = (prog.map (fun s => cmCountS cm s.tabs)).getD k 0 := by
  by_cases hk : k < prog.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk]
    rfl
  · have hk' : prog.length ≤ k := Nat.le_of_not_lt hk
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hk', List.getElem?_eq_none (by simp [hk'])]
    rfl

private theorem shdU1_rtBlk_of_hokA {tag : MTag} {P : BlockParams} {rowsOf : Cm → ℕ}
    (hP : IsShieldW16 P tag rowsOf) :
    ∀ (H : HIn → Dig) root cl o t t', P.pcsVerify H .a root cl o t = .ok t' →
      PcsOk H tag w16r2Prm (cosetPt (rootFp 15))
        (colEncLag (rootFp 14) (2 ^ 14) 280) root 2504 14 (cl.map toZClaim) (toOZ o) t t' := by
  intro H root cl o t t' h
  rw [hP.hPp, pcsField, hP.hrA, mapErr_ok, w16r2OpenCheck_ok_iff] at h
  exact h

private theorem shdU1_rtBlk_of_hokH {tag : MTag} {P : BlockParams} {rowsOf : Cm → ℕ}
    (hP : IsShieldW16 P tag rowsOf) :
    ∀ (H : HIn → Dig) root cl o t t', P.pcsVerify H .h root cl o t = .ok t' →
      PcsOk H tag w16r2Prm (cosetPt (rootFp 15))
        (colEncLag (rootFp 14) (2 ^ 14) 280) root 2606 14 (cl.map toZClaim) (toOZ o) t t' := by
  intro H root cl o t t' h
  rw [hP.hPp, pcsField, hP.hrH, mapErr_ok, w16r2OpenCheck_ok_iff] at h
  exact h

private theorem shdU1_rtBlk_of_hgt {tag : MTag} {P : BlockParams} {rowsOf : Cm → ℕ}
    (hP : IsShieldW16 P tag rowsOf) :
    P.geom.slots.length = P.geom.terms.length := by
  rw [hP.hsl, hP.htm]
  decide

private theorem shdU1_rtBlk_of_hgeomL (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {tag : MTag} {P : BlockParams} {rowsOf : Cm → ℕ} (hP : IsShieldW16 P tag rowsOf)
    (j : ℕ) (hj : j < P.geom.slots.length) :
    1 ≤ (slotShape P j).2.2
      ∧ 56 + 16 * ((slotShape P j).2.2 + 1) ≤ Lq
      ∧ 55 + 16 * slotTerms P j ≤ Lq := by
  rw [hP.hsl] at hj
  obtain ⟨h1, h2, h3⟩ := shdU1_shieldGeom_bounds j hj
  simp only [slotShape, slotTerms, hP.hsl, hP.htm]
  exact ⟨h1, le_trans h2 hL20, le_trans h3 hL20⟩

private theorem shdU1_rtBlk_of_hcnt {tag : MTag} {P : BlockParams} {rowsOf : Cm → ℕ}
    (hP : IsShieldW16 P tag rowsOf) {cnA cnM ioIn ioOut : ℕ} {pubs : PubTabs}
    (hdef : P.define = defineS (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs) :
    ∀ H core t bga rs acc t',
      Exec.Block.blockSlots H P core t = .ok (bga, rs, acc, t') →
      core.slots.length = P.geom.slots.length →
      acc.claims.a.length = 111
        ∧ (acc.claims.h ++ [P.logupSumClaim]).length = 45
        ∧ acc.claims.inp.length = 1
        ∧ acc.claims.out.length = 1 := by
  intro H core t bga rs acc t' h hsh
  have hsl23 : P.geom.slots.length = 23 := by rw [hP.hsl]; decide
  have hdef_cm : ∀ (cm : Cm) (j : ℕ) (hist : Exec.Block.Hist) (dr : List Fp2) (df : SlotDef),
      P.define j hist dr = .ok df →
      cmCount cm df.tabs
        = ((Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).map
            (fun s => cmCountS cm s.tabs)).getD j 0 := by
    intro cm j hist dr df hdf
    rw [hdef] at hdf
    obtain ⟨-, rfl⟩ := defineS_ok hdf
    rw [cmCount_eval, shdU1_map_getD_cmCountS]
  have hcA := blockSlots_claims H P core t bga rs acc t' .a _ (hdef_cm .a) hsh h
  have hcH := blockSlots_claims H P core t bga rs acc t' .h _ (hdef_cm .h) hsh h
  have hcI := blockSlots_claims H P core t bga rs acc t' .inp _ (hdef_cm .inp) hsh h
  have hcO := blockSlots_claims H P core t bga rs acc t' .out _ (hdef_cm .out) hsh h
  rw [hsl23, Exec.Block.DefW16.progW16_shieldU1_cntA cnA cnM ioIn ioOut] at hcA
  rw [hsl23, Exec.Block.DefW16.progW16_shieldU1_cntH cnA cnM ioIn ioOut] at hcH
  rw [hsl23, progW16_shieldU1_cntInp cnA cnM ioIn ioOut] at hcI
  rw [hsl23, progW16_shieldU1_cntOut cnA cnM ioIn ioOut] at hcO
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hcA.trans cnt_sums_w16_shield.1
  · rw [List.length_append, List.length_singleton]
    change (acc.claims.get .h).length + 1 = 45
    rw [hcH]
    exact cnt_sums_w16_shield.2
  · exact hcI.trans io_replicate_sums.1
  · exact hcO.trans io_replicate_sums.2

/-- Concrete `RtPcs` for a W16U1 block's `A` (`rows = 2504`) or `H` (`rows = 2606`) commitment
(`w16r2Prm`, `cosetPt (rootFp 15)`, `colEncLag (rootFp 14) (2 ^ 14) 280`, `Q = 280`, `N = 2 ^ 15`, `m = 70`). -/
def shdU1_blkPcs (tag : MTag) (P : BlockParams) (cm : Cm) (rows : ℕ)
    (hok_p : ∀ (H : HIn → Dig) root cl o t t', P.pcsVerify H cm root cl o t = .ok t' →
      PcsOk H tag w16r2Prm (cosetPt (rootFp 15))
        (colEncLag (rootFp 14) (2 ^ 14) 280) root rows 14 (cl.map toZClaim) (toOZ o) t t') :
    RtPcs (fun (_ : Unit) H root cl o t => P.pcsVerify H cm root cl o t) where
  tag := tag
  prm := w16r2Prm
  pt := cosetPt (rootFp 15)
  ev := colEncLag (rootFp 14) (2 ^ 14) 280
  rows := rows
  lc := 14
  Q := 280
  N := 2 ^ 15
  m := 70
  hok _ H root cl o t t' h := hok_p H root cl o t t' h
  hqp := rfl
  hnQ := rfl
  hnn := by norm_num [PcsPrm.nn, w16r2Prm]
  hpow := HonestOpen.isPow2_two_pow 15
  hQ0 := by norm_num
  hm := rfl
  hv15 := by show 2 ^ 14 + 280 ≤ 2 ^ 15; norm_num

/-- **Generic `RtBlk` for any W16U1 Shieldstral `BlockParams` record** (`S = 23`, `nA = 111`, `nH = 45`,
`nIn = 1`, `nOut = 1`, `pA.rows = 2504`, `pH.rows = 2606`, `m = 70`). -/
def shdU1_rtBlk_of (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (P : BlockParams) (rowsOf : Cm → ℕ) (hP : IsShieldW16 P tag rowsOf)
    (cnA cnM ioIn ioOut : ℕ) (pubs : PubTabs)
    (hdef : P.define = defineS (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs) :
    RtBlk Lq P where
  tag := tag
  S := 23
  nA := 111
  nH := 45
  nIn := 1
  nOut := 1
  pA := shdU1_blkPcs tag P .a 2504 (shdU1_rtBlk_of_hokA hP)
  pH := shdU1_blkPcs tag P .h 2606 (shdU1_rtBlk_of_hokH hP)
  hgt := shdU1_rtBlk_of_hgt hP
  hgeomL := shdU1_rtBlk_of_hgeomL Lq hL20 hP
  hPm := hP.hPm
  hcnt := shdU1_rtBlk_of_hcnt hP hdef

private theorem shdU1_rtBlk_hcnt (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    ∀ H core t bga rs acc t',
      Exec.Block.blockSlots H (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) core t = .ok (bga, rs, acc, t') →
      core.slots.length = (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.slots.length →
      acc.claims.a.length = 111
        ∧ (acc.claims.h ++ [(shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).logupSumClaim]).length = 45
        ∧ acc.claims.inp.length = 1
        ∧ acc.claims.out.length = 1 := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]
  exact shdU1_rtBlk_of_hcnt (cov_isShieldW16 tag ioIn ioOut checkOpening Ly Pb) rfl

/-- **Concrete `RtBlk` for every `k : ℕ` on `shdU1_Pk0`**, with judgmentally constant data fields
(`S = 23`, `nA = 111`, `nH = 45`, `nIn = 1`, `nOut = 1`, `pA.rows = 2504`, `pH.rows = 2606`, `m = 70`). -/
noncomputable def shdU1_rtBlk (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    RtBlk Lq (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) where
  tag := tag
  S := 23
  nA := 111
  nH := 45
  nIn := 1
  nOut := 1
  pA := shdU1_blkPcs tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) .a 2504
    (shdU1_rtBlk_of_hokA (shdU1_Pk0_isShieldW16 tag ioIn ioOut checkOpening Rp k))
  pH := shdU1_blkPcs tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) .h 2606
    (shdU1_rtBlk_of_hokH (shdU1_Pk0_isShieldW16 tag ioIn ioOut checkOpening Rp k))
  hgt := shdU1_rtBlk_of_hgt (shdU1_Pk0_isShieldW16 tag ioIn ioOut checkOpening Rp k)
  hgeomL := shdU1_rtBlk_of_hgeomL Lq hL20 (shdU1_Pk0_isShieldW16 tag ioIn ioOut checkOpening Rp k)
  hPm := (shdU1_Pk0_isShieldW16 tag ioIn ioOut checkOpening Rp k).hPm
  hcnt := shdU1_rtBlk_hcnt tag ioIn ioOut checkOpening Rp k

end ConcreteBlocksU1

/-! ## 4. Concrete W16R2 Stage `OUT-C` verifier (`shdU1_outcV`, `shdU1_Oout`) & W16R2 Run Domain -/

section StageOutU1

/-- **Concrete W16R2 Stage `OUT-C` verifier family** (`outcVAt` at `stageIndex = 27`, stage `lr = 2, q = 256`,
boundary `bd = covDimW16`, `blr = 1, bq = 280`). -/
def shdU1_outcV (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ) : OutcV :=
  outcVAt tag (rcVerdict (shdP_outcPub Rp wDigest) v) (shdP_outcGeo bOutRow)
    shdP_stgDim shdU1_blkDim 27 2 1 256 280

/-- Reference `BlockParams` for W16R2 Stage `OUT-C` (`(shdU1_outcV ... 0).bp`). -/
def shdU1_P0out (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) : BlockParams :=
  (shdU1_outcV tag Rp wDigest bOutRow 0).bp

/-- **Concrete W16R2 `RtOutc` contract at `28` segments** (`blr = 1`, `bq = 280`, `mX = 70`). -/
def shdU1_Oout {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (wDigest : Dig) (bOutRow : ℕ) :
    RtOutc Lq (fun (_ : Hdr) v => shdU1_outcV tag Rp wDigest bOutRow v)
      (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
      (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1) :=
  rcOutcAt Lq hL20 tag (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow)
    shdP_stgDim shdU1_blkDim 27 2 1 256 280 28 1
    (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 14 + 280 ≤ 2 ^ 15; norm_num)

theorem shdU1_hPout {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    ∀ (_ : Hdr) v, StgSame (shdU1_P0out tag Rp wDigest bOutRow) (shdU1_outcV tag Rp wDigest bOutRow v).bp := by
  intro _ v
  refine ⟨(rc_outcV_draws tag (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow)
      shdP_stgDim shdU1_blkDim 27 2 1 256 280 v).symm, ?_⟩
  exact congrArg Exec.Block.Geom.slots
    (rc_outcV_geom tag (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow)
      shdP_stgDim shdU1_blkDim 27 2 1 256 280 v).symm

theorem shdU1_P0out_slots (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    (shdU1_P0out tag Rp wDigest bOutRow).geom.slots
      = [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)] :=
  (shdP_outcLay_nums Rp wDigest).2.2.2

theorem shdU1_hNout (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    ∀ k, k < (shdU1_P0out tag Rp wDigest bOutRow).geom.slots.length →
      0 < stgN (shdU1_P0out tag Rp wDigest bOutRow) k
        ∧ stgN (shdU1_P0out tag Rp wDigest bOutRow) k
          * (slotShape (shdU1_P0out tag Rp wDigest bOutRow) k).2.2 + 2 ≤ 512 := by
  have hsl := shdU1_P0out_slots tag Rp wDigest bOutRow
  intro k hk
  rw [hsl] at hk
  simp only [stgN, slotShape, hsl]
  revert k hk
  decide

theorem shdU1_hN64O (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    ∀ k, k < (shdU1_P0out tag Rp wDigest bOutRow).geom.slots.length →
      stgN (shdU1_P0out tag Rp wDigest bOutRow) k < 64 := by
  have hsl := shdU1_P0out_slots tag Rp wDigest bOutRow
  intro k hk
  rw [hsl] at hk
  simp only [stgN, slotShape, hsl]
  revert k hk
  decide

theorem shdU1_hwB (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    ∀ b, (shdU1_outcV tag Rp wDigest bOutRow b).geo.bLogN ≤ 14 :=
  fun _ => le_refl 14

theorem shdU1_outcPart_S (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1).S = 8 := by
  show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).geomSlots.length = 8
  rw [rc_outcLay_verdict, (shdP_outcLay_nums Rp wDigest).2.2.2]
  rfl

theorem shdU1_outcV_pub (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ) :
    (shdU1_outcV tag Rp wDigest bOutRow v).pub = rcVerdict (shdP_outcPub Rp wDigest) v :=
  rfl

theorem shdU1_outcV_tB (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ) :
    (shdU1_outcV tag Rp wDigest bOutRow v).pub.tBits = 7 := by
  show clog2 128 = 7
  exact shdP_clog2_128

theorem shdU1_outcV_bo (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ) :
    (shdU1_outcV tag Rp wDigest bOutRow v).pub.bOutLog = 19 := by
  show Nat.log2 (128 * 4096) = 19
  rw [show 128 * 4096 = 2 ^ 19 by norm_num]
  exact Nat.log2_two_pow

theorem shdU1_outcV_lift (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ) :
    (shdU1_outcV tag Rp wDigest bOutRow v).pub.lift = 0 := by
  show (shdP_outcPub Rp wDigest).ldo - (shdP_outcPub Rp wDigest).dBits = 0
  rw [(shdP_outcPub_logs Rp wDigest).2.1, (shdP_outcPub_logs Rp wDigest).2.2.2]

/-- **The W16R2 Shieldstral-1.0-3B T128 development classify-run domain string** (`run.rs:187`,
`RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV`:
`"hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16r2-dev-only/2"`, `73` bytes;
`startMsg` `85` bytes). -/
def shdU1_runDomain : List UInt8 :=
  [104, 97, 115, 104, 108, 105, 110, 101, 45, 122, 107, 45, 109, 114, 49, 47, 112, 114, 105, 118, 97, 116, 101, 45,
    99, 108, 97, 115, 115, 105, 102, 121, 45, 114, 117, 110, 45, 115, 104, 105, 101, 108, 100, 115, 116, 114, 97,
    108, 45, 51, 98, 45, 116, 49, 50, 56, 45, 119, 49, 54, 114, 50, 45, 100, 101, 118, 45, 111, 110, 108, 121, 47, 50]

theorem shdU1_runDomain_length : shdU1_runDomain.length = 73 := by decide

theorem shdU1_runDomain_eq_ascii :
    shdU1_runDomain
      = ("hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16r2-dev-only/2".toList.map
          fun c => UInt8.ofNat c.toNat) := by
  decide

theorem shdU1_runDomain_start_none : decodeLink (startMsg shdU1_runDomain) = none :=
  decodeLink_none_of_long _ (by decide) (by decide)

theorem shdU1_runDomain_start_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg shdU1_runDomain).length ≤ Lq :=
  le_trans (by decide : (startMsg shdU1_runDomain).length ≤ 100) (by omega)

end StageOutU1

/-! ## 5. Concrete W16R2 `shdU1_runV`, `shdU1_rtRun`, accessor equations, and `shdU1_rtProf_valid` -/

section RunInstU1

/-- **W16R2 boundary opening verifier** (`pcsAt tag 14 1 280`, `38` rows; `abbrev` so definitionally
equal to the inline lambda and to any matching `RunW16Kinds` definition). -/
abbrev shdU1_bndOpen {St : Type} (tag : MTag) (rows : ℕ) :
    (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr :=
  fun H _ _ root cl o t => pcsAt tag 14 1 280 H root rows cl o t

/-- Inline `RtPcs` contract for `shdU1_bndOpen` (`logN = 14`, `lr = 1`, `Q = 280`, `m = 70`, `rows` rows). -/
def shdU1_bndPcs {St : Type} (tag : MTag) (rows k : ℕ) :
    RtPcs (fun (s : St) H root cl o t => shdU1_bndOpen tag rows H s k root cl o t) :=
  rcPcsAt _ tag 14 1 280 rows (fun _ _ _ _ _ _ => rfl) (by norm_num) (by show 2 ^ 14 + 280 ≤ 2 ^ 15; norm_num)

/-- Concrete W16R2 D12a block profile at `shdU1_sgeom`, `vdChk check0`, and `shdU1_bndOpen tag 38`. -/
def shdU1_blockProf {Hdr : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :=
  d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
    bndCheck (shdU1_bndOpen tag 38)

/-- Concrete 26-layer W16R2 `RunV` built from `clsStart`, `shdP_incV`, `shdU1_blockProf`, and `shdU1_outcV`. -/
def shdU1_runV {Hdr : Type} (tag : MTag) (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) : RunV Hdr :=
  classifyRunV 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (shdU1_blockProf tag Pk check0 paths digest bndCheck)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)

/-- Concrete W16R2 `RtRun` built via `rcRunClassifyAt 26` directly on `shdU1_Pk0` (marked `@[irreducible]`
below after proving its accessor equations and `shdU1_rtProf_valid`). -/
noncomputable def shdU1_rtRun {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    RtRun (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow
      (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck) key domain Lq :=
  rcRunClassifyAt 26 preA preB (clsStart domain key hw)
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
    (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
    (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
    bndCheck (shdU1_bndOpen tag 38) key domain Lq hL20
    (clsHdrOf hw) 8 0 (ab_hstart domain key hw) (ab_hhdr preA preB hw Lq hhdrFit)
    tag (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow) shdP_stgDim shdP_epDim 2 3 256 256
    (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num) (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num)
    (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim 27 2 1 256 280
    (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num) (by show 2 ^ 14 + 280 ≤ 2 ^ 15; norm_num)
    rcCx0 (fun _ => 1) rfl
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_bndPcs tag 38)
    (fun _ => 2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem shdU1_rtRun_hdr {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    ∀ s, RtRun.hdr
      (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) s = clsHdrOf hw s :=
  fun _ => rfl

theorem shdU1_rtRun_σs {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    RtRun.σs
      (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck)
      = rtParts
        (classifyRunV 26 preA preB (clsStart domain key hw)
          (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
          (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
          (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
            (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)) (vdChk check0) paths digest
            (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
          (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
          (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28))
        (rtIncSeg (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
          (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28) rcCx0
          (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256))
        (fun k => rtBlockSeg (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)) (vdChk check0) paths digest
          (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) k
          (rtBlockPart (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) 23 (111 + 2504) 70 (45 + 2606) 70
            (1 + 1 + 38) 2 70))
        (rtOutcSeg (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
          (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
          (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)) :=
  rfl

theorem shdU1_rtRun_pf {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).pf
      = ⟨8, 0, [rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256]
          ++ (List.range 26).map (fun k =>
            rtBlockPart (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) 23 (111 + 2504) 70 (45 + 2606) 70
              (1 + 1 + 38) 2 70)
          ++ [rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1]⟩ :=
  rfl

theorem shdU1_rtRun_rd {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).rd
      = (rcRunClassifyAt 26 preA preB (clsStart domain key hw)
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38) key domain Lq hL20
          (clsHdrOf hw) 8 0 (ab_hstart domain key hw) (ab_hhdr preA preB hw Lq hhdrFit)
          tag (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow) shdP_stgDim shdP_epDim 2 3 256 256
          (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
          (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num)
          (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim 27 2 1 256 280
          (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
          (by show 2 ^ 14 + 280 ≤ 2 ^ 15; norm_num)
          rcCx0 (fun _ => 1) rfl
          (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
          (shdU1_bndPcs tag 38)
          (fun _ => 2)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).rd :=
  rfl

private theorem shdU1_rtPart_sqs_bounds (p : RtPart)
    (hS : p.S ≤ 64)
    (hA : 0 < p.wA ∧ p.wA ≤ 2 ^ 20) (hmA : 0 < p.mA ∧ p.mA ≤ 2 ^ 20)
    (hH : 0 < p.wH ∧ p.wH ≤ 2 ^ 20) (hmH : 0 < p.mH ∧ p.mH ≤ 2 ^ 20)
    (hX : 0 < p.wX ∧ p.wX ≤ 2 ^ 20) (hmX : 0 < p.mX ∧ p.mX ≤ 2 ^ 20) :
    ∀ n ∈ p.sqs, 0 < n ∧ n ≤ 2 ^ 61 := by
  intro n hn
  simp only [RtPart.sqs, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem shdU1_incPart_nums (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig)
    (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    let pin := rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256
    pin.len = 605 ∧ pin.sq = 515 ∧ (∀ n ∈ pin.sqs, 0 < n ∧ n ≤ 2 ^ 61) := by
  intro pin
  obtain ⟨hti, hvoc, hep, _, hm⟩ := shdP_incPub_logs Rp embDigest embFold
  obtain ⟨ha, hh, _, hsl⟩ := shdP_incLay_nums Rp embDigest embFold
  have hepc : clog2 (shdP_incPub Rp embDigest embFold).inEpWords = 8 := by rw [hep, shdP_clog2_256]
  have hsl_len : shapeLen ((shdP_incV tag Rp embDigest embFold bInRow).bp rcCx0) 0
      (shdP_incV tag Rp embDigest embFold bInRow).geom.slots = 167 := by
    rw [shapeLen_eq]
    change shapeLenW (incDraws (shdP_incPub Rp embDigest embFold)) 0
      (incLay (shdP_incPub Rp embDigest embFold) 14).geomSlots = 167
    rw [hsl]
    simp only [shapeLenW, incDraws, hepc, hti, hvoc]
  have hsl_sq : shapeSq ((shdP_incV tag Rp embDigest embFold bInRow).bp rcCx0) 0
      (shdP_incV tag Rp embDigest embFold bInRow).geom.slots = 102 := by
    rw [shapeSq_eq]
    change shapeSqW (incDraws (shdP_incPub Rp embDigest embFold)) 0
      (incLay (shdP_incPub Rp embDigest embFold) 14).geomSlots = 102
    rw [hsl]
    simp only [shapeSqW, incDraws, hepc, hti, hvoc]
  have hlen : pin.len = 605 := by
    dsimp only [pin, rcIncPart, RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA,
      incAGroups, incHGroups]
    rw [hsl_len]
    dsimp only [shdP_incV, incVAt, IncV.lay, shdP_incGeo]
    rw [hm, ha, hh]
  have hsq : pin.sq = 515 := by
    dsimp only [pin, rcIncPart, RtPart.sq]
    rw [hsl_sq]
    dsimp only [shdP_incV, incVAt, IncV.lay, shdP_incGeo]
    rw [hm, ha, hh]
  refine ⟨hlen, hsq, shdU1_rtPart_sqs_bounds pin ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    · dsimp only [pin, rcIncPart, shdP_incV, incVAt, IncV.lay, shdP_incGeo, incAGroups, incHGroups]
      try rw [ha]
      try rw [hh]
      norm_num

private theorem shdU1_outcPart_nums (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    let pout := rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1
    pout.len = 803 ∧ pout.sq = 649 ∧ (∀ n ∈ pout.sqs, 0 < n ∧ n ≤ 2 ^ 61) := by
  intro pout
  obtain ⟨hllo, hldo, hltab, hdb⟩ := shdP_outcPub_logs Rp wDigest
  obtain ⟨ha, hh, _, hsl⟩ := shdP_outcLay_nums Rp wDigest
  have hsl_len : shapeLen (shdU1_outcV tag Rp wDigest bOutRow 0).bp 0
      (shdU1_outcV tag Rp wDigest bOutRow 0).geom.slots = 290 := by
    rw [shapeLen_eq]
    change shapeLenW (outcDraws (rcVerdict (shdP_outcPub Rp wDigest) 0)) 0
      (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).geomSlots = 290
    rw [rc_outcDraws_verdict, rc_outcLay_verdict, hsl]
    simp only [shapeLenW, outcDraws, OutcPub.toLog, hdb, hllo, hldo, hltab]
  have hsl_sq : shapeSq (shdU1_outcV tag Rp wDigest bOutRow 0).bp 0
      (shdU1_outcV tag Rp wDigest bOutRow 0).geom.slots = 173 := by
    rw [shapeSq_eq]
    change shapeSqW (outcDraws (rcVerdict (shdP_outcPub Rp wDigest) 0)) 0
      (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).geomSlots = 173
    rw [rc_outcDraws_verdict, rc_outcLay_verdict, hsl]
    simp only [shapeSqW, outcDraws, OutcPub.toLog, hdb, hllo, hldo, hltab]
  have hlen : pout.len = 803 := by
    dsimp only [pout, rcOutcPart, RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA,
      outcAGroups, outcHGroups]
    rw [hsl_len]
    dsimp only [shdU1_outcV, outcVAt, OutcV.lay, shdP_outcGeo]
    rw [rc_outcLay_verdict, ha, hh]
  have hsq : pout.sq = 649 := by
    dsimp only [pout, rcOutcPart, RtPart.sq]
    rw [hsl_sq]
    dsimp only [shdU1_outcV, outcVAt, OutcV.lay, shdP_outcGeo]
    rw [rc_outcLay_verdict, ha, hh]
  refine ⟨hlen, hsq, shdU1_rtPart_sqs_bounds pout ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    · dsimp only [pout, rcOutcPart, shdU1_outcV, outcVAt, OutcV.lay, shdP_outcGeo, outcAGroups, outcHGroups]
      try rw [rc_outcLay_verdict]
      try rw [ha]
      try rw [hh]
      norm_num

private theorem shdU1_blkPart_nums (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    let pb := rtBlockPart (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) 23 (111 + 2504) 70 (45 + 2606) 70
      (1 + 1 + 38) 2 70
    pb.len = 6954 ∧ pb.sq = 6451 ∧ (∀ n ∈ pb.sqs, 0 < n ∧ n ≤ 2 ^ 61) := by
  intro pb
  have hP := shdU1_Pk0_isShieldW16 tag ioIn ioOut checkOpening Rp k
  have hsl_len : shapeLen (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) 0
      (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.slots = 1258 := by
    rw [shapeLen_eq, hP.hdr, hP.hsl]
    exact w16r2_shield_counts.1
  have hsl_sq : shapeSq (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) 0
      (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.slots = 819 := by
    rw [shapeSq_eq, hP.hdr, hP.hsl]
    exact w16r2_shield_counts.2
  have hag : (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.aGroups = 36 := hP.hag
  have hhg : (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.hGroups = 9 := hP.hhg
  have hlen : pb.len = 6954 := by
    simp only [pb, rtBlockPart, RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA,
      hsl_len, hag, hhg]
  have hsq : pb.sq = 6451 := by
    simp only [pb, rtBlockPart, RtPart.sq, hsl_sq]
  refine ⟨hlen, hsq, shdU1_rtPart_sqs_bounds pb ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    · dsimp only [pb, rtBlockPart]
      norm_num

private theorem map_const_range_sum_u1 (n c : ℕ) :
    ((List.range n).map (fun _ => c)).sum = n * c := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Nat.succ_mul]

private theorem flatMap_sqs_sum_u1 : ∀ ps : List RtPart, (ps.flatMap RtPart.sqs).sum = (ps.map RtPart.sq).sum
  | [] => rfl
  | p :: ps => by
    simp only [List.flatMap_cons, List.sum_append, RtPart.sqs_sum, List.map_cons, List.sum_cons, flatMap_sqs_sum_u1 ps]

private theorem map_const_range_take_sum_u1 (n k c : ℕ) (hk : k ≤ n) :
    (((List.range n).map (fun _ => c)).take k).sum = k * c := by
  have htake : ((List.range n).map (fun _ => c)).take k = (List.range k).map (fun _ => c) := by
    rw [← List.map_take, List.take_range]
    rw [Nat.min_eq_left hk]
  rw [htake, map_const_range_sum_u1]

theorem shdU1_rtRun_parts_length {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).pf.parts.length = 28 := by
  rw [shdU1_rtRun_pf]
  simp

theorem shdU1_rtRun_off_0 {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).pf.off 0 = 8 := by
  rw [RtProf.off_zero, shdU1_rtRun_pf]

theorem shdU1_rtRun_off_blk {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (k : ℕ) (hk : k ≤ 26) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).pf.off (k + 1) = 8 + 605 + k * 6954 := by
  rw [shdU1_rtRun_pf]
  unfold RtProf.off
  dsimp only
  have hin_len := (shdU1_incPart_nums tag Rp embDigest embFold bInRow).1
  have hblk_len : ∀ j, (rtBlockPart (shdU1_Pk0 tag ioIn ioOut checkOpening Rp j) 23 (111 + 2504) 70 (45 + 2606) 70
      (1 + 1 + 38) 2 70).len = 6954 := fun j => (shdU1_blkPart_nums tag ioIn ioOut checkOpening Rp j).1
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, hin_len, hblk_len,
    List.cons_append, List.nil_append, List.take_succ_cons, List.sum_cons]
  rw [List.take_append_of_le_length (by simp [hk]), map_const_range_take_sum_u1 26 k 6954 hk]
  omega

theorem shdU1_rtRun_off_27 {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).pf.off 27 = 181417 :=
  (shdU1_rtRun_off_blk Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck 26 le_rfl).trans (by norm_num)

theorem shdU1_rtRun_len {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).pf.len = 182220 := by
  rw [shdU1_rtRun_pf]
  unfold RtProf.len
  dsimp only
  have hin_len := (shdU1_incPart_nums tag Rp embDigest embFold bInRow).1
  have hout_len := (shdU1_outcPart_nums tag Rp wDigest bOutRow).1
  have hblk_len : ∀ j, (rtBlockPart (shdU1_Pk0 tag ioIn ioOut checkOpening Rp j) 23 (111 + 2504) 70 (45 + 2606) 70
      (1 + 1 + 38) 2 70).len = 6954 := fun j => (shdU1_blkPart_nums tag ioIn ioOut checkOpening Rp j).1
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.sum_append, List.sum_cons,
    List.sum_nil, Function.comp_def, hin_len, hout_len, hblk_len, map_const_range_sum_u1]
  norm_num

theorem shdU1_rtRun_sq {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).pf.sqs.sum = 168890 := by
  rw [shdU1_rtRun_pf]
  unfold RtProf.sqs
  dsimp only
  rw [List.replicate_zero, List.nil_append, flatMap_sqs_sum_u1]
  have hin_sq := (shdU1_incPart_nums tag Rp embDigest embFold bInRow).2.1
  have hout_sq := (shdU1_outcPart_nums tag Rp wDigest bOutRow).2.1
  have hblk_sq : ∀ j, (rtBlockPart (shdU1_Pk0 tag ioIn ioOut checkOpening Rp j) 23 (111 + 2504) 70 (45 + 2606) 70
      (1 + 1 + 38) 2 70).sq = 6451 := fun j => (shdU1_blkPart_nums tag ioIn ioOut checkOpening Rp j).2.1
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.sum_append, List.sum_cons,
    List.sum_nil, Function.comp_def, hin_sq, hout_sq, hblk_sq, map_const_range_sum_u1]
  norm_num

/-- **`hv : (shdU1_rtRun ...).pf.Valid` PROVED OUTRIGHT** for the 26-block W16U1 Shieldstral run
(`hdrLen = 8`, `168,890` squeezes `< 2^64`, `182,220` operations `≤ 2^21`). -/
theorem shdU1_rtProf_valid {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck).pf.Valid := by
  have hsq_eq := shdU1_rtRun_sq Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  have hlen_eq := shdU1_rtRun_len Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest
    bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hpf := shdU1_rtRun_pf Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  have hin_b := (shdU1_incPart_nums tag Rp embDigest embFold bInRow).2.2
  have hout_b := (shdU1_outcPart_nums tag Rp wDigest bOutRow).2.2
  have hblk_b : ∀ k, ∀ n ∈ (rtBlockPart (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) 23 (111 + 2504) 70 (45 + 2606) 70
      (1 + 1 + 38) 2 70).sqs, 0 < n ∧ n ≤ 2 ^ 61 :=
    fun k => (shdU1_blkPart_nums tag ioIn ioOut checkOpening Rp k).2.2
  have hmemb : ∀ n ∈ (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest
      bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).pf.sqs, 0 < n ∧ n ≤ 2 ^ 61 := by
    intro n hn
    rw [hpf] at hn
    unfold RtProf.sqs at hn
    dsimp only at hn
    rw [List.replicate_zero, List.nil_append, List.mem_flatMap] at hn
    obtain ⟨p, hp, hnp⟩ := hn
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hp
    rcases hp with (rfl | ⟨k, _, rfl⟩) | rfl
    · exact hin_b n hnp
    · exact hblk_b k n hnp
    · exact hout_b n hnp
  exact
    { hdr := by rw [hpf]; dsimp only; norm_num
      pos := fun n hn => (hmemb n hn).1
      le := fun n hn => (hmemb n hn).2
      sq := by rw [hsq_eq]; norm_num
      len := by rw [hlen_eq]; norm_num }

attribute [irreducible] shdU1_rtRun

end RunInstU1

end ZK60.ProtocolClassify
