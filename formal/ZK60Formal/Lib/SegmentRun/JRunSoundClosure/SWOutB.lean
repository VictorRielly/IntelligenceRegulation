/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 28: **OUT-C's W16R2 stage lemmas, generic in the
column extractor** (FINDING J7c-2 for OUT-C: at S OUT-C's openings are checked at rule `lrV2`, one salted query per
leaf, so v1's extraction reads no column at S's roots). Each twin is its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged; already-twinned names (`SWLam`, `SWBaseA`,
`SWBaseB`, `SWOpen`, `SWRun`, the earlier `SWOut*` files) are used in place of their originals.

Twins (sources `RunStgShieldOutDzcV`, `RunStgShieldOutCube`, `RunStgShieldDg`, `RunStgShieldOutEval`, `RunStgShieldOutLzc`): the identities `outc_identAG`, `outc_identHG`, the helper planes `shdOutcHdG`, `outc_dzc_valsG`, `outc_pd_spT_degG`, `stgΦB_host_evalG`, `outc_lzc_clausesG`, `outc_lzc_valsG`.

No premise added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's salted extractor `SWExt.cxS` (`L = 2^20`, `6`
rows): an opened column is read, and a twin of this file reads S's extractor (honest); failure control: the empty log
opens no column, so the extractor is not constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutA
import ZK60Formal.RunStgShieldOutDzcV
import ZK60Formal.RunStgShieldDg
import ZK60Formal.RunStgShieldOutEval
import ZK60Formal.RunStgShieldOutLzc
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutB

open ZK60.ProtocolClassify
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV (OutcPub outcLay ocC_LIMB ocC_X ocC_MULT ocH_LO ocH_D0 ocH_GU8 ocH_U tagU8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **An `A_out` plane table at `(c, 0)` is `shdOutcAG`.** -/
theorem outc_identAG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hlc : 0 < Vo.bp.logCols) {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) (off mr : ℕ)
    (hlog : (outcLay Vo.pub Vo.geo.bLogN).aLog.getD off 0 = 12) :
    stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1
        (fun i : Fin N => (bit (cptS 12 c i) : K))
        (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff off, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD off 0,
          rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).aLog.getD off 0), mr, 0⟩)
      = shdOutcAG U xE O rA iA off w c := by
  have hNlt : 12 < N := by omega
  refine (stgTabK_priv_cptS U hbij hU Vo.bp _ rA ogStage.lc ogStage.Q
    (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA w) (by decide) 12 c hN _ (by intro _; rfl)
    (by exact List.cons_ne_nil _ _) (by show 0 < (outcLay Vo.pub Vo.geo.bLogN).aLog.getD off 0; omega)
    (by simp [rhoC]) (by exact hlc)
    (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
  rw [privZ_eq_planeZ U _ _ _ _ 12 c hNlt _ [((outcLay O 14).aOff off, Fp2.one)] .a
    (by show [((outcLay Vo.pub Vo.geo.bLogN).aOff off, Fp2.one)] = _; rw [hGb, hOL]) hlog rfl]
  rfl

/-- **An `H_out` helper table at `(c, 0)` is the helper plane.** -/
theorem outc_identHG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hlc : 0 < Vo.bp.logCols) {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) (pl mr : ℕ)
    (hlog : (outcLay Vo.pub Vo.geo.bLogN).hLog.getD pl 0 = 12) :
    stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1
        (fun i : Fin N => (bit (cptS 12 c i) : K))
        (.priv ⟨.h, [(((outcLay Vo.pub Vo.geo.bLogN).hOff pl).1, Fp2.one),
            (((outcLay Vo.pub Vo.geo.bLogN).hOff pl).2, Block.fp2U)],
          (outcLay Vo.pub Vo.geo.bLogN).hLog.getD pl 0, rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).hLog.getD pl 0), mr, 0⟩)
      = Block.Join.planeZ U ogStage.lc rH ogStage.Q
          (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)
          ⟨.h, [(((outcLay O 14).hOff pl).1, Fp2.one), (((outcLay O 14).hOff pl).2, Block.fp2U)], 12, [], 0, 0⟩ c := by
  have hNlt : 12 < N := by omega
  refine (stgTabK_priv_cptS U hbij hU Vo.bp _ rH ogStage.lc ogStage.Q
    (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) (by decide) 12 c hN _ (by intro _; rfl)
    (by exact List.cons_ne_nil _ _) (by show 0 < (outcLay Vo.pub Vo.geo.bLogN).hLog.getD pl 0; omega)
    (by simp [rhoC]) (by exact hlc)
    (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
  rw [privZ_eq_planeZ U _ _ _ _ 12 c hNlt _
    [(((outcLay O 14).hOff pl).1, Fp2.one), (((outcLay O 14).hOff pl).2, Block.fp2U)] .h
    (by show [(((outcLay Vo.pub Vo.geo.bLogN).hOff pl).1, Fp2.one),
        (((outcLay Vo.pub Vo.geo.bLogN).hOff pl).2, Block.fp2U)] = _; rw [hGb, hOL]) hlog rfl]

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **The helpers `h_lo`, `h_d0 … h_d5`, `h_gu8`, `u` as the `H_out` planes at the view `w`.** -/
noncomputable def shdOutcHdG (U : K) (xE : ColEx Lq) (O : OutcPub) (rH iH : ℕ) (w : StgVw Lq) :
    OutCHelpers K 12 12 12 12 :=
  (fun z => Block.Join.planeZ U ogStage.lc rH ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)
      ⟨.h, [(((outcLay O 14).hOff ocH_LO).1, Fp2.one), (((outcLay O 14).hOff ocH_LO).2, Block.fp2U)], 12, [], 0, 0⟩ z,
   fun k c => Block.Join.planeZ U ogStage.lc rH ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)
      ⟨.h, [(((outcLay O 14).hOff (ocH_D0 + k.val)).1, Fp2.one),
        (((outcLay O 14).hOff (ocH_D0 + k.val)).2, Block.fp2U)], 12, [], 0, 0⟩ c,
   fun c => Block.Join.planeZ U ogStage.lc rH ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)
      ⟨.h, [(((outcLay O 14).hOff ocH_GU8).1, Fp2.one), (((outcLay O 14).hOff ocH_GU8).2, Block.fp2U)], 12, [], 0,
        0⟩ c,
   fun j => Block.Join.planeZ U ogStage.lc rH ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)
      ⟨.h, [(((outcLay O 14).hOff ocH_U).1, Fp2.one), (((outcLay O 14).hOff ocH_U).2, Block.fp2U)], 12, [], 0, 0⟩ j)

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **DZC'S PAIR TERM ON THE STAGE'S TABLES IS THE `shdOutcDenG` FORM.** -/
theorem outc_dzc_valsG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq) (ch : List Fp2)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hlc : 0 < Vo.bp.logCols) {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) (k : Fin 6) :
    dzcPairG U ((ch.getD 1 Fp2.zero).toK U) (((ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))).toK U)
        (fun idx => ((outcDzcRest Vo.pub Vo.geo).map
          (stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1
            (fun i : Fin N => (bit (cptS 12 c i) : K)))).getD (idx - 1) 0) k.val
      = (shdOutcHdG U xE O rH iH w).2.1 k c
          * shdOutcDenG U xE O rA iA w ((ch.getD 1 Fp2.zero).toK U)
            ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx1 k) c
          * shdOutcDenG U xE O rA iA w ((ch.getD 1 Fp2.zero).toK U)
            ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx2 k) c
        - (shdOutcDenG U xE O rA iA w ((ch.getD 1 Fp2.zero).toK U)
            ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx1 k) c
          + shdOutcDenG U xE O rA iA w ((ch.getD 1 Fp2.zero).toK U)
            ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx2 k) c) := by
  set f := stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1
    (fun i : Fin N => (bit (cptS 12 c i) : K)) with hf
  set α := (ch.getD 1 Fp2.zero).toK U with hα
  have hgK : ((ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))).toK U
      = (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF) := gU8_toK U ch
  -- the planes
  have hplane : ∀ p : ℕ, p < 12 → ((outcDzcRest Vo.pub Vo.geo).map f).getD (1 + p) 0
      = shdOutcAG U xE O rA iA (ocC_X + p) w c := by
    intro p hp
    rw [getD_map_lt (outcDzcRest Vo.pub Vo.geo) f (1 + p) (by rw [outcDzcRest_length]; omega) (.pub []),
      dzcRest_getD_plane Vo.pub Vo.geo p hp]
    refine outc_identAG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN c (ocC_X + p) _ ?_
    rw [← hldo]
    interval_cases p <;> rfl
  -- the helpers
  have hhelp : ((outcDzcRest Vo.pub Vo.geo).map f).getD (14 + k.val) 0 = (shdOutcHdG U xE O rH iH w).2.1 k c := by
    rw [getD_map_lt (outcDzcRest Vo.pub Vo.geo) f (14 + k.val) (by rw [outcDzcRest_length]; omega) (.pub []),
      dzcRest_getD_helper Vo.pub Vo.geo k.val k.isLt]
    refine (outc_identHG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN c (ocH_D0 + k.val) _ ?_).trans rfl
    rw [← hldo]
    have hk := k.isLt
    interval_cases (k.val) <;> rfl
  -- one lookup's denominator
  have hden : ∀ j : Fin 12,
      denK U α (((ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))).toK U)
          (fun idx => ((outcDzcRest Vo.pub Vo.geo).map f).getD (idx - 1) 0)
          (2 + (dzcLks.getD j.val (0, 0, 0)).1) (dzcLks.getD j.val (0, 0, 0)).2.1 (dzcLks.getD j.val (0, 0, 0)).2.2
        = shdOutcDenG U xE O rA iA w α ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) j c := by
    intro j
    rw [dzcLks_getD j]
    unfold denK shdOutcDenG
    dsimp only
    rw [show 2 + (dLookPl j).val - 1 = 1 + (dLookPl j).val by omega, hplane (dLookPl j).val (dLookPl j).isLt,
      kI_int_toK U _ (dLookCst_bd j).1 (dLookCst_bd j).2,
      Fp.toGF_fromI64 _ (dLookCoef_bd j).1 (dLookCoef_bd j).2, map_intCast, hgK]
  have h1 : denK U α (((ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))).toK U)
      (fun idx => ((outcDzcRest Vo.pub Vo.geo).map f).getD (idx - 1) 0)
      (2 + (dzcLks.getD (2 * k.val) (0, 0, 0)).1) (dzcLks.getD (2 * k.val) (0, 0, 0)).2.1
      (dzcLks.getD (2 * k.val) (0, 0, 0)).2.2
      = shdOutcDenG U xE O rA iA w α ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx1 k) c :=
    hden (pIdx1 k)
  have h2 : denK U α (((ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))).toK U)
      (fun idx => ((outcDzcRest Vo.pub Vo.geo).map f).getD (idx - 1) 0)
      (2 + (dzcLks.getD (2 * k.val + 1) (0, 0, 0)).1) (dzcLks.getD (2 * k.val + 1) (0, 0, 0)).2.1
      (dzcLks.getD (2 * k.val + 1) (0, 0, 0)).2.2
      = shdOutcDenG U xE O rA iA w α ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx2 k) c :=
    hden (pIdx2 k)
  unfold dzcPairG
  dsimp only
  rw [h1, h2, show 15 + k.val - 1 = 14 + k.val by omega, hhelp]

end Sec

section Sec
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (xE : ColEx L)

omit [Fintype K] [DecidableEq K] in
theorem outc_pd_spT_degG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) :
    IndDegLE (Block.slotShape P0 3).2.2
      (stgSpT U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd 3) := by
  let O := Vo.pub; let G := Vo.geo; let L0 := outcLay O G.bLogN
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  exact (stgSpT_eval_and_degG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v
    hlc hIO_vac bga hd 3 O.dBits 1 2 rfl
    [.priv ⟨.a, [(L0.aOff ocC_Y, Fp2.one)], L0.aLog.getD ocC_Y 0,
       fixedC (List.replicate O.lift Fp2.zero) ++ rhoC 0 O.dBits,
       L0.aMaskBase + 2 * (L0.prefixA 3 + 0), 0⟩,
     .pub (wTab O.dPad (O.wDelta.take O.d))]
    pdPoly [] (outcDefPD_ok O G)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_fixed_rho _ _ _ _ _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun g => g 0 * g 1)
    (fun vals _ => by unfold pdPoly; rw [Fp2.toK_mul U hU, vg_toK_map, vg_toK_map])
    (fun g hg => IndDegLE.mul (hg 0) (hg 1))).2

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

open Classical in
/-- **A HOST `stgΦB` AT ONE DRAW IS ITS TABLE SIDE'S CUBE SUM MINUS `ν` TIMES THE HOSTED SLOT'S.** -/
theorem stgΦB_host_evalG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc) (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k hSlot nuIdx n e sdeg m : ℕ)
    (hhd : hd.length = k) (hhSlot : hSlot < k) (hnu : nuIdx < P0.draws k)
    (hm : m ≤ P0.draws k) (hmn : m ≤ n)
    (hkind : P.kind k = .host) (hsh : Block.slotShape P k = (n, e, sdeg))
    (hdegH : IndDegLE (Block.slotShape P0 hSlot).2.2
      (stgSpT U hbij P0 P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd hSlot))
    (restTabs : List Block.Tab) (poly : List Fp2 → Fp2) (y : Fin (P0.draws k) → K)
    (hdef : P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y)
      = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, poly,
          [(hSlot, (stgWords U hbij y).getD nuIdx Fp2.zero)]⟩)
    (hok : ∀ t ∈ restTabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyK : (ℕ → K) → K)
    (hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (poly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDeg : ∀ g : ℕ → (Fin (stgN P0 k) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyK (fun idx => g idx x))) :
    stgΦB U hbij P0 P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd k (stgWords U hbij y)
      = (if tabsFit n restTabs then
          cubeSum (fun x : Fin (stgN P0 k) → K => polyK (fun idx => match idx with
            | 0 => eqDrawK m n e hm y x
            | j + 1 => (restTabs.map (stgTabK U hbij P
                (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD j 0))
        else 0)
        - y ⟨nuIdx, hnu⟩ * cubeSum (stgSpT U hbij P0 P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd hSlot) := by
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  have htake : (hd ++ [stgWords U hbij y]).take k = hd := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hgetD : (hd ++ [stgWords U hbij y]).getD k [] = stgWords U hbij y := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hhd]
  have hdef' : P.define k ⟨bga.1, bga.2.1, bga.2.2, (hd ++ [stgWords U hbij y]).take k⟩
      ((hd ++ [stgWords U hbij y]).getD k [])
      = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, poly,
          [(hSlot, (stgWords U hbij y).getD nuIdx Fp2.zero)]⟩ := by
    rw [htake, hgetD]; exact hdef
  have hok' : ∀ t ∈ (.eq ((stgWords U hbij y).take m) 0 :: restTabs), TabPrivOK pOk t := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · intro p hp; cases hp
    · exact hok t ht
  have hcan' : ∀ t ∈ (.eq ((stgWords U hbij y).take m) 0 :: restTabs), ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he; rcases List.mem_cons.mp ht with rfl | ht
    · cases he; exact fun a ha => stgWords_canon U hbij y a (List.mem_of_mem_take ha)
    · exact hcan t ht pt s he
  obtain ⟨heqSp, hdegSp⟩ := stgSpT_eval_and_degG U hbij hU xE P0 P hP lc h Q eC rA rH iA iH pOk csIO v
    hlc hIOd bga (hd ++ [stgWords U hbij y]) k n e sdeg hsh _ _ _ hdef' hok' hcan' polyK hpK hpDeg
  have hSpH : stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hSlot = stgSpT U hbij P0 P cs bga hd hSlot :=
    stgSpT_take U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hd hSlot (List.take_append_of_le_length (by omega))
  have hguard : IndDegLE (Block.slotShape P0 k).2.2 (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) k)
      ∧ ∀ hk ∈ ([(hSlot, (stgWords U hbij y).getD nuIdx Fp2.zero)] : List (ℕ × Fp2)),
          IndDegLE (Block.slotShape P0 hk.1).2.2 (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hk.1) := by
    refine ⟨hdegSp, fun hk hmem => ?_⟩
    rw [List.mem_singleton] at hmem; subst hmem
    dsimp only
    rw [hSpH]; exact hdegH
  unfold stgΦB
  rw [hdef]
  dsimp only
  rw [ite_eq_left hguard, hkind, heqSp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hSpH,
    stgWords_getD_toK U hbij y nuIdx hnu]
  have hfit_iff : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) ↔ tabsFit n restTabs := by
    constructor
    · exact fun hf t ht => hf t (List.mem_cons_of_mem _ ht)
    · intro hf t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · show 0 + ((stgWords U hbij y).take m).length ≤ n
        rw [List.length_take, stgWords_length]; omega
      · exact hf t ht
  congr 1
  by_cases hfit : tabsFit n restTabs
  · have hfit' : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := hfit_iff.mpr hfit
    simp only [hfit, hfit', ↓reduceIte]
    congr 1; funext x; congr 1; funext idx
    cases idx with
    | zero => exact stgTabK_eq_draw U hbij P cs m n e hm hmn y x
    | succ j => rfl
  · have hfit' : ¬ tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := fun hf => hfit (hfit_iff.mp hf)
    simp only [hfit, hfit', ↓reduceIte]
    unfold cubeSum; simp

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **OUTC-04 LZC'S HELPER RELATION AND PAD AT EVERY CUBE POINT, from its define polynomial vanishing at every
draw.** -/
theorem outc_lzc_clausesG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (hd : List (List Fp2)) (hhd : hd.length = 4)
    (hzero : ∀ y : Fin (P0.draws 4) → K, stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
      (OutcV.bga ch) hd 4 (stgWords U hbij y) = 0)
    (ll : ℕ) (hll0 : Vo.pub.llo = ll) (z : Fin ll → Bool) :
    let r : ℕ → K := fun j => ((outcLzcRest Vo.pub Vo.geo).map
      (stgTabK U hbij Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) ll 1
        (fun i : Fin (stgN P0 4) => (bit (cptS ll z i) : K)))).getD j 0
    r 4 * ((ch.getD 1 Fp2.zero).toK U - (r 3 + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF))) - 1 = 0
      ∧ (1 - r 0) * r 3 = 0 := by
  subst hll0
  intro r
  simp only [r]
  revert z
  set O := Vo.pub with hO
  set G := Vo.geo with hG
  set llo := O.llo with hllo
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  intro z
  set alpha := ch.getD 1 Fp2.zero with halpha_def
  set gU8 := (ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8)) with hgU8_def
  set kc := (kI O.verdict).add (kI O.c) with hkc_def
  have hdraws : P0.draws 4 = llo + 3 := by rw [hP.1]; show llo + 2 + 1 = llo + 3; omega
  have hN : stgN P0 4 = llo + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have halpha : alpha.Canon := Fp2.canon_getD hch 1
  have hgU8 : gU8.Canon := Fp2.canon_mulBase _ _
  have hj0 : llo < P0.draws 4 := by omega
  have hj1 : llo + 1 < P0.draws 4 := by omega
  have hj2 : llo + 2 < P0.draws 4 := by omega
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have hfit : tabsFit llo (outcLzcRest O G) := by
    intro t ht
    simp only [outcLzcRest, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · show (liveTab (2 ^ llo) OutcPub.lamBase O.limbs).length = 2 ^ llo
      simp [liveTab]
    · show (gTab (2 ^ llo) OutcPub.lamBase O.limbs O.verdict).length = 2 ^ llo
      simp [gTab]
    · show (supp 1 (2 ^ llo)).length = 2 ^ llo
      simp [supp]
    · trivial
    · trivial
  have hok : ∀ t ∈ outcLzcRest O G, TabPrivOK (fun _ => False) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_h_rho _ _ _ _ _
    exact absurd ht List.not_mem_nil
  have hcan : ∀ t ∈ outcLzcRest O G, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  have hk0 := kI_zero_toK U
  have hf1 := fromI64_one_alg (K := K)
  have hgK : gU8.toK U = (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF) := gU8_toK U ch
  -- the hosted slot's cube sum and the host term's cube sum do not depend on the draw
  set Cpd : K := cubeSum (stgSpT U hbij P0 Vo.bp cs (OutcV.bga ch) hd 3) with hCpd
  set Hs : K := cubeSum (fun x : Fin (stgN P0 4) → K =>
    let r' : ℕ → K := fun j => ((outcLzcRest O G).map (stgTabK U hbij Vo.bp cs llo 1 x)).getD j 0
    (r' 1 * r' 3) + (r' 2 * kc.toK U)) with hHs
  have hcl := clauses_host_of_combo (ZK60.Exec.two_ne_zero_K (K := K))
    (((outcLzcRest O G).map
        (stgTabK U hbij Vo.bp cs llo 1 (fun i : Fin (stgN P0 4) => (bit (cptS llo z i) : K)))).getD 4 0
      * (alpha.toK U - (((outcLzcRest O G).map
        (stgTabK U hbij Vo.bp cs llo 1 (fun i : Fin (stgN P0 4) => (bit (cptS llo z i) : K)))).getD 3 0
        + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF))) - 1)
    ((1 - ((outcLzcRest O G).map
        (stgTabK U hbij Vo.bp cs llo 1 (fun i : Fin (stgN P0 4) => (bit (cptS llo z i) : K)))).getD 0 0)
      * ((outcLzcRest O G).map
        (stgTabK U hbij Vo.bp cs llo 1 (fun i : Fin (stgN P0 4) => (bit (cptS llo z i) : K)))).getD 3 0)
    (Hs - Cpd) ?_
  · exact ⟨hcl.1, hcl.2.1⟩
  intro μ0 μ1 ν h0 h1 h2
  let y : Fin (P0.draws 4) → K := fun i =>
    if hi : i.val < llo then bit (z ⟨i.val, hi⟩)
    else if i.val = llo then μ0 else if i.val = llo + 1 then μ1 else ν
  have hy0 : y ⟨llo, hj0⟩ = μ0 := by simp [y]
  have hy1 : y ⟨llo + 1, hj1⟩ = μ1 := by simp [y]
  have hy2 : y ⟨llo + 2, hj2⟩ = ν := by simp [y]
  have hyb : ∀ a (ha : a < llo), y ⟨a, by omega⟩ = bit (z ⟨a, ha⟩) := by
    intro a ha
    simp [y, ha]
  have hZ : ∀ i ∈ Z_range (P0.draws 4) llo 3, y i ≠ 0 := by
    intro i hi
    simp only [Z_range, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases e0 : i.val = llo
    · have : i = ⟨llo, hj0⟩ := Fin.ext e0
      rw [this, hy0]; exact h0
    by_cases e1 : i.val = llo + 1
    · have : i = ⟨llo + 1, hj1⟩ := Fin.ext e1
      rw [this, hy1]; exact h1
    · have : i = ⟨llo + 2, hj2⟩ := Fin.ext (by show i.val = llo + 2; omega)
      rw [this, hy2]; exact h2
  have hdef := outcDefLZC_ok U hbij hU O G ⟨(OutcV.bga ch).1, (OutcV.bga ch).2.1, (OutcV.bga ch).2.2, hd⟩ hdraws y hZ
  have hev := stgΦB_host_evalG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v hlc hIO_vac
    (OutcV.bga ch) hd 4 3 (llo + 2) llo 1 4 llo hhd (by norm_num) hj2 (by omega) le_rfl rfl rfl
    (outc_pd_spT_degG U hbij xE hU P0 Vo hP lc h Q eC rA rH iA iH csIO v hlc (OutcV.bga ch) hd)
    (outcLzcRest O G)
    (lzcPoly (((stgWords U hbij y).drop llo).take 2) ((stgWords U hbij y).getD (llo + 2) Fp2.zero) alpha gU8 kc) y
    hdef hok hcan
    (fun g =>
      let helperK := 0 + 1 * ((g 5 * denK U (alpha.toK U) (gU8.toK U) g 4 1 0) - 1)
      let padK := (1 - g 1) * g 4
      let hostK := (g 2 * g 4) + (g 3 * kc.toK U)
      (g 0 * ((y ⟨llo, hj0⟩ * helperK) + (y ⟨llo + 1, hj1⟩ * padK))) + (y ⟨llo + 2, hj2⟩ * hostK))
    (fun vals hv => by
      unfold lzcPoly
      rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y llo 2 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y llo 2 1 (by norm_num) (by omega),
          Fp2.toK_add U _ _ Fp2.canon_zero (Fp2.canon_mul _ _), Fp2.toK_zero,
          Fp2.toK_mul U hU, Fp2.toK_one,
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) Fp2.canon_one, Fp2.toK_one,
          Fp2.toK_mul U hU, denW_toK U vals alpha gU8 halpha hgU8 4 1 0,
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_mul U hU, stgWords_getD_toK U hbij y (llo + 2) hj2,
          Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU]
      simp only [vg_toK_map, Nat.add_zero])
    (fun g hg => by
      have hh : IndDegLE 2 (fun x => (0 : K) + 1 * ((g 5 x * denK U (alpha.toK U) (gU8.toK U) (fun idx => g idx x) 4 1 0) - 1)) :=
        IndDegLE.add (IndDegLE.const 0)
          (IndDegLE.cmul 1 (IndDegLE.sub (IndDegLE.mul (hg 5) (indDegLE_denK U _ _ g hg 4 1 0)) (IndDegLE.const 1)))
      have hp : IndDegLE 2 (fun x => (1 - g 1 x) * g 4 x) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1)) (hg 4)
      have hho : IndDegLE 2 (fun x => (g 2 x * g 4 x) + (g 3 x * kc.toK U)) :=
        IndDegLE.add (IndDegLE.mul (hg 2) (hg 4)) (IndDegLE.mono (IndDegLE_mulc (hg 3) _) (by norm_num))
      exact IndDegLE.mono (IndDegLE.add
        (IndDegLE.mul (hg 0) (IndDegLE.add (IndDegLE.cmul _ hh) (IndDegLE.cmul _ hp)))
        (IndDegLE.mono (IndDegLE.cmul _ hho) (by norm_num))) (by norm_num))
  rw [hzero y, ite_eq_left hfit] at hev
  -- the table side: `eq · (μ0·helper + μ1·pad)` plus `ν · host`
  set F : (Fin (stgN P0 4) → K) → K := fun x =>
    let r' : ℕ → K := fun j => ((outcLzcRest O G).map (stgTabK U hbij Vo.bp cs llo 1 x)).getD j 0
    (y ⟨llo, hj0⟩ * (0 + 1 * ((r' 4 * (alpha.toK U - (((kI 0).toK U + gU8.toK U)
        + r' 3 * algebraMap GF K (Fp.fromI64 1).toGF))) - 1)))
      + (y ⟨llo + 1, hj1⟩ * ((1 - r' 0) * r' 3)) with hF
  set Hf : (Fin (stgN P0 4) → K) → K := fun x =>
    let r' : ℕ → K := fun j => ((outcLzcRest O G).map (stgTabK U hbij Vo.bp cs llo 1 x)).getD j 0
    (r' 1 * r' 3) + (r' 2 * kc.toK U) with hHf
  have hev' : (0 : K) = cubeSum (fun x : Fin (stgN P0 4) → K =>
      eqDrawK llo llo 1 (by omega) y x * F x + y ⟨llo + 2, hj2⟩ * Hf x) - y ⟨llo + 2, hj2⟩ * Cpd := hev
  have hsplit : cubeSum (fun x : Fin (stgN P0 4) → K =>
      eqDrawK llo llo 1 (by omega) y x * F x + y ⟨llo + 2, hj2⟩ * Hf x)
      = cubeSum (fun x : Fin (stgN P0 4) → K => eqDrawK llo llo 1 (by omega) y x * F x)
        + y ⟨llo + 2, hj2⟩ * cubeSum Hf := by
    unfold cubeSum
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hcube := cube_eqDraw_single (M := P0.draws 4) (N := stgN P0 4) llo (by omega) hN y z hyb F
  rw [hsplit, hcube] at hev'
  have hHs' : cubeSum Hf = Hs := rfl
  rw [hHs', hF] at hev'
  dsimp only at hev'
  rw [hy0, hy1, hy2, hk0, hf1, hgK] at hev'
  linear_combination (-1 : K) * hev'

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **LZC'S LIMB AND HELPER TABLES AT `(z, 0)` ARE THE `A_out` LIMB PLANE AND THE HELPER `h_lo`.** -/
theorem outc_lzc_valsG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hllo : Vo.pub.llo = 12)
    (hlc : 0 < Vo.bp.logCols) {N : ℕ} (hN : N = 13) (z : Fin 12 → Bool) :
    let cs := stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w
    shdLzcR U hbij Vo cs N z 3 = shdOutcAG U xE O rA iA ocC_LIMB w z
      ∧ shdLzcR U hbij Vo cs N z 4 = (shdOutcHdG U xE O rH iH w).1 z := by
  intro cs
  set P' := Vo.bp with hP'
  have hNlt : 12 < N := by omega
  have hal : (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_LIMB 0 = 12 := by
    rw [← hllo]; rfl
  have hhl : (outcLay Vo.pub Vo.geo.bLogN).hLog.getD ocH_LO 0 = 12 := by
    rw [← hllo]; rfl
  refine ⟨?_, ?_⟩
  · -- the `A_out` limb plane
    show stgTabK U hbij P' cs 12 1 _
      (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_LIMB, Fp2.one)],
        (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_LIMB 0, rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_LIMB 0),
        (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 4 + 0), 0⟩) = _
    refine (stgTabK_priv_cptS U hbij hU P' cs rA ogStage.lc ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA w) (by decide) 12 z hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_LIMB 0; omega)
      (by simp [rhoC]) (by exact hlc)
      (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 12 z hNlt _ [((outcLay O 14).aOff ocC_LIMB, Fp2.one)] .a
      (by show [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_LIMB, Fp2.one)] = _; rw [hGb, hOL]) hal rfl]
    rfl
  · -- the helper `h_lo`
    show stgTabK U hbij P' cs 12 1 _
      (.priv ⟨.h, [(((outcLay Vo.pub Vo.geo.bLogN).hOff ocH_LO).1, Fp2.one),
          (((outcLay Vo.pub Vo.geo.bLogN).hOff ocH_LO).2, Block.fp2U)],
        (outcLay Vo.pub Vo.geo.bLogN).hLog.getD ocH_LO 0, rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).hLog.getD ocH_LO 0),
        (outcLay Vo.pub Vo.geo.bLogN).hMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixH 4 + 0), 0⟩) = _
    refine (stgTabK_priv_cptS U hbij hU P' cs rH ogStage.lc ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) (by decide) 12 z hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < (outcLay Vo.pub Vo.geo.bLogN).hLog.getD ocH_LO 0; omega)
      (by simp [rhoC]) (by exact hlc)
      (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 12 z hNlt _
      [(((outcLay O 14).hOff ocH_LO).1, Fp2.one), (((outcLay O 14).hOff ocH_LO).2, Block.fp2U)] .h
      (by show [(((outcLay Vo.pub Vo.geo.bLogN).hOff ocH_LO).1, Fp2.one),
          (((outcLay Vo.pub Vo.geo.bLogN).hOff ocH_LO).2, Block.fp2U)] = _; rw [hGb, hOL]) hhl rfl]
    rfl

end Sec

/-! ## Non-vacuity -/

/-- Premises (failure control): at `L ≥ 2^20` S's salted extractor reads no column from the empty log. Honest: it reads
an opened column, and this file's twins read it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (c : ColR 6) (rb : Option (List UInt8)),
    cxS tag L h64 1 6 [] rb 0 ≠ c.1
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * 6 ≤ L) (s ℓ sib root : Dig) (c : ColR 6),
      ℓ ≠ root →
        cxS tag L h64 1 6
          [((saltedMerkleEncB tag L 6 h64 hr).leafQ s c, ℓ), ((saltedMerkleEncB tag L 6 h64 hr).nodeQ ℓ sib, root)]
          (some root.toList) 0 = c.1)
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub) (iA : ℕ) (v : StgVw L),
      shdOutcLimbG (1 : GF) (cxS tag L h64) O iA v
        = stgPlBG (1 : GF) (cxS tag L h64) ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_LIMB)
          12 v

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), ⟨le_rfl, fun tag h64 c rb => SWOutA.fx_nil_ne tag h64 c rb⟩,
    fun tag h64 hr s ℓ sib root c hne => cxS_two tag (2 ^ 20) h64 6 hr s ℓ sib root c hne,
    fun _ _ _ _ _ => rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutB
