/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 29: **OUT-C's W16R2 stage lemmas, generic in the
column extractor** (FINDING J7c-2 for OUT-C: at S OUT-C's openings are checked at rule `lrV2`, one salted query per
leaf, so v1's extraction reads no column at S's roots). Each twin is its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged; already-twinned names (`SWLam`, `SWBaseA`,
`SWBaseB`, `SWOpen`, `SWRun`, the earlier `SWOut*` files) are used in place of their originals.

Twins (sources `RunStgShieldOutEval`, `RunStgShieldOutZero`, `RunStgShieldOutSum`, `RunStgShieldOutZS`, `RunStgAlgPoly`, `RunStgShieldOutIO`, `RunStgShieldOutCube`): `stgΦB_sa_evalG`, `outc_tab_clausesG`, `outc_tab_valsG`, `vwLoc_sshΦOG`, `shd_outcSum_of_lscG`, `stgΦB_sa_evalTG`, `shd_zsO_of_phiG`, the slot polynomial **`stgFstOG`**, `outc_identAxG`, `shdOutcA_algG`.

No premise added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's salted extractor `SWExt.cxS` (`L = 2^20`, `6`
rows): an opened column is read, and a twin of this file reads S's extractor (honest); failure control: the empty log
opens no column, so the extractor is not constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutB
import ZK60Formal.RunStgShieldOutZero
import ZK60Formal.RunStgShieldOutSum
import ZK60Formal.RunStgShieldOutZS
import ZK60Formal.RunStgAlgPoly
import ZK60Formal.RunStgShieldOutIO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutC

open ZK60.ProtocolClassify
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.RunShape.Shield (shieldS0)
open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound
open ZK60.Exec.StageV (OutcPub outcLay ocC_LIMB ocC_X ocC_MULT ocH_LO ocH_D0 ocH_GU8 ocH_U tagU8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutB

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

open Classical in
/-- **A STANDALONE `stgΦB` AT ONE DRAW IS ITS TABLE SIDE'S CUBE SUM.** -/
theorem stgΦB_sa_evalG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc) (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k n e sdeg m : ℕ)
    (hhd : hd.length = k) (hm : m ≤ P0.draws k) (hmn : m ≤ n)
    (hkind : P.kind k = .standalone) (hsh : Block.slotShape P k = (n, e, sdeg))
    (restTabs : List Block.Tab) (poly : List Fp2 → Fp2) (y : Fin (P0.draws k) → K)
    (hdef : P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y)
      = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, poly, []⟩)
    (hok : ∀ t ∈ restTabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyK : (ℕ → K) → K)
    (hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (poly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDeg : ∀ g : ℕ → (Fin (stgN P0 k) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyK (fun idx => g idx x))) :
    stgΦB U hbij P0 P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd k (stgWords U hbij y)
      = if tabsFit n restTabs then
          cubeSum (fun x : Fin (stgN P0 k) → K => polyK (fun idx => match idx with
            | 0 => eqDrawK m n e hm y x
            | j + 1 => (restTabs.map (stgTabK U hbij P
                (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD j 0))
        else 0 := by
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  have htake : (hd ++ [stgWords U hbij y]).take k = hd := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hgetD : (hd ++ [stgWords U hbij y]).getD k [] = stgWords U hbij y := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hhd]
  have hdef' : P.define k ⟨bga.1, bga.2.1, bga.2.2, (hd ++ [stgWords U hbij y]).take k⟩
      ((hd ++ [stgWords U hbij y]).getD k [])
      = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, poly, []⟩ := by
    rw [htake, hgetD]; exact hdef
  have hok' : ∀ t ∈ (.eq ((stgWords U hbij y).take m) 0 :: restTabs), TabPrivOK pOk t := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · intro p hp; cases hp
    · exact hok t ht
  have hcan' : ∀ t ∈ (.eq ((stgWords U hbij y).take m) 0 :: restTabs), ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he; rcases List.mem_cons.mp ht with rfl | ht
    · cases he; exact fun a ha => stgWords_canon U hbij y a (List.mem_of_mem_take ha)
    · exact hcan t ht pt s he
  obtain ⟨heqSp, hdegSp⟩ := stgSpT_eval_and_degG U hbij hU xE P0 P hP
    lc h Q eC rA rH iA iH pOk csIO v hlc hIOd bga (hd ++ [stgWords U hbij y]) k n e sdeg hsh _ _ _ hdef' hok' hcan'
    polyK hpK hpDeg
  have hguard : IndDegLE (Block.slotShape P0 k).2.2 (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) k)
      ∧ ∀ hk ∈ ([] : List (ℕ × Fp2)), IndDegLE (Block.slotShape P0 hk.1).2.2
          (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hk.1) :=
    ⟨hdegSp, fun _ hm => absurd hm List.not_mem_nil⟩
  unfold stgΦB
  rw [hdef]
  dsimp only
  rw [ite_eq_left hguard, hkind]
  dsimp only
  rw [heqSp]
  have hfit_iff : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) ↔ tabsFit n restTabs := by
    constructor
    · exact fun hf t ht => hf t (List.mem_cons_of_mem _ ht)
    · intro hf t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · show 0 + ((stgWords U hbij y).take m).length ≤ n
        rw [List.length_take, stgWords_length]; omega
      · exact hf t ht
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

/-- **OUTC-06 TAB'S RELATION AND PADS AT EVERY CUBE POINT, from its define polynomial vanishing at every draw.** -/
theorem outc_tab_clausesG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (hd : List (List Fp2)) (hhd : hd.length = 6)
    (hzero : ∀ y : Fin (P0.draws 6) → K, stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
      (OutcV.bga ch) hd 6 (stgWords U hbij y) = 0)
    (lt : ℕ) (hlt0 : Vo.pub.ltab = lt) (c : Fin lt → Bool) :
    let r : ℕ → K := fun j => ((outcTabRest Vo.pub Vo.geo ch).map
      (stgTabK U hbij Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) lt 1
        (fun i : Fin (stgN P0 6) => (bit (cptS lt c i) : K)))).getD j 0
    r 3 * ((ch.getD 1 Fp2.zero).toK U - r 1) - r 2 = 0
      ∧ (1 - r 0) * r 2 = 0
      ∧ (1 - r 0) * r 3 = 0 := by
  subst hlt0
  intro r
  simp only [r]
  revert c
  set O := Vo.pub with hO
  set G := Vo.geo with hG
  set ltab := O.ltab with hltab
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  intro c
  set alpha := ch.getD 1 Fp2.zero with halpha_def
  have hdraws : P0.draws 6 = ltab + 3 := by rw [hP.1]; show ltab + 2 + 1 = ltab + 3; omega
  have hN : stgN P0 6 = ltab + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have halpha : alpha.Canon := Fp2.canon_getD hch 1
  have hj0 : ltab < P0.draws 6 := by omega
  have hj1 : ltab + 1 < P0.draws 6 := by omega
  have hj2 : ltab + 2 < P0.draws 6 := by omega
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have hfit : tabsFit ltab (outcTabRest O G ch) := by
    intro t ht
    simp only [outcTabRest, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · show (supp OutcPub.u8Len (2 ^ ltab)).length = 2 ^ ltab
      simp [supp]
    · show (tvTab (2 ^ ltab) _).length = 2 ^ ltab
      simp [tvTab]
    · trivial
    · trivial
  have hok : ∀ t ∈ outcTabRest O G ch, TabPrivOK (fun _ => False) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_h_rho _ _ _ _ _
    exact absurd ht List.not_mem_nil
  have hcan : ∀ t ∈ outcTabRest O G ch, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  refine clauses3_of_combo (ZK60.Exec.two_ne_zero_K (K := K)) _ _ _ ?_
  intro μ0 μ1 ζ h0 h1 h2
  let y : Fin (P0.draws 6) → K := fun i =>
    if hi : i.val < ltab then bit (c ⟨i.val, hi⟩)
    else if i.val = ltab then μ0 else if i.val = ltab + 1 then μ1 else ζ
  have hy0 : y ⟨ltab, hj0⟩ = μ0 := by simp [y]
  have hy1 : y ⟨ltab + 1, hj1⟩ = μ1 := by simp [y]
  have hy2 : y ⟨ltab + 2, hj2⟩ = ζ := by simp [y]
  have hyb : ∀ a (ha : a < ltab), y ⟨a, by omega⟩ = bit (c ⟨a, ha⟩) := by
    intro a ha
    simp [y, ha]
  have hZ : ∀ i ∈ Z_range (P0.draws 6) ltab 3, y i ≠ 0 := by
    intro i hi
    simp only [Z_range, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases e0 : i.val = ltab
    · have : i = ⟨ltab, hj0⟩ := Fin.ext e0
      rw [this, hy0]; exact h0
    by_cases e1 : i.val = ltab + 1
    · have : i = ⟨ltab + 1, hj1⟩ := Fin.ext e1
      rw [this, hy1]; exact h1
    · have : i = ⟨ltab + 2, hj2⟩ := Fin.ext (by show i.val = ltab + 2; omega)
      rw [this, hy2]; exact h2
  have hdef := outcDefTAB_ok U hbij hU O G ⟨(OutcV.bga ch).1, (OutcV.bga ch).2.1, (OutcV.bga ch).2.2, hd⟩ hdraws y hZ
  have hev := stgΦB_sa_evalG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v hlc hIO_vac
    (OutcV.bga ch) hd 6 ltab 1 3 ltab hhd (by omega) le_rfl rfl rfl (outcTabRest O G ch)
    (tabPoly (((stgWords U hbij y).drop ltab).take 2) ((stgWords U hbij y).getD (ltab + 2) Fp2.zero) alpha) y hdef
    hok hcan
    (fun g => g 0 * ((y ⟨ltab, hj0⟩ * (g 4 * (alpha.toK U - g 2) - g 3))
      + (y ⟨ltab + 1, hj1⟩ * ((1 - g 1) * (g 3 + y ⟨ltab + 2, hj2⟩ * g 4)))))
    (fun vals hv => by
      unfold tabPoly
      rw [Fp2.toK_mul U hU, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y ltab 2 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y ltab 2 1 (by norm_num) (by omega),
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (vg_canon hv 3),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ halpha (vg_canon hv 2),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_add U _ _ (vg_canon hv 3) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
          stgWords_getD_toK U hbij y (ltab + 2) hj2]
      simp only [vg_toK_map]
      rfl)
    (fun g hg => by
      have hrel : IndDegLE 2 (fun x => g 4 x * (alpha.toK U - g 2 x) - g 3 x) :=
        IndDegLE.sub (IndDegLE.mul (hg 4) (IndDegLE.sub (IndDegLE.const _) (hg 2)))
          (IndDegLE.mono (hg 3) (by norm_num))
      have hpad : IndDegLE 2 (fun x => (1 - g 1 x) * (g 3 x + y ⟨ltab + 2, hj2⟩ * g 4 x)) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1))
          (IndDegLE.add (hg 3) (IndDegLE.cmul _ (hg 4)))
      exact IndDegLE.mono (IndDegLE.mul (hg 0) (IndDegLE.add (IndDegLE.cmul _ hrel) (IndDegLE.cmul _ hpad)))
        (by norm_num))
  rw [hzero y, ite_eq_left hfit] at hev
  set F : (Fin (stgN P0 6) → K) → K := fun x =>
    let r' : ℕ → K := fun j => ((outcTabRest O G ch).map (stgTabK U hbij Vo.bp cs ltab 1 x)).getD j 0
    (y ⟨ltab, hj0⟩ * (r' 3 * (alpha.toK U - r' 1) - r' 2))
      + (y ⟨ltab + 1, hj1⟩ * ((1 - r' 0) * (r' 2 + y ⟨ltab + 2, hj2⟩ * r' 3))) with hF
  have hcube := cube_eqDraw_single (M := P0.draws 6) (N := stgN P0 6) ltab (by omega) hN y c hyb F
  have hev' : (0 : K) = cubeSum (fun x : Fin (stgN P0 6) → K => eqDrawK ltab ltab 1 (by omega) y x * F x) := hev
  rw [hcube, hF] at hev'
  dsimp only at hev'
  rw [hy0, hy1, hy2] at hev'
  linear_combination (-1 : K) * hev'

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **TAB'S TABLES AT `(c, 0)` ARE `supp_256`, `tv`, THE `A_out` MULTIPLICITY PLANE AND THE HELPER `h_gu8`.** -/
theorem outc_tab_valsG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq) (ch : List Fp2)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hltab : Vo.pub.ltab = 12)
    (hlc : 0 < Vo.bp.logCols) {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) :
    let cs := stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w
    shdTabR U hbij Vo ch cs N c 0 = (if msbIndex 12 c < 256 then 1 else 0)
      ∧ shdTabR U hbij Vo ch cs N c 1
        = ((msbIndex 12 c % 256 : ℕ) : K) + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)
      ∧ shdTabR U hbij Vo ch cs N c 2 = shdOutcAG U xE O rA iA ocC_MULT w c
      ∧ shdTabR U hbij Vo ch cs N c 3 = (shdOutcHdG U xE O rH iH w).2.2.1 c := by
  intro cs
  set P' := Vo.bp with hP'
  have hidx : msbIndex 12 c < 2 ^ Vo.pub.ltab := by rw [hltab]; exact msbIndex_lt 12 c
  have hsn : 2 ^ Vo.pub.ltab = 2 ^ 12 := by rw [hltab]
  have hNlt : 12 < N := by omega
  have hal : (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_MULT 0 = 12 := by
    rw [← hltab]; rfl
  have hhl : (outcLay Vo.pub Vo.geo.bLogN).hLog.getD ocH_GU8 0 = 12 := by
    rw [← hltab]; rfl
  have hpub : ∀ pv : List Fp2, pv.length = 2 ^ Vo.pub.ltab →
      stgTabK U hbij P' cs 12 1 (fun i : Fin N => (bit (cptS 12 c i) : K)) (.pub pv)
        = (pv.getD (msbIndex 12 c) Fp2.zero).toK U := by
    intro pv hpv
    exact stgTabK_pub_cptS U hbij P' cs 12 c hN pv (by rw [hpv, hsn])
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `supp_256`
    show stgTabK U hbij P' cs 12 1 _ (.pub (supp OutcPub.u8Len (2 ^ Vo.pub.ltab))) = _
    rw [hpub _ (by simp [supp]), supp_getD_toK U _ _ _ hidx]
    rfl
  · -- `tv`
    show stgTabK U hbij P' cs 12 1 _
      (.pub (tvTab (2 ^ Vo.pub.ltab) ((ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))))) = _
    rw [hpub _ (by simp [tvTab])]
    unfold tvTab
    rw [rangeMap_getD _ _ hidx]
    rw [Fp2.toK_add U _ _ (kI_canon _) (Fp2.canon_mulBase _ _),
      kI_nat_toK U _ (by have := msbIndex_lt 12 c; omega), gU8_toK U ch]
  · -- the `A_out` multiplicity plane
    show stgTabK U hbij P' cs 12 1 _
      (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_MULT, Fp2.one)],
        (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_MULT 0, rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_MULT 0),
        (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 6 + 0), 0⟩) = _
    refine (stgTabK_priv_cptS U hbij hU P' cs rA ogStage.lc ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA w) (by decide) 12 c hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_MULT 0; omega)
      (by simp [rhoC]) (by exact hlc)
      (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 12 c hNlt _ [((outcLay O 14).aOff ocC_MULT, Fp2.one)] .a
      (by show [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_MULT, Fp2.one)] = _; rw [hGb, hOL]) hal rfl]
    rfl
  · -- the helper `h_gu8`
    show stgTabK U hbij P' cs 12 1 _
      (.priv ⟨.h, [(((outcLay Vo.pub Vo.geo.bLogN).hOff ocH_GU8).1, Fp2.one),
          (((outcLay Vo.pub Vo.geo.bLogN).hOff ocH_GU8).2, Block.fp2U)],
        (outcLay Vo.pub Vo.geo.bLogN).hLog.getD ocH_GU8 0, rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).hLog.getD ocH_GU8 0),
        (outcLay Vo.pub Vo.geo.bLogN).hMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixH 6 + 0), 0⟩) = _
    refine (stgTabK_priv_cptS U hbij hU P' cs rH ogStage.lc ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) (by decide) 12 c hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < (outcLay Vo.pub Vo.geo.bLogN).hLog.getD ocH_GU8 0; omega)
      (by simp [rhoC]) (by exact hlc)
      (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 12 c hNlt _
      [(((outcLay O 14).hOff ocH_GU8).1, Fp2.one), (((outcLay O 14).hOff ocH_GU8).2, Block.fp2U)] .h
      (by show [(((outcLay Vo.pub Vo.geo.bLogN).hOff ocH_GU8).1, Fp2.one),
          (((outcLay Vo.pub Vo.geo.bLogN).hOff ocH_GU8).2, Block.fp2U)] = _; rw [hGb, hOL]) hhl rfl]
    rfl

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **`sshΦOG` reads the view below `hdrLen + 9`** (OUT-C's `m = 2`). -/
theorem vwLoc_sshΦOG (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hn0 : n0 ≤ hdrLen + (7 + 2)) (k : ℕ) (hh : List Fp2 × List (List Fp2)) (y : Fin (P0.draws k) → K) :
    VwLoc (hdrLen + (7 + 2)) (fun v => sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO v k hh y) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) _ (by omega) (by omega) csIO hIOl
    v v' h1 h2
  have hw : v.2.take n0 = v'.2.take n0 := by
    have h3 := congrArg (fun l => l.take n0) h2
    simp only [List.take_take, Nat.min_eq_left hn0] at h3
    exact h3
  show stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) v k hh y
    = stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) v' k hh y
  unfold stgΦR
  beta_reduce
  rw [hc, hw]

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) {Lq : ℕ} (xE : ColEx Lq)

/-- **`OutCSum` from the `H` opening's value-0 LogUp sum claim** at `shdOutcHdG`'s matrix. -/
theorem shd_outcSum_of_lscG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (hllo : O.llo = 12) (hldo : O.ldo = 12)
    (hltab : O.ltab = 12) (hlt : O.lt = 12) (rH iH : ℕ) (w : StgVw Lq)
    (h : claimSem U rH ogStage.lc ogStage.Q (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)
      (outcLay O 14).logupSumClaim = 0) :
    OutCSum (shdOutcHdG U xE O rH iH w) := by
  rw [shd_lsc_semO U hU O hllo hldo hltab hlt ogStage.lc rH ogStage.Q rfl] at h
  have e6 : ∑ k : Fin 6, ∑ c, (shdOutcHdG U xE O rH iH w).2.1 k c
      = ∑ b, outcHPl U O ogStage.lc rH ogStage.Q (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) 1 b
        + ∑ b, outcHPl U O ogStage.lc rH ogStage.Q (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) 2 b
        + ∑ b, outcHPl U O ogStage.lc rH ogStage.Q (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) 3 b
        + ∑ b, outcHPl U O ogStage.lc rH ogStage.Q (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) 4 b
        + ∑ b, outcHPl U O ogStage.lc rH ogStage.Q (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) 5 b
        + ∑ b, outcHPl U O ogStage.lc rH ogStage.Q (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) 6 b := by
    rw [Fin.sum_univ_six]
    rfl
  unfold OutCSum
  rw [e6]
  exact h

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

open Classical in
/-- **A STANDALONE `stgΦB` WITH NO `eq` TABLE IS ITS TABLE SIDE'S CUBE SUM.** -/
theorem stgΦB_sa_evalTG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k n e sdeg : ℕ)
    (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    (hhd : hd.length = k)
    (hkind : P.kind k = .standalone) (hsh : Block.slotShape P k = (n, e, sdeg))
    (w : List Fp2) (tabs : List Block.Tab) (poly : List Fp2 → Fp2)
    (hdef : P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ w = .ok ⟨tabs, poly, []⟩)
    (hok : ∀ t ∈ tabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ tabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyK : (ℕ → K) → K)
    (hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (poly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDeg : ∀ g : ℕ → (Fin (stgN P0 k) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyK (fun idx => g idx x))) :
    stgΦB U hbij P0 P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd k w
      = if tabsFit n tabs then
          cubeSum (fun x : Fin (stgN P0 k) → K => polyK (fun idx =>
            (tabs.map (stgTabK U hbij P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD idx 0))
        else 0 := by
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  have htake : (hd ++ [w]).take k = hd := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hgetD : (hd ++ [w]).getD k [] = w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hhd]
  have hdef' : P.define k ⟨bga.1, bga.2.1, bga.2.2, (hd ++ [w]).take k⟩
      ((hd ++ [w]).getD k []) = .ok ⟨tabs, poly, []⟩ := by
    rw [htake, hgetD]; exact hdef
  obtain ⟨heqSp, hdegSp⟩ := stgSpT_eval_and_degG U hbij hU xE P0 P hP
    lc h Q eC rA rH iA iH pOk csIO v hlc hIOd bga (hd ++ [w]) k n e sdeg hsh _ _ _ hdef' hok hcan
    polyK hpK hpDeg
  have hguard : IndDegLE (Block.slotShape P0 k).2.2 (stgSpT U hbij P0 P cs bga (hd ++ [w]) k)
      ∧ ∀ hk ∈ ([] : List (ℕ × Fp2)), IndDegLE (Block.slotShape P0 hk.1).2.2
          (stgSpT U hbij P0 P cs bga (hd ++ [w]) hk.1) :=
    ⟨hdegSp, fun _ hm => absurd hm List.not_mem_nil⟩
  unfold stgΦB
  rw [hdef]
  dsimp only
  rw [ite_eq_left hguard, hkind]
  dsimp only
  rw [heqSp]
  by_cases hfit : tabsFit n tabs
  · simp only [hfit, ↓reduceIte]
    rfl
  · simp only [hfit, ↓reduceIte]
    unfold cubeSum; simp

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **OUTC-07 ZS: SLOT `7`'S DEFINE POLYNOMIAL `0` IS `Σ u = 0`** at an OUT-C schedule `Vo` with `lt = 12` (the
`H_out` plane `u` of `shdOutcHdG` at `O`, `outcLay Vo.pub 14 = outcLay O 14`, at the claims' semantics' view `v`). -/
theorem shd_zsO_of_phiG (hU : U ^ 2 = algebraMap GF K 7) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (O : OutcPub) (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hlt : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (v : StgVw Lq) (bga : Fp2 × Fp2 × Fp2)
    (hd : List (List Fp2)) (hhd : hd.length = 7) (w : List Fp2)
    (hΦ : stgΦB U hbij P0 Vo.bp
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO v) bga hd 7 w = 0) :
    ∑ j, (shdOutcHdG U xE O rH iH v).2.2.2 j = 0 := by
  set Lo := outcLay Vo.pub Vo.geo.bLogN with hLo
  have hsh : Block.slotShape Vo.bp 7 = (12, 1, 2) := by
    show (Vo.pub.lt, 1, 2) = _
    rw [hlt]
  have hN : stgN P0 7 = 12 + 1 := by
    unfold stgN; rw [stg_slotShape hP, hsh]
  have hlog : Lo.hLog.getD ocH_U 0 = 12 := by
    show Vo.pub.lt = 12
    exact hlt
  have hdef := outcDefZS_ok Vo.pub Vo.geo
  have hdef' : Vo.bp.define 7 ⟨bga.1, bga.2.1, bga.2.2, hd⟩ w
      = .ok ⟨[.pub (List.replicate (2 ^ Lo.hLog.getD ocH_U 0) Fp2.one),
        .priv ⟨.h, [((Lo.hOff ocH_U).1, Fp2.one), ((Lo.hOff ocH_U).2, Block.fp2U)],
          Lo.hLog.getD ocH_U 0, rhoC 0 (Lo.hLog.getD ocH_U 0), Lo.hMaskBase + 2 * (Lo.prefixH 7 + 0), 0⟩],
        zsPoly, []⟩ := hdef
  have hIOd : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO := by
    intro _ _ _ _ _ _ _ _ _ hp
    exact hp.elim
  have hev := stgΦB_sa_evalTG U hbij hU xE P0 Vo.bp hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (fun _ => False) csIO v (by show Vo.pub.lt ≤ 12; omega) bga hd 7 12 1 2 hIOd hhd rfl hsh w _ _ hdef'
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact tabPrivOK_pub _ _
      · exact tabPrivOK_h_rho _ _ _ _ _)
    (fun t ht pt s he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> cases he)
    (fun f => f 0 * f 1)
    (fun vals _ => by
      show ((vg vals 0).mul (vg vals 1)).toK U = _
      rw [Fp2.toK_mul U hU, vg_toK_map, vg_toK_map])
    (fun g hg => IndDegLE.mul (hg 0) (hg 1))
  have hfit : tabsFit 12 [.pub (List.replicate (2 ^ Lo.hLog.getD ocH_U 0) Fp2.one),
      .priv ⟨.h, [((Lo.hOff ocH_U).1, Fp2.one), ((Lo.hOff ocH_U).2, Block.fp2U)],
        Lo.hLog.getD ocH_U 0, rhoC 0 (Lo.hLog.getD ocH_U 0), Lo.hMaskBase + 2 * (Lo.prefixH 7 + 0), 0⟩] := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · show (List.replicate (2 ^ Lo.hLog.getD ocH_U 0) Fp2.one).length = 2 ^ 12
      rw [List.length_replicate, hlog]
    · trivial
  rw [ite_eq_left hfit] at hev
  rw [hev] at hΦ
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hΦ
  have hNlt : 12 < stgN P0 7 := by rw [hN]; omega
  rw [cube_sel_split 12 hN _ (fun w hw => by
    have hz : stgTabK U hbij Vo.bp
        (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO v) 12 1
        (fun i => (bit (w i) : K)) (.pub (List.replicate (2 ^ Lo.hLog.getD ocH_U 0) Fp2.one)) = 0 := by
      unfold stgTabK stgTabW
      dsimp only
      rw [ite_eq_left (by rw [List.length_replicate, hlog]), selK_ext1 12 hN w hw, zero_mul]
    rw [hz, zero_mul])] at hΦ
  rw [← hΦ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hrep : (List.replicate (2 ^ Lo.hLog.getD ocH_U 0) Fp2.one).getD (msbIndex 12 b) Fp2.zero
      = Fp2.one := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, hlog]
    simp only [show msbIndex 12 b < 2 ^ 12 from msbIndex_lt 12 b, ↓reduceIte, Option.getD_some]
  rw [stgTabK_pub_cptS U hbij _ _ 12 b hN _ (by rw [List.length_replicate, hlog]), hrep, Fp2.toK_one, one_mul]
  symm
  refine (stgTabK_priv_cptS U hbij hU _ _ rH ogStage.lc ogStage.Q
    (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH v) (by decide) 12 b hN _ (by intro _; rfl)
    (by exact List.cons_ne_nil _ _) (by show 0 < Lo.hLog.getD ocH_U 0; omega) (by simp [rhoC])
    (by exact hlc)
    (by intro c hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
  rw [privZ_eq_planeZ U _ _ _ _ 12 b hNlt _
    [(((outcLay O 14).hOff ocH_U).1, Fp2.one), (((outcLay O 14).hOff ocH_U).2, Block.fp2U)] .h
    (by show [((Lo.hOff ocH_U).1, Fp2.one), ((Lo.hOff ocH_U).2, Block.fp2U)] = _; rw [hLo, hGb, hOL]) hlog rfl]
  rfl

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {L : ℕ} (xE : ColEx L)

/-- **THE REAL `FstO`**: stage OUT-C's slot polynomial over the extracted data, its schedule the one of the verifier
`Wout` reads (`n0` the trace before part `Lb + 1`'s pre-slots), `define`'s history `(0, γ, α)` (`OutcV.bga`), the head of
`2` challenges. -/
noncomputable def stgFstOG (P0 : Block.BlockParams) (Wout : List (TItem × Dig) → StageV.OutcV) (n0 hdrLen : ℕ)
    (lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) :
    StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K :=
  stgFR U hbij P0 (fun v _ => (Wout (v.2.take n0)).bp) StageV.OutcV.bga
    (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgRvG U xE S (hdrLen + 3))

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **The `A x` table (lift `0`) at `(c, 0)` is `shdOutcAG … ocC_X`.** -/
theorem outc_identAxG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hlc : 0 < Vo.bp.logCols) {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) (mr : ℕ) :
    stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1
        (fun i : Fin N => (bit (cptS 12 c i) : K))
        (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
          fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12, mr, 0⟩)
      = shdOutcAG U xE O rA iA ocC_X w c := by
  have hlog : (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0 = 12 := by rw [← hldo]; rfl
  have hc : fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12 = rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0) := by
    rw [hlog]; rfl
  rw [hc]
  exact outc_identAG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN c ocC_X mr hlog

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
variable (U : K) (xE : ColEx Lq)

/-- **The unprojected `A_out` plane is the embedded projected one** (`stgPlKG_eq_alg` at stage OUT-C's geometry). -/
theorem shdOutcA_algG (O : OutcPub) (rA iA p : ℕ) (w : StgVw Lq) (b : Fin 12 → Bool) :
    shdOutcAG U xE O rA iA p w b
      = algebraMap GF K (stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff p) 12
        w b) :=
  stgPlKG_eq_alg U xE _ _ _ _ _ _ _ _ ogStage_lc_le ogStage_h_le ogStage_radius w b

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

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutC
