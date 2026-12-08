/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 5: **the W16R2 stage lemmas below the IN-C cover,
generic in the column extractor** (FINDING J7c-2; each twin is its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged):

* `vwLoc_stgCsvG`, `vwLoc_stgRvG`, `vwLoc_stgMsvG` (`RunStgShieldDef`): the extracted semantics read the view below
  `n`;
* `stgTabK_indDegG`, `tabsK_getD_indDegG`, **`stgSpT_eval_and_degG`** (`RunStgShieldToK`): a slot polynomial over the
  extracted semantics evaluates as its define polynomial and has its slot degree; `stgΦBC_sa_evalG`
  (`RunStgShieldIncEval`): a standalone define polynomial is its table side's cube sum;
* **`inc_qzc_clausesG`** (`RunStgShieldIncQzc`), **`inc_tzc_clausesG`** (`RunStgShieldIncTzc`): SIC_QZC's and
  SIC_TZC's clauses at every cube point from their define polynomials vanishing;
* `shdIncHdG` (`RunStgShieldIncVals`): the helpers as the `H_in` planes.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the salted extractor, the extracted `M` rows and
semantics read the view below their root's position (`vwLoc_stgRvG`, `vwLoc_stgMsvG`), and the extracted claim
semantics differs between the empty log and an opening of a nonzero column, so locality is not vacuous
(`SWExt.cxS_two`, `SWExt.cxS_nil`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWLam

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open scoped ENNReal

/-! ## 1. Locality of the extracted semantics -/

section Loc

variable {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K] (U : K) (xE : ColEx L)

/-- **The claims' semantics reads the view below `n`** when its roots' positions are below `n` and its IO part does. -/
theorem vwLoc_stgCsvG (lc h Q e rA rH iA iH n : ℕ) (hA : iA < n) (hH : iH < n)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIO : VwLoc n csIO) :
    VwLoc n (stgCsvG U xE lc h Q e rA rH iA iH csIO) := by
  intro v v' h1 h2
  funext cm z
  cases cm with
  | a =>
    show claimSem U rA lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG xE h rA (v.1 iA) (Block.absAt v.2 iA))) z
      = claimSem U rA lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG xE h rA (v'.1 iA) (Block.absAt v'.2 iA))) z
    rw [h1 iA hA, ssh_absAt_eq v.2 v'.2 n iA hA h2]
  | h =>
    show claimSem U rH lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG xE h rH (v.1 iH) (Block.absAt v.2 iH))) z
      = claimSem U rH lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG xE h rH (v'.1 iH) (Block.absAt v'.2 iH))) z
    rw [h1 iH hH, ssh_absAt_eq v.2 v'.2 n iH hH h2]
  | inp =>
    show csIO v .inp z = csIO v' .inp z
    rw [hIO v v' h1 h2]
  | out =>
    show csIO v .out z = csIO v' .out z
    rw [hIO v v' h1 h2]

/-- **The extracted mask rows read the view below `n`** (their root at `iM < n`). -/
theorem vwLoc_stgRvG (S iM n : ℕ) (hM : iM < n) : VwLoc n (stgRvG U xE (L := L) S iM) := by
  intro v v' h1 h2
  show mRowX U S (colsG xE S (v.1 iM) (Block.absAt v.2 iM)) = mRowX U S (colsG xE S (v'.1 iM) (Block.absAt v'.2 iM))
  rw [h1 iM hM, ssh_absAt_eq v.2 v'.2 n iM hM h2]

/-- **`M`'s semantics reads the view below `n`** (its root at `iM < n`). -/
theorem vwLoc_stgMsvG (S iM n : ℕ) (hM : iM < n) : VwLoc n (stgMsvG U xE (L := L) S iM) := by
  intro v v' h1 h2
  show msOfTab U S (colsG xE S (v.1 iM) (Block.absAt v.2 iM)) = msOfTab U S (colsG xE S (v'.1 iM) (Block.absAt v'.2 iM))
  rw [h1 iM hM, ssh_absAt_eq v.2 v'.2 n iM hM h2]

end Loc

/-! ## 2. Slot polynomials over the extracted semantics -/

section ToK

variable {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

theorem stgTabK_indDegG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P : Block.BlockParams) (lc h Q eC rA rH iA iH : ℕ)
    (pOk : Block.Priv → Prop) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc) (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    {N : ℕ} (n e : ℕ) (hN : N = n + e) (tab : Block.Tab)
    (hok : TabPrivOK pOk tab) :
    IndDegLE 1 (fun x : Fin N → K =>
      stgTabK U hbij P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x tab) := by
  cases tab with
  | eq pt s =>
    unfold stgTabK stgTabW
    by_cases hs : s + pt.length ≤ n
    · simp only [hs, ↓reduceIte]
      exact Block.indDegLE_one_of_affAt (Block.affAt_eqTab U n e pt s)
    · simp only [hs, ↓reduceIte]
      exact IndDegLE.const 0
  | pub pv =>
    unfold stgTabK stgTabW
    by_cases hpv : pv.length = 2 ^ n
    · simp only [hpv, ↓reduceIte]
      exact Block.indDegLE_one_of_affAt (Block.affAt_pubTab n e _)
    · simp only [hpv, ↓reduceIte]
      exact IndDegLE.const 0
  | priv p =>
    obtain ⟨hpok, hsl, hvars, hcan⟩ := hok p rfl
    unfold stgTabK stgTabW stgCsvG
    cases hcm : p.cm with
    | a =>
      have hmin : min p.log (Block.rowLog P p.cm) ≤ lc := by
        rw [hcm]; exact (Nat.min_le_right p.log P.logCols).trans hlc
      simpa [hcm] using indDegLE_claimSem_priv U hbij hU P rA lc Q _ n e hN p hsl hmin hvars hcan
    | h =>
      have hmin : min p.log (Block.rowLog P p.cm) ≤ lc := by
        rw [hcm]; exact (Nat.min_le_right p.log P.logCols).trans hlc
      simpa [hcm] using indDegLE_claimSem_priv U hbij hU P rH lc Q _ n e hN p hsl hmin hvars hcan
    | inp =>
      have hd := hIOd v P rfl n e hN p (Or.inl hcm) (hpok (Or.inl hcm)) hsl hvars hcan
      simpa [hcm] using hd
    | out =>
      have hd := hIOd v P rfl n e hN p (Or.inr hcm) (hpok (Or.inr hcm)) hsl hvars hcan
      simpa [hcm] using hd

theorem tabsK_getD_indDegG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P : Block.BlockParams) (lc h Q eC rA rH iA iH : ℕ)
    (pOk : Block.Priv → Prop) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc) (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    {N : ℕ} (n e : ℕ) (hN : N = n + e) (tabs : List Block.Tab)
    (hok : ∀ t ∈ tabs, TabPrivOK pOk t) (idx : ℕ) :
    IndDegLE 1 (fun x : Fin N → K =>
      (tabs.map (stgTabK U hbij P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD idx 0) := by
  have heq : (fun x : Fin N → K =>
      (tabs.map (stgTabK U hbij P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD idx 0) =
    fun x => ((tabs[idx]?).map (stgTabK U hbij P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD 0 := by
    funext x; rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [heq]
  cases ht : tabs[idx]? with
  | none => exact IndDegLE.const 0
  | some t =>
    exact stgTabK_indDegG U hbij hU xE P lc h Q eC rA rH iA iH pOk csIO v hlc hIOd n e hN t
      (hok t (List.mem_of_getElem? ht))

open Classical in
theorem stgSpT_eval_and_degG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc) (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    (bga : Fp2 × Fp2 × Fp2) (ds : List (List Fp2)) (j n e sdeg : ℕ)
    (hsh : Block.slotShape P j = (n, e, sdeg))
    (tabs : List Block.Tab) (poly : List Fp2 → Fp2) (hosted : List (ℕ × Fp2))
    (hdef : P.define j ⟨bga.1, bga.2.1, bga.2.2, ds.take j⟩ (ds.getD j []) = .ok ⟨tabs, poly, hosted⟩)
    (hok : ∀ t ∈ tabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ tabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyK : (ℕ → K) → K)
    (hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (poly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDeg : ∀ g : ℕ → (Fin (stgN P0 j) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyK (fun idx => g idx x))) :
    let cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v
    stgSpT U hbij P0 P cs bga ds j =
      (fun x => if tabsFit n tabs then polyK (fun idx => (tabs.map (stgTabK U hbij P cs n e x)).getD idx 0) else 0)
    ∧ IndDegLE (Block.slotShape P0 j).2.2 (stgSpT U hbij P0 P cs bga ds j) := by
  intro cs
  have hsh0 : Block.slotShape P0 j = (n, e, sdeg) := (stg_slotShape hP j).trans hsh
  have hN : stgN P0 j = n + e := by unfold stgN; rw [hsh0]
  have hnP : (Block.slotShape P j).1 = n := by rw [hsh]
  have heq : stgSpT U hbij P0 P cs bga ds j =
      fun x => if tabsFit n tabs then polyK (fun idx => (tabs.map (stgTabK U hbij P cs n e x)).getD idx 0) else 0 := by
    funext x
    unfold stgSpT stgPolyT
    rw [histSeen_stgSnD, drSeen_stgSnD, hdef, hnP]
    dsimp only
    by_cases hfit : tabsFit n tabs
    · obtain ⟨vals, hv, hvc, hvm⟩ := tabVals_stgTabK U hbij hU P cs n e hN x tabs hfit hcan
      rw [hv]; dsimp only
      rw [ite_eq_left hfit, hpK vals hvc, hvm]
    · have hrho : ((stgWords U hbij x).take n).length = n := by simp [stgWords_length, hN]
      obtain ⟨msg, hmsg⟩ := tabVals_err_of_not_fit hrho
        (Block.oneMinusProd ((stgWords U hbij x).drop n)) tabs
        (stgPrivVals U hbij P cs ((stgWords U hbij x).take n) ((stgWords U hbij x).drop n) tabs) 0 hfit
      rw [hmsg]; dsimp only
      rw [ite_eq_right hfit]
  refine ⟨heq, ?_⟩
  rw [heq, hsh0]
  by_cases hfit : tabsFit n tabs
  · simp only [hfit, ↓reduceIte]
    exact hpDeg _ (tabsK_getD_indDegG U hbij hU xE P lc h Q eC rA rH iA iH pOk csIO v hlc hIOd n e hN tabs hok)
  · simp only [hfit, ↓reduceIte]
    exact IndDegLE.const 0

open Classical in
/-- **A STANDALONE DEFINE POLYNOMIAL AT ONE DRAW IS ITS TABLE SIDE'S CUBE SUM.** -/
theorem stgΦBC_sa_evalG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (elog : ℕ → ℕ) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k n e sdeg m : ℕ)
    (hIOd : StgCsIODeg U hbij (elog k) pOk csIO)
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
    stgΦBC U hbij P0 P elog (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd k (stgWords U hbij y)
      = if tabsFit n restTabs then
          cubeSum (fun x : Fin (stgN P0 k) → K => polyK (fun idx => match idx with
            | 0 => eqDrawK m n e hm y x
            | j + 1 => (restTabs.map (stgTabK U hbij (StageV.atLog P (elog k))
                (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD j 0))
        else 0 := by
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  have htake : (hd ++ [stgWords U hbij y]).take k = hd := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hgetD : (hd ++ [stgWords U hbij y]).getD k [] = stgWords U hbij y := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hhd]
  have hdef' : (StageV.atLog P (elog k)).define k ⟨bga.1, bga.2.1, bga.2.2, (hd ++ [stgWords U hbij y]).take k⟩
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
  obtain ⟨heqSp, hdegSp⟩ := stgSpT_eval_and_degG U hbij hU xE P0 (StageV.atLog P (elog k)) hP
    lc h Q eC rA rH iA iH pOk csIO v hlc hIOd bga (hd ++ [stgWords U hbij y]) k n e sdeg hsh _ _ _ hdef' hok' hcan'
    polyK hpK hpDeg
  have hsp : stgSpTC U hbij P0 P elog cs bga (hd ++ [stgWords U hbij y]) k
      = stgSpT U hbij P0 (StageV.atLog P (elog k)) cs bga (hd ++ [stgWords U hbij y]) k := rfl
  have hguard : IndDegLE (Block.slotShape P0 k).2.2 (stgSpTC U hbij P0 P elog cs bga (hd ++ [stgWords U hbij y]) k)
      ∧ ∀ hk ∈ ([] : List (ℕ × Fp2)), IndDegLE (Block.slotShape P0 hk.1).2.2
          (stgSpTC U hbij P0 P elog cs bga (hd ++ [stgWords U hbij y]) hk.1) :=
    ⟨hdegSp, fun _ hm => absurd hm List.not_mem_nil⟩
  unfold stgΦBC
  rw [hdef]
  dsimp only
  rw [ite_eq_left hguard, hkind]
  dsimp only
  rw [hsp, heqSp]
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
    | zero => exact stgTabK_eq_draw U hbij (StageV.atLog P (elog k)) cs m n e hm hmn y x
    | succ j => rfl
  · have hfit' : ¬ tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := fun hf => hfit (hfit_iff.mp hf)
    simp only [hfit, hfit', ↓reduceIte]
    unfold cubeSum; simp

end ToK

/-! ## 3. SIC_QZC's and SIC_TZC's clauses -/

section Qt

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **SIC_QZC'S CLAUSES AND PADS AT EVERY CUBE POINT, from its define polynomial vanishing at every draw.** -/
theorem inc_qzc_clausesG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 : Block.BlockParams) (Vi : IncV) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vi.pub.lt ≤ lc) (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (hd : List (List Fp2)) (hhd : hd.length = 1)
    (hzero : ∀ y : Fin (P0.draws 1) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch))
      (incElog Vi.pub Vi.geo.bLogN) (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd 1 (stgWords U hbij y) = 0)
    (tl : ℕ) (htl : Vi.pub.tiLog = tl) (b : Fin tl → Bool) :
    let r : ℕ → K := fun j => ((incQzcRest Vi.pub Vi.geo (incCtx Vi.pub ch)).map
      (stgTabK U hbij (StageV.atLog (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN 1))
        (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) tl 1
        (fun i : Fin (stgN P0 1) => (bit (cptS tl b i) : K)))).getD j 0
    r 6 * ((incCtx Vi.pub ch).alpha.toK U
        - (((r 5 + (incCtx Vi.pub ch).beta.toK U * r 7) + r 4) + (incCtx Vi.pub ch).gEmb.toK U)) - r 0 = 0
      ∧ r 1 * (r 5 - (kI Vi.pub.bos).toK U) = 0
      ∧ r 2 * (r 5 - r 3) = 0
      ∧ (1 - r 0) * r 5 = 0
      ∧ (1 - r 0) * r 6 = 0 := by
  subst htl
  intro r
  simp only [r]
  revert b
  set I := Vi.pub with hI
  set G := Vi.geo with hG
  set cx := incCtx I ch with hcx
  set tl := I.tiLog with htl'
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  intro b
  have hdraws : P0.draws 1 = tl + 5 := by rw [hP.1]; show tl + 4 + 1 = tl + 5; omega
  have hN : stgN P0 1 = tl + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have hbeta : cx.beta.Canon := Fp2.canon_getD hch 0
  have halpha : cx.alpha.Canon := Fp2.canon_getD hch 2
  have hgemb : cx.gEmb.Canon := Fp2.canon_mulBase _ _
  have hremb : ∀ a ∈ cx.rEmb, a.Canon := fun a ha => hch a (List.mem_of_mem_drop ha)
  have hj0 : tl < P0.draws 1 := by omega
  have hj1 : tl + 1 < P0.draws 1 := by omega
  have hj2 : tl + 2 < P0.draws 1 := by omega
  have hj3 : tl + 3 < P0.draws 1 := by omega
  have hj4 : tl + 4 < P0.draws 1 := by omega
  -- the tables fit the slot's `tl` main variables
  have hfit : tabsFit tl (incQzcRest I G cx) := by
    intro t ht
    simp only [incQzcRest, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (supp I.tokens (2 ^ tl)).length = 2 ^ tl
      simp [supp]
    · show (supp 1 (2 ^ tl)).length = 2 ^ tl
      simp [supp]
    · show ((List.range (2 ^ tl)).map _).length = 2 ^ tl
      simp
    · show ((List.range (2 ^ tl)).map _).length = 2 ^ tl
      simp
    · show ((List.range (2 ^ tl)).map _).length = 2 ^ tl
      simp
    · trivial
    · trivial
    · trivial
  have hok : ∀ t ∈ incQzcRest I G cx, TabPrivOK (IncPrivIO1 I) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_h_rho _ _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_inc_io1 I _ _ _ _ hremb
    exact absurd ht List.not_mem_nil
  have hcan : ∀ t ∈ incQzcRest I G cx, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  -- the batched value at `(b, 0)` vanishes for all nonzero `μ`, `ζ`
  refine clauses5_of_combo (ZK60.Exec.two_ne_zero_K (K := K)) _ _ _ _ _ ?_
  intro μ0 μ1 μ2 μ3 ζ h0 h1 h2 h3 h4
  let y : Fin (P0.draws 1) → K := fun i =>
    if hi : i.val < tl then bit (b ⟨i.val, hi⟩)
    else if i.val = tl then μ0 else if i.val = tl + 1 then μ1 else if i.val = tl + 2 then μ2
    else if i.val = tl + 3 then μ3 else ζ
  have hy0 : y ⟨tl, hj0⟩ = μ0 := by simp [y]
  have hy1 : y ⟨tl + 1, hj1⟩ = μ1 := by simp [y]
  have hy2 : y ⟨tl + 2, hj2⟩ = μ2 := by simp [y]
  have hy3 : y ⟨tl + 3, hj3⟩ = μ3 := by simp [y]
  have hy4 : y ⟨tl + 4, hj4⟩ = ζ := by simp [y]
  have hyb : ∀ a (ha : a < tl), y ⟨a, by omega⟩ = bit (b ⟨a, ha⟩) := by
    intro a ha
    simp [y, ha]
  have hZ : ∀ i ∈ Z_range (P0.draws 1) tl 5, y i ≠ 0 := by
    intro i hi
    simp only [Z_range, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi0 : ¬ i.val < tl := by omega
    by_cases e0 : i.val = tl
    · have : i = ⟨tl, hj0⟩ := Fin.ext e0
      rw [this, hy0]; exact h0
    by_cases e1 : i.val = tl + 1
    · have : i = ⟨tl + 1, hj1⟩ := Fin.ext e1
      rw [this, hy1]; exact h1
    by_cases e2 : i.val = tl + 2
    · have : i = ⟨tl + 2, hj2⟩ := Fin.ext e2
      rw [this, hy2]; exact h2
    by_cases e3 : i.val = tl + 3
    · have : i = ⟨tl + 3, hj3⟩ := Fin.ext e3
      rw [this, hy3]; exact h3
    · have : i = ⟨tl + 4, hj4⟩ := Fin.ext (by show i.val = tl + 4; omega)
      rw [this, hy4]; exact h4
  have hdef := incDefQZC_ok U hbij hU I G cx hdraws y hZ
  have hev := stgΦBC_sa_evalG U hbij hU xE P0 (Vi.bp cx) (incElog I G.bLogN) hP lc h Q eC rA rH iA iH
    (IncPrivIO1 I) csIO v hlc (Fp2.zero, Fp2.zero, Fp2.zero) hd 1 tl 1 4 tl hIO1 hhd (by omega) le_rfl rfl rfl
    (incQzcRest I G cx) _ y hdef hok hcan (qzcPolyK U I cx μ0 μ1 μ2 μ3 ζ)
    (fun vals hv => by
      have hz_eq : ((((stgWords U hbij y).drop (tl + 4)).take 1).getD 0 Fp2.zero).toK U = ζ := by
        rw [getD_take_lt _ 1 0 (by norm_num), getD_drop, ← hy4]
        exact stgWords_getD_toK U hbij y (tl + 4) hj4
      unfold qzcPolyK
      dsimp only
      rw [Fp2.toK_mul U hU,
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
          Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y tl 4 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y tl 4 1 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y tl 4 2 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y tl 4 3 (by norm_num) (by omega),
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (vg_canon hv 1),
          Fp2.toK_mul U hU,
          Fp2.toK_sub U _ _ halpha (Fp2.canon_add _ _),
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) hgemb,
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (vg_canon hv 5),
          Fp2.toK_add U _ _ (vg_canon hv 6) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU,
          Fp2.toK_sub U _ _ (vg_canon hv 6) (kI_canon _),
          Fp2.toK_sub U _ _ (vg_canon hv 6) (vg_canon hv 4),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_add U _ _ (vg_canon hv 6) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
          hz_eq]
      simp only [vg_toK_map, Nat.add_zero, hy0, hy1, hy2, hy3])
    (fun g hg => by
      unfold qzcPolyK
      have hq : IndDegLE 1 (fun x => ((g 6 x + cx.beta.toK U * g 8 x) + g 5 x) + cx.gEmb.toK U) :=
        IndDegLE.add (IndDegLE.add (IndDegLE.add (hg 6) (IndDegLE.cmul _ (hg 8))) (hg 5)) (IndDegLE.const _)
      have hl : IndDegLE 2 (fun x => g 7 x * (cx.alpha.toK U - (((g 6 x + cx.beta.toK U * g 8 x) + g 5 x)
          + cx.gEmb.toK U)) - g 1 x) :=
        IndDegLE.sub (IndDegLE.mul (hg 7) (IndDegLE.sub (IndDegLE.const _) hq)) (IndDegLE.mono (hg 1) (by norm_num))
      have hb : IndDegLE 2 (fun x => g 2 x * (g 6 x - (kI I.bos).toK U)) :=
        IndDegLE.mul (hg 2) (IndDegLE.sub (hg 6) (IndDegLE.const _))
      have htm : IndDegLE 2 (fun x => g 3 x * (g 6 x - g 4 x)) :=
        IndDegLE.mul (hg 3) (IndDegLE.sub (hg 6) (hg 4))
      have hpd : IndDegLE 2 (fun x => (1 - g 1 x) * (g 6 x + ζ * g 7 x)) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1)) (IndDegLE.add (hg 6) (IndDegLE.cmul _ (hg 7)))
      have hsum : IndDegLE 2 (fun x =>
          (((μ0 * (g 7 x * (cx.alpha.toK U - (((g 6 x + cx.beta.toK U * g 8 x) + g 5 x) + cx.gEmb.toK U)) - g 1 x))
            + (μ1 * (g 2 x * (g 6 x - (kI I.bos).toK U))))
            + (μ2 * (g 3 x * (g 6 x - g 4 x))))
            + (μ3 * ((1 - g 1 x) * (g 6 x + ζ * g 7 x)))) :=
        IndDegLE.add (IndDegLE.add (IndDegLE.add (IndDegLE.cmul _ hl) (IndDegLE.cmul _ hb)) (IndDegLE.cmul _ htm))
          (IndDegLE.cmul _ hpd)
      exact IndDegLE.mono (IndDegLE.mul (hg 0) hsum) (by norm_num))
  rw [hzero y, ite_eq_left hfit, ← hcs] at hev
  set F : (Fin (stgN P0 1) → K) → K := fun x =>
    let r' : ℕ → K := fun j => ((incQzcRest I G cx).map
        (stgTabK U hbij (StageV.atLog (Vi.bp cx) (incElog I G.bLogN 1)) cs tl 1 x)).getD j 0
    (((μ0 * (r' 6 * (cx.alpha.toK U - (((r' 5 + cx.beta.toK U * r' 7) + r' 4) + cx.gEmb.toK U)) - r' 0))
      + (μ1 * (r' 1 * (r' 5 - (kI I.bos).toK U)))) + (μ2 * (r' 2 * (r' 5 - r' 3))))
      + (μ3 * ((1 - r' 0) * (r' 5 + ζ * r' 6))) with hF
  have hcube := cube_eqDraw_single (M := P0.draws 1) (N := stgN P0 1) tl (by omega) hN y b hyb F
  have hev' : (0 : K) = cubeSum (fun x : Fin (stgN P0 1) → K => eqDrawK tl tl 1 (by omega) y x * F x) := hev
  rw [hcube, hF] at hev'
  dsimp only at hev'
  linear_combination (-1 : K) * hev'

/-- **SIC_TZC'S RELATION AND PADS AT EVERY CUBE POINT, from its define polynomial vanishing at every draw.** -/
theorem inc_tzc_clausesG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 : Block.BlockParams) (Vi : IncV) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vi.pub.lt ≤ lc)
    (hd : List (List Fp2)) (hhd : hd.length = 2)
    (hzero : ∀ y : Fin (P0.draws 2) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch))
      (incElog Vi.pub Vi.geo.bLogN) (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd 2 (stgWords U hbij y) = 0)
    (lv : ℕ) (hlv0 : Vi.pub.vocLog = lv) (c : Fin lv → Bool) :
    let r : ℕ → K := fun j => ((incTzcRest Vi.pub Vi.geo (incCtx Vi.pub ch)).map
      (stgTabK U hbij (StageV.atLog (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN 2))
        (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) lv 1
        (fun i : Fin (stgN P0 2) => (bit (cptS lv c i) : K)))).getD j 0
    r 3 * ((incCtx Vi.pub ch).alpha.toK U - r 1) - r 2 = 0
      ∧ (1 - r 0) * r 2 = 0
      ∧ (1 - r 0) * r 3 = 0 := by
  subst hlv0
  intro r
  simp only [r]
  revert c
  set I := Vi.pub with hI
  set G := Vi.geo with hG
  set cx := incCtx I ch with hcx
  set lv := I.vocLog with hlv
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  intro c
  have hdraws : P0.draws 2 = lv + 3 := by rw [hP.1]; show lv + 2 + 1 = lv + 3; omega
  have hN : stgN P0 2 = lv + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have halpha : cx.alpha.Canon := Fp2.canon_getD hch 2
  have hj0 : lv < P0.draws 2 := by omega
  have hj1 : lv + 1 < P0.draws 2 := by omega
  have hj2 : lv + 2 < P0.draws 2 := by omega
  have hIO_vac : StgCsIODeg U hbij (incElog I G.bLogN 2) (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have hfit : tabsFit lv (incTzcRest I G cx) := by
    intro t ht
    simp only [incTzcRest, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · show (supp I.v (2 ^ lv)).length = 2 ^ lv
      simp [supp]
    · show (tauTable I (I.embFold cx.rEmb) _ _).length = 2 ^ lv
      simp [tauTable, hlv]
    · trivial
    · trivial
  have hok : ∀ t ∈ incTzcRest I G cx, TabPrivOK (fun _ => False) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_h_rho _ _ _ _ _
    exact absurd ht List.not_mem_nil
  have hcan : ∀ t ∈ incTzcRest I G cx, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  refine clauses3_of_combo (ZK60.Exec.two_ne_zero_K (K := K)) _ _ _ ?_
  intro μ0 μ1 ζ h0 h1 h2
  let y : Fin (P0.draws 2) → K := fun i =>
    if hi : i.val < lv then bit (c ⟨i.val, hi⟩)
    else if i.val = lv then μ0 else if i.val = lv + 1 then μ1 else ζ
  have hy0 : y ⟨lv, hj0⟩ = μ0 := by simp [y]
  have hy1 : y ⟨lv + 1, hj1⟩ = μ1 := by simp [y]
  have hy2 : y ⟨lv + 2, hj2⟩ = ζ := by simp [y]
  have hyb : ∀ a (ha : a < lv), y ⟨a, by omega⟩ = bit (c ⟨a, ha⟩) := by
    intro a ha
    simp [y, ha]
  have hZ : ∀ i ∈ Z_range (P0.draws 2) lv 3, y i ≠ 0 := by
    intro i hi
    simp only [Z_range, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases e0 : i.val = lv
    · have : i = ⟨lv, hj0⟩ := Fin.ext e0
      rw [this, hy0]; exact h0
    by_cases e1 : i.val = lv + 1
    · have : i = ⟨lv + 1, hj1⟩ := Fin.ext e1
      rw [this, hy1]; exact h1
    · have : i = ⟨lv + 2, hj2⟩ := Fin.ext (by show i.val = lv + 2; omega)
      rw [this, hy2]; exact h2
  have hdef := incDefTZC_ok U hbij hU I G cx hdraws y hZ
  have hev := stgΦBC_sa_evalG U hbij hU xE P0 (Vi.bp cx) (incElog I G.bLogN) hP lc h Q eC rA rH iA iH
    (fun _ => False) csIO v hlc (Fp2.zero, Fp2.zero, Fp2.zero) hd 2 lv 1 4 lv hIO_vac hhd (by omega) le_rfl rfl rfl
    (incTzcRest I G cx) _ y hdef hok hcan (tzcPolyK U cx μ0 μ1 ζ)
    (fun vals hv => by
      have hz_eq : ((((stgWords U hbij y).drop (lv + 2)).take 1).getD 0 Fp2.zero).toK U = ζ := by
        rw [getD_take_lt _ 1 0 (by norm_num), getD_drop, ← hy2]
        exact stgWords_getD_toK U hbij y (lv + 2) hj2
      unfold tzcPolyK
      dsimp only
      rw [Fp2.toK_mul U hU, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y lv 2 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y lv 2 1 (by norm_num) (by omega),
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (vg_canon hv 3),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ halpha (vg_canon hv 2),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_add U _ _ (vg_canon hv 3) (Fp2.canon_mul _ _), Fp2.toK_mul U hU, hz_eq]
      simp only [vg_toK_map, Nat.add_zero, hy0, hy1])
    (fun g hg => by
      unfold tzcPolyK
      have hrel : IndDegLE 2 (fun x => g 4 x * (cx.alpha.toK U - g 2 x) - g 3 x) :=
        IndDegLE.sub (IndDegLE.mul (hg 4) (IndDegLE.sub (IndDegLE.const _) (hg 2)))
          (IndDegLE.mono (hg 3) (by norm_num))
      have hpad : IndDegLE 2 (fun x => (1 - g 1 x) * (g 3 x + ζ * g 4 x)) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1)) (IndDegLE.add (hg 3) (IndDegLE.cmul _ (hg 4)))
      exact IndDegLE.mono
        (IndDegLE.mul (hg 0) (IndDegLE.add (IndDegLE.cmul _ hrel) (IndDegLE.cmul _ hpad))) (by norm_num))
  rw [hzero y, ite_eq_left hfit, ← hcs] at hev
  set F : (Fin (stgN P0 2) → K) → K := fun x =>
    let r' : ℕ → K := fun j => ((incTzcRest I G cx).map
        (stgTabK U hbij (StageV.atLog (Vi.bp cx) (incElog I G.bLogN 2)) cs lv 1 x)).getD j 0
    (μ0 * (r' 3 * (cx.alpha.toK U - r' 1) - r' 2)) + (μ1 * ((1 - r' 0) * (r' 2 + ζ * r' 3))) with hF
  have hcube := cube_eqDraw_single (M := P0.draws 2) (N := stgN P0 2) lv (by omega) hN y c hyb F
  have hev' : (0 : K) = cubeSum (fun x : Fin (stgN P0 2) → K => eqDrawK lv lv 1 (by omega) y x * F x) := hev
  rw [hcube, hF] at hev'
  dsimp only at hev'
  linear_combination (-1 : K) * hev'

end Qt

/-! ## 4. The helpers -/

section Hd

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **The helpers `h_q`, `h_tab`, `u` as the `H_in` planes at the view `w`** (each the pair `(1, u)` of planes at the
layout's `H` offsets, as SIC_QZC, SIC_TZC and SIC_ZS read them). -/
noncomputable def shdIncHdG (U : K) (xE : ColEx Lq) (I : IncPub) (lc h Q e rH iH : ℕ)
    (w : StgVw Lq) : IncHelpers K 12 17 12 :=
  (fun b => Block.Join.planeZ U lc rH Q (stgIOXG xE lc h Q e rH iH w)
      ⟨.h, [(((incLay I 14).hOff incH_Q).1, Fp2.one), (((incLay I 14).hOff incH_Q).2, Block.fp2U)], 12, [], 0, 0⟩ b,
   fun c => Block.Join.planeZ U lc rH Q (stgIOXG xE lc h Q e rH iH w)
      ⟨.h, [(((incLay I 14).hOff incH_TAB).1, Fp2.one), (((incLay I 14).hOff incH_TAB).2, Block.fp2U)], 17, [], 0,
        0⟩ c,
   fun j => Block.Join.planeZ U lc rH Q (stgIOXG xE lc h Q e rH iH w)
      ⟨.h, [(((incLay I 14).hOff incH_U).1, Fp2.one), (((incLay I 14).hOff incH_U).2, Block.fp2U)], 12, [], 0, 0⟩ j)

end Hd

/-! ## 5. Non-vacuity -/

/-- Premises: a query bound of at least `2^20` bytes. Honest: at the salted extractor the extracted mask rows read the
view below their root's position `iM + 1`; control: a leaf and node query of a column `c` (in order, below a root
distinct from the leaf) are extracted as `c` while the empty log extracts nothing, so the extracted semantics reads the
log (`cxS_two`, `cxS_nil`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L) (S iM : ℕ),
      VwLoc (iM + 1) (stgRvG (K := GF) 0 (cxS tag L h64) (L := L) S iM))
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * 6 ≤ L) (s ℓ sib root : Dig) (c : ColR 6), ℓ ≠ root →
        cxS tag L h64 1 6
          [((saltedMerkleEncB tag L 6 h64 hr).leafQ s c, ℓ), ((saltedMerkleEncB tag L 6 h64 hr).nodeQ ℓ sib, root)]
          (some root.toList) 0 = c.1
        ∧ cxS tag L h64 1 6 [] (some root.toList) 0 = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_rfl : 2 ^ 20 ≤ 2 ^ 20),
    fun tag h64 S iM => vwLoc_stgRvG 0 (cxS tag _ h64) S iM (iM + 1) (Nat.lt_succ_self iM),
    fun tag h64 hr s ℓ sib root c hne =>
      ⟨cxS_two tag (2 ^ 20) h64 6 hr s ℓ sib root c hne, cxS_nil tag (2 ^ 20) h64 1 6 _ 0⟩⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
