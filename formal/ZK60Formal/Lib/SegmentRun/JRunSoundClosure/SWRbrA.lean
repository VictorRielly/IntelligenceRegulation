/-
Profile J v2 (D109), the S bundle's stage windows, part 3: **the round-by-round soundness of OUT-C's define draws at the
salted extractor**, first half: the twins of W16R2's `OffZero` bridges (`RunStgShieldToK.offZero_standalone_draw`,
`offZero_host_draw`) and of the OUT-C slot bridges `outc_slot0_offZero`, `outc_slot2_offZero`
(`RunStgShieldDg`), with the claims' semantics `stgCsv … tag h64` (v1's two-query leaf) replaced by `SWExt.stgCsvG … xE`
at ANY column extractor `xE` (the proofs read the extracted matrix only through `claimSem`, as v1's do; the sub-lemmas
`stgTabK_indDegG`, `tabsK_getD_indDegG`, `stgSpT_eval_and_degG`, `outc_ss_spT_degG` were twinned earlier), and the
generic `ssh_rbrO_canonG` (`stgDefSqV_rbrZ_canon` at `sshΦOG`).

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): OUT-C's IO slot `0` hosts nothing and
draws `dBits`, so its escape set is empty and `sshDgO 0 = 2 = 1 + 1` (`ssh_rbrO_canonG`'s `hdg` at `d = 1`); failure
control: `sshDgO 5 = 12 ≠ 1 + 1` (the DZC slot needs degree `11`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunStgShieldDg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBaseA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutE
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrA

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA (stgTabK_indDegG tabsK_getD_indDegG stgSpT_eval_and_degG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA (sshΦOG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutB (outc_pd_spT_degG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutE (outc_ss_spT_degG)
section ToKG

variable {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

open Classical in
theorem offZero_standalone_drawG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc) (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k n e sdeg m d : ℕ)
    (hhd : hd.length = k) (hm : m ≤ P0.draws k) (hmn : m ≤ n)
    (hkind : P.kind k = .standalone) (hsh : Block.slotShape P k = (n, e, sdeg))
    (Z : Finset (Fin (P0.draws k)))
    (restTabs : List Block.Tab) (polyOf : (Fin (P0.draws k) → K) → List Fp2 → Fp2)
    (hdef_ok : ∀ y, (∀ i ∈ Z, y i ≠ 0) →
      P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y)
        = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, polyOf y, []⟩)
    (hdef_err : ∀ y, (∃ i ∈ Z, y i = 0) →
      ∃ msg, P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y) = .error msg)
    (hok : ∀ t ∈ restTabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyYK : (Fin (P0.draws k) → K) → (ℕ → K) → K)
    (hpK : ∀ y, (∀ i ∈ Z, y i ≠ 0) → ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (polyOf y vals).toK U = polyYK y (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDegX : ∀ y, (∀ i ∈ Z, y i ≠ 0) → ∀ g : ℕ → (Fin (stgN P0 k) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyYK y (fun idx => g idx x)))
    (hpDegY : ∀ (x : Fin (stgN P0 k) → K) (rt : ℕ → K),
      IndDegLE d (fun y => polyYK y (fun idx => match idx with
        | 0 => eqDrawK m n e hm y x
        | j + 1 => rt j))) :
    let cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v
    ∃ Pp : (Fin (P0.draws k) → K) → K,
      IndDegLE d Pp ∧ OffZero Z (fun y => stgΦB U hbij P0 P cs bga hd k (stgWords U hbij y)) Pp := by
  intro cs
  let Pp : (Fin (P0.draws k) → K) → K := fun y =>
    if tabsFit n restTabs then
      cubeSum (fun x : Fin (stgN P0 k) → K =>
        polyYK y (fun idx => match idx with
          | 0 => eqDrawK m n e hm y x
          | j + 1 => (restTabs.map (stgTabK U hbij P cs n e x)).getD j 0))
    else 0
  refine ⟨Pp, ?_, fun y => ⟨fun hZ => ?_, fun ⟨i, hi, hy0⟩ => ?_⟩⟩
  · unfold Pp
    by_cases hfit : tabsFit n restTabs
    · simp only [hfit, ↓reduceIte]
      exact indDegLE_cubeSum _ (fun x => hpDegY x _)
    · simp only [hfit, ↓reduceIte]
      exact IndDegLE.const 0
  · have hdef := hdef_ok y hZ
    have htake : (hd ++ [stgWords U hbij y]).take k = hd := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hgetD : (hd ++ [stgWords U hbij y]).getD k [] = stgWords U hbij y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hhd]
    have hdef' : P.define k ⟨bga.1, bga.2.1, bga.2.2, (hd ++ [stgWords U hbij y]).take k⟩
        ((hd ++ [stgWords U hbij y]).getD k [])
        = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, polyOf y, []⟩ := by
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
      hlc hIOd bga (hd ++ [stgWords U hbij y]) k n e sdeg hsh _ _ _ hdef' hok' hcan' (polyYK y)
      (hpK y hZ) (hpDegX y hZ)
    have hguard : IndDegLE (Block.slotShape P0 k).2.2 (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) k)
        ∧ ∀ hk ∈ ([] : List (ℕ × Fp2)), IndDegLE (Block.slotShape P0 hk.1).2.2
            (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hk.1) :=
      ⟨hdegSp, fun _ hm => absurd hm List.not_mem_nil⟩
    dsimp only
    unfold stgΦB
    rw [hdef]
    dsimp only
    rw [ite_eq_left hguard, hkind, heqSp]
    have hfit_iff : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) ↔ tabsFit n restTabs := by
      constructor
      · exact fun hf t ht => hf t (List.mem_cons_of_mem _ ht)
      · intro hf t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · show 0 + ((stgWords U hbij y).take m).length ≤ n
          rw [List.length_take, stgWords_length]; omega
        · exact hf t ht
    unfold Pp
    by_cases hfit : tabsFit n restTabs
    · have hfit' : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := hfit_iff.mpr hfit
      simp only [hfit, hfit', ↓reduceIte]
      congr 1; funext x; congr 1; funext idx
      cases idx with
      | zero =>
        exact stgTabK_eq_draw U hbij P cs m n e hm hmn y x
      | succ j =>
        rfl
    · have hfit' : ¬ tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := fun hf => hfit (hfit_iff.mp hf)
      simp only [hfit, hfit', ↓reduceIte]
      unfold cubeSum; simp
  · obtain ⟨msg, hmsg⟩ := hdef_err y ⟨i, hi, hy0⟩
    dsimp only
    unfold stgΦB
    rw [hmsg]

open Classical in
theorem offZero_host_drawG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc) (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k hSlot nuIdx n e sdeg m d : ℕ)
    (hhd : hd.length = k) (hhSlot : hSlot < k) (hnu : nuIdx < P0.draws k)
    (hd1 : 1 ≤ d) (hm : m ≤ P0.draws k) (hmn : m ≤ n)
    (hkind : P.kind k = .host) (hsh : Block.slotShape P k = (n, e, sdeg))
    (hdegH : IndDegLE (Block.slotShape P0 hSlot).2.2
      (stgSpT U hbij P0 P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd hSlot))
    (Z : Finset (Fin (P0.draws k)))
    (restTabs : List Block.Tab) (polyOf : (Fin (P0.draws k) → K) → List Fp2 → Fp2)
    (hdef_ok : ∀ y, (∀ i ∈ Z, y i ≠ 0) →
      P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y)
        = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, polyOf y,
            [(hSlot, (stgWords U hbij y).getD nuIdx Fp2.zero)]⟩)
    (hdef_err : ∀ y, (∃ i ∈ Z, y i = 0) →
      ∃ msg, P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y) = .error msg)
    (hok : ∀ t ∈ restTabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyYK : (Fin (P0.draws k) → K) → (ℕ → K) → K)
    (hpK : ∀ y, (∀ i ∈ Z, y i ≠ 0) → ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (polyOf y vals).toK U = polyYK y (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDegX : ∀ y, (∀ i ∈ Z, y i ≠ 0) → ∀ g : ℕ → (Fin (stgN P0 k) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyYK y (fun idx => g idx x)))
    (hpDegY : ∀ (x : Fin (stgN P0 k) → K) (rt : ℕ → K),
      IndDegLE d (fun y => polyYK y (fun idx => match idx with
        | 0 => eqDrawK m n e hm y x
        | j + 1 => rt j))) :
    let cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v
    ∃ Pp : (Fin (P0.draws k) → K) → K,
      IndDegLE d Pp ∧ OffZero Z (fun y => stgΦB U hbij P0 P cs bga hd k (stgWords U hbij y)) Pp := by
  intro cs
  let cHosted : K := cubeSum (stgSpT U hbij P0 P cs bga hd hSlot)
  let Pp : (Fin (P0.draws k) → K) → K := fun y =>
    (if tabsFit n restTabs then
      cubeSum (fun x : Fin (stgN P0 k) → K =>
        polyYK y (fun idx => match idx with
          | 0 => eqDrawK m n e hm y x
          | j + 1 => (restTabs.map (stgTabK U hbij P cs n e x)).getD j 0))
    else 0) - y ⟨nuIdx, hnu⟩ * cHosted
  refine ⟨Pp, ?_, fun y => ⟨fun hZ => ?_, fun ⟨i, hi, hy0⟩ => ?_⟩⟩
  · unfold Pp
    refine IndDegLE.sub ?_ ?_
    · by_cases hfit : tabsFit n restTabs
      · simp only [hfit, ↓reduceIte]
        exact indDegLE_cubeSum _ (fun x => hpDegY x _)
      · simp only [hfit, ↓reduceIte]
        exact IndDegLE.const 0
    · have hlin : IndDegLE 1 (fun y : Fin (P0.draws k) → K => y ⟨nuIdx, hnu⟩ * cHosted) :=
        IndDegLE_mulc (indDegLE_coord (K := K) ⟨nuIdx, hnu⟩) cHosted
      exact IndDegLE.mono hlin hd1
  · have hdef := hdef_ok y hZ
    have htake : (hd ++ [stgWords U hbij y]).take k = hd := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hgetD : (hd ++ [stgWords U hbij y]).getD k [] = stgWords U hbij y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hhd]
    have hdef' : P.define k ⟨bga.1, bga.2.1, bga.2.2, (hd ++ [stgWords U hbij y]).take k⟩
        ((hd ++ [stgWords U hbij y]).getD k [])
        = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, polyOf y,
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
      hlc hIOd bga (hd ++ [stgWords U hbij y]) k n e sdeg hsh _ _ _ hdef' hok' hcan' (polyYK y)
      (hpK y hZ) (hpDegX y hZ)
    have hSpH : stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hSlot
        = stgSpT U hbij P0 P cs bga hd hSlot :=
      stgSpT_take U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hd hSlot
        (List.take_append_of_le_length (by omega))
    have hguard : IndDegLE (Block.slotShape P0 k).2.2 (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) k)
        ∧ ∀ hk ∈ ([(hSlot, (stgWords U hbij y).getD nuIdx Fp2.zero)] : List (ℕ × Fp2)),
            IndDegLE (Block.slotShape P0 hk.1).2.2
              (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hk.1) := by
      refine ⟨hdegSp, fun hk hmem => ?_⟩
      rw [List.mem_singleton] at hmem; subst hmem
      dsimp only
      rw [hSpH]; exact hdegH
    dsimp only
    unfold stgΦB
    rw [hdef]
    dsimp only
    rw [ite_eq_left hguard, hkind, heqSp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hSpH, stgWords_getD_toK U hbij y nuIdx hnu]
    have hfit_iff : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) ↔ tabsFit n restTabs := by
      constructor
      · exact fun hf t ht => hf t (List.mem_cons_of_mem _ ht)
      · intro hf t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · show 0 + ((stgWords U hbij y).take m).length ≤ n
          rw [List.length_take, stgWords_length]; omega
        · exact hf t ht
    unfold Pp cHosted
    congr 1
    by_cases hfit : tabsFit n restTabs
    · have hfit' : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := hfit_iff.mpr hfit
      simp only [hfit, hfit', ↓reduceIte]
      congr 1; funext x; congr 1; funext idx
      cases idx with
      | zero =>
        exact stgTabK_eq_draw U hbij P cs m n e hm hmn y x
      | succ j =>
        rfl
    · have hfit' : ¬ tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := fun hf => hfit (hfit_iff.mp hf)
      simp only [hfit, hfit', ↓reduceIte]
      unfold cubeSum; simp
  · obtain ⟨msg, hmsg⟩ := hdef_err y ⟨i, hi, hy0⟩
    dsimp only
    unfold stgΦB
    rw [hmsg]

end ToKG

section OutcRbrG

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (xE : ColEx L)

theorem ssh_rbrO_canonG (P0 : Block.BlockParams) (F : ℕ → StageV.OutcV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (absOf : QB L → Option (List UInt8)) (dg : ℕ → ℕ) (k d : ℕ)
    (Z : Finset (Fin (P0.draws k))) (hdg : dg k = d + 1)
    (hoff : ∀ v hh, (∀ a ∈ hh.1, a.Canon) → hh.1.length = 2 → hh.2.length = k →
      ∃ Pp : (Fin (P0.draws k) → K) → K, IndDegLE d Pp
        ∧ OffZero Z (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO v k hh) Pp) :
    (stgDefSqV P0 2 hdrLen absOf (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) dg k).Rbr :=
  stgDefSqV_rbrZ_canon P0 2 hdrLen absOf _ dg k d Z hdg hoff

omit [Fintype K] [DecidableEq K] in
theorem outc_slot0_offZeroG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (hIO : StgCsIODeg U hbij Vo.geo.bLogN (OutcPrivIO Vo.pub) csIO)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (hhd : hd.length = 0) :
    ∃ Pp : (Fin (P0.draws 0) → K) → K,
      IndDegLE 1 Pp ∧ OffZero ∅
        (fun y => stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd 0 (stgWords U hbij y)) Pp := by
  let O := Vo.pub; let G := Vo.geo; let L0 := outcLay O G.bLogN
  have hdraws : P0.draws 0 = O.dBits := by rw [hP.1]; rfl
  refine offZero_standalone_drawG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (OutcPrivIO O) csIO v
    hlc hIO bga hd 0 O.dBits 1 2 O.dBits 1 hhd (by omega) le_rfl rfl rfl ∅
    [.priv ⟨.a, [(L0.aOff ocC_X, Fp2.one)], L0.aLog.getD ocC_X 0,
       fixedC (List.replicate O.lift Fp2.zero) ++ rhoC 0 O.dBits,
       L0.aMaskBase + 2 * (L0.prefixA 0 + 0), 0⟩,
     .priv ⟨.inp, [(0, Fp2.one)], O.bOutLog,
       fixedBits O.verdictRow O.tBits ++ rhoC 0 O.dBits, G.bOutRow, 0⟩]
    (fun _ => ioPoly)
    (fun y _ => outcDefIO_ok O G (stgWords U hbij y))
    (fun _ ⟨_, hi, _⟩ => by simp at hi)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_fixed_rho _ _ _ _ _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_outc_io0 O _
      exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun _ g => g 0 * (g 1 - g 2))
    (fun _ _ vals hv => by
      unfold ioPoly
      rw [Fp2.toK_mul U hU, Fp2.toK_sub U _ _ (vg_canon hv 1) (vg_canon hv 2),
          vg_toK_map, vg_toK_map, vg_toK_map])
    (fun _ _ g hg => IndDegLE.mul (hg 0) (IndDegLE.sub (hg 1) (hg 2)))
    (fun x rt => IndDegLE_mulc (indDegLE_eqDrawK O.dBits O.dBits 1 (by omega) x) (rt 0 - rt 1))

omit [Fintype K] [DecidableEq K] in
theorem outc_slot2_offZeroG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (hhd : hd.length = 2) :
    ∃ Pp : (Fin (P0.draws 2) → K) → K,
      IndDegLE 1 Pp ∧ OffZero (Z_range (P0.draws 2) 1 6)
        (fun y => stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd 2 (stgWords U hbij y)) Pp := by
  let O := Vo.pub; let G := Vo.geo; let L0 := outcLay O G.bLogN
  have hdraws : P0.draws 2 = 7 := by rw [hP.1]; rfl
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have hj1 : 1 < P0.draws 2 := by omega
  have hj2 : 2 < P0.draws 2 := by omega
  have hj3 : 3 < P0.draws 2 := by omega
  have hj4 : 4 < P0.draws 2 := by omega
  have hj5 : 5 < P0.draws 2 := by omega
  have hj6 : 6 < P0.draws 2 := by omega
  refine offZero_host_drawG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v
    hlc hIO_vac bga hd 2 1 5 OutcPub.toLog 1 3 OutcPub.toLog 1 hhd (by norm_num) hj5 le_rfl
    (show OutcPub.toLog ≤ P0.draws 2 by show 1 ≤ P0.draws 2; omega) le_rfl rfl rfl
    (outc_ss_spT_degG U hbij xE hU P0 Vo hP lc h Q eC rA rH iA iH csIO v hlc bga hd)
    (Z_range (P0.draws 2) 1 6)
    ([.pub (supp 1 (2 ^ OutcPub.toLog)),
      .priv ⟨.a, [(L0.aOff ocC_D, Fp2.one)], L0.aLog.getD ocC_D 0,
        rhoC 0 (L0.aLog.getD ocC_D 0), L0.aMaskBase + 2 * (L0.prefixA 2 + 0), 0⟩,
      .priv ⟨.a, [(L0.aOff ocC_DSQ, Fp2.one)], L0.aLog.getD ocC_DSQ 0,
        rhoC 0 (L0.aLog.getD ocC_DSQ 0), L0.aMaskBase + 2 * (L0.prefixA 2 + 1), 0⟩]
     ++ ((List.range (3 * OutcPub.limbsIsqrt)).zipIdx 2).map (fun p =>
       Block.Tab.priv ⟨.a, [(L0.aOff ocC_LIMB + 2 * p.1, Fp2.one)], OutcPub.toLog,
         rhoC 0 OutcPub.toLog, L0.aMaskBase + 2 * (L0.prefixA 2 + p.2), 0⟩))
    (fun y =>
      let dr := stgWords U hbij y
      tzcPoly ((dr.drop 1).take 4) (dr.getD 5 Fp2.zero) (dr.getD 6 Fp2.zero) (kI O.ceps))
    (fun y hZ => by dsimp only; exact outcDefTZC_ok U hbij hU O G hdraws y hZ)
    (fun y hZ => outcDefTZC_err U hbij hU O G y hZ)
    (fun t ht => by
      rcases List.mem_append.mp ht with ht1 | ht2
      · rcases List.mem_cons.mp ht1 with rfl | ht1; · exact tabPrivOK_pub _ _
        rcases List.mem_cons.mp ht1 with rfl | ht1; · exact tabPrivOK_a_rho _ _ _ _
        rcases List.mem_cons.mp ht1 with rfl | ht1; · exact tabPrivOK_a_rho _ _ _ _
        exact absurd ht1 List.not_mem_nil
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht2
        exact tabPrivOK_a_rho _ _ _ _)
    (fun t ht pt s he => by
      rcases List.mem_append.mp ht with ht1 | ht2
      · rcases List.mem_cons.mp ht1 with rfl | ht1; · cases he
        rcases List.mem_cons.mp ht1 with rfl | ht1; · cases he
        rcases List.mem_cons.mp ht1 with rfl | ht1; · cases he
        exact absurd ht1 List.not_mem_nil
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht2; cases he)
    (fun y g =>
      let dl := l3K g 4
      let a1 := l3K g 7
      let a2 := l3K g 10
      let pad := (1 - g 1) * (g 2 + y ⟨6, hj6⟩ * g 3)
      let zc := (((y ⟨1, hj1⟩ * (g 3 - g 2 * g 2)) + (y ⟨2, hj2⟩ * (g 2 - dl)))
        + (y ⟨3, hj3⟩ * (((g 2 + g 2) - a1) - a2))) + (y ⟨4, hj4⟩ * pad)
      (g 0 * zc) + ((y ⟨5, hj5⟩ * g 1) * ((g 3 + a1) - (kI O.ceps).toK U)))
    (fun y _ vals hv => by
      unfold tzcPoly
      rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU,
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
          Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y 1 4 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y 1 4 1 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y 1 4 2 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y 1 4 3 (by norm_num) (by omega),
          Fp2.toK_sub U _ _ (vg_canon hv 3) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
          Fp2.toK_sub U _ _ (vg_canon hv 2) (l3W_canon _ _),
          Fp2.toK_sub U _ _ (Fp2.canon_sub _ _ (Fp2.canon_add _ _) (l3W_canon _ _)) (l3W_canon _ _),
          Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (l3W_canon _ _),
          Fp2.toK_add U _ _ (vg_canon hv 2) (vg_canon hv 2),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_add U _ _ (vg_canon hv 2) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (kI_canon _),
          Fp2.toK_add U _ _ (vg_canon hv 3) (l3W_canon _ _),
          stgWords_getD_toK U hbij y 5 hj5, stgWords_getD_toK U hbij y 6 hj6,
          l3W_toK U vals hv 4, l3W_toK U vals hv 7, l3W_toK U vals hv 10]
      simp only [vg_toK_map])
    (fun y _ g hg => by
      have hdl := indDegLE_l3K g hg 4
      have ha1 := indDegLE_l3K g hg 7
      have ha2 := indDegLE_l3K g hg 10
      have hc0 : IndDegLE 2 (fun x => g 3 x - g 2 x * g 2 x) :=
        IndDegLE.sub (IndDegLE.mono (hg 3) (by norm_num)) (IndDegLE.mul (hg 2) (hg 2))
      have hc1 : IndDegLE 2 (fun x => g 2 x - l3K (fun idx => g idx x) 4) :=
        IndDegLE.mono (IndDegLE.sub (hg 2) hdl) (by norm_num)
      have hc2 : IndDegLE 2 (fun x => ((g 2 x + g 2 x) - l3K (fun idx => g idx x) 7) - l3K (fun idx => g idx x) 10) :=
        IndDegLE.mono (IndDegLE.sub (IndDegLE.sub (IndDegLE.add (hg 2) (hg 2)) ha1) ha2) (by norm_num)
      have hpad : IndDegLE 2 (fun x => (1 - g 1 x) * (g 2 x + y ⟨6, hj6⟩ * g 3 x)) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1))
          (IndDegLE.add (hg 2) (IndDegLE.cmul _ (hg 3)))
      have hzc : IndDegLE 2 (fun x =>
          (((y ⟨1, hj1⟩ * (g 3 x - g 2 x * g 2 x)) + (y ⟨2, hj2⟩ * (g 2 x - l3K (fun idx => g idx x) 4)))
            + (y ⟨3, hj3⟩ * (((g 2 x + g 2 x) - l3K (fun idx => g idx x) 7) - l3K (fun idx => g idx x) 10)))
            + (y ⟨4, hj4⟩ * ((1 - g 1 x) * (g 2 x + y ⟨6, hj6⟩ * g 3 x)))) :=
        IndDegLE.add (IndDegLE.add (IndDegLE.add (IndDegLE.cmul _ hc0) (IndDegLE.cmul _ hc1)) (IndDegLE.cmul _ hc2))
          (IndDegLE.cmul _ hpad)
      have hhost : IndDegLE 2 (fun x => (y ⟨5, hj5⟩ * g 1 x) * ((g 3 x + l3K (fun idx => g idx x) 7) - (kI O.ceps).toK U)) :=
        IndDegLE.mul (IndDegLE.cmul _ (hg 1)) (IndDegLE.sub (IndDegLE.add (hg 3) ha1) (IndDegLE.const _))
      exact IndDegLE.add (IndDegLE.mul (hg 0) hzc) (IndDegLE.mono hhost (by norm_num)))
    (fun x rt => by
      dsimp only [l3K]
      have hto : OutcPub.toLog = 1 := rfl
      refine IndDegLE.add ?_ (IndDegLE_mulc (IndDegLE_mulc (indDegLE_coord ⟨5, hj5⟩) _) _)
      refine indDegLE_eq_mul_upper OutcPub.toLog OutcPub.toLog 1 1 le_rfl (by omega) x _ ?_ (fun i hi y t => ?_)
      · exact IndDegLE.add (IndDegLE.add (IndDegLE.add
            (IndDegLE_mulc (indDegLE_coord ⟨1, hj1⟩) _)
            (IndDegLE_mulc (indDegLE_coord ⟨2, hj2⟩) _))
            (IndDegLE_mulc (indDegLE_coord ⟨3, hj3⟩) _))
          (indDegLE_mu_pad ⟨4, hj4⟩ ⟨6, hj6⟩
            (fun he => by have := congrArg Fin.val he; dsimp only at this; omega) _ _ _)
      · rw [hto] at hi
        rw [update_lt_get y t i 1 1 hi le_rfl hj1,
            update_lt_get y t i 1 2 hi (by omega) hj2,
            update_lt_get y t i 1 3 hi (by omega) hj3,
            update_lt_get y t i 1 4 hi (by omega) hj4,
            update_lt_get y t i 1 6 hi (by omega) hj6])

end OutcRbrG

/-! ## Non-vacuity -/

/-- Premises: slot `k`'s escape count is `1 + 1` (`ssh_rbrO_canonG`'s `hdg` at `d = 1`). Honest: OUT-C's IO slot `0`;
failure control: the DZC slot `5` has escape count `12`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := sshDgO k = 1 + 1
  honestAccepts k := k = 0 ∧ sshDgO 5 ≠ 1 + 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrA
