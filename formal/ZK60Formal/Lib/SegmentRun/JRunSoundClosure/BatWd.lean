/-
D108, the S bundle's window system (the J7 instance lane), **THE DEGREE FACTS OF `Rel`'S SCHEDULE AT S** (`BatWn.gRunS_ok`'s
`hdegS`, `hdgS` at the filtered schedule `SBFrR.DSF`).

* **`relF`**: the five-layer union of the four relation layers and the helper layer, each restricted to the slots
  that have draws (`SBFz.drawF`), at any slot polynomials `spR`, `spH` (`SBFrR.DSF` is `relF` at S's polynomials);
* **`relF_hdeg`**, **`relF_dg`**: every kept slot's polynomial has individual degree at most its escape count `80`,
  from `spR`'s / `spH`'s degree bounds (`SchedH4.jcR4_hdeg` / `jcH4_hdeg`; the restriction keeps `Φ` and `dg`);
* **`DSF_hdeg`**, **`DSF_dg`**: the same at S's schedule `SBFrR.DSF`, from `Block.algSp_dg` and
  `W16U1.Help.helperU1_dg` (the polynomials' degree bounds; no premise left).

No premise left at S. No probability bound; the cap `5·scEps 80` is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the restriction keeps slot `3` of a schedule `[3, 20]` and drops slot `20`
at the shield's draws (failure control: slot `20` is not kept).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFrR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWn
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatWd

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Circuit (GF)
open ZK60.Layout (W16Layout)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4 (jcR4_hdeg jcH4_hdeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFz (drawF drawF_mem)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR (DSF)
open ZK60.Exec.Block.Join.W16U1

/-! ## 1. The filtered union at any slot polynomials -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} (P : BlockParams)
  (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k))
  (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k))

/-- **The filtered five-layer union** (`SBFrR.DSF`'s form). -/
noncomputable abbrev relF : ℕ → DefSched K L P :=
  fun i => if i < 4 then drawF P (w16r2DR P spR i) else drawF P (w16r2DH P spH (i - 4))

/-- **Every escape count is `80`.** -/
theorem relF_dg : ∀ i, i < 5 → ∀ k ∈ (relF P spR spH i).ks, (relF P spR spH i).dg k ≤ 80 := by
  intro i _ k _
  by_cases h4 : i < 4
  · show (if i < 4 then drawF P (w16r2DR P spR i) else drawF P (w16r2DH P spH (i - 4))).dg k ≤ 80
    rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]
    exact le_rfl
  · show (if i < 4 then drawF P (w16r2DR P spR i) else drawF P (w16r2DH P spH (i - 4))).dg k ≤ 80
    rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
    exact le_rfl

/-- **Every kept polynomial's individual degree is at most its escape count.** -/
theorem relF_hdeg (hdgR : ∀ i, i < 4 → ∀ cu rt k h, k ∈ w16r2RelKs i → (spR i cu rt k h).dg ≤ 80)
    (hdgH : ∀ cu rt k h, k ∈ w16r2RelKs 0 → (spH cu rt k h).dg ≤ 80) :
    ∀ i < 5, ∀ k ∈ (relF P spR spH i).ks, ∀ cu rt h,
      IndDegLE ((relF P spR spH i).dg k) ((relF P spR spH i).Φ cu rt k h) := by
  intro i hi k hk cu rt h
  by_cases h4 : i < 4
  · have e : relF P spR spH i = drawF P (w16r2DR P spR i) := ite_eq_left_of_eq_true _ _ (eq_true h4)
    rw [e] at hk ⊢
    exact jcR4_hdeg P spR hdgR i h4 k (drawF_mem P _ hk) cu rt h
  · have e : relF P spR spH i = drawF P (w16r2DH P spH (i - 4)) := ite_eq_right_of_eq_false _ _ (eq_false h4)
    rw [e] at hk ⊢
    exact jcH4_hdeg P spH hdgH (i - 4) (by omega) k (drawF_mem P _ hk) cu rt h

end Gen

/-! ## 2. At S's schedule `DSF` -/

section AtS

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
  {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] (U : K) (b : BlkInst4 K L SrcC FP S Lay)
  (hdr : b.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι)
  (rE QE : Cm → ℕ)
  (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
    → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (hcard : 78 < Fintype.card K)

/-- **`hdgS` AT S's `Rel` SCHEDULE.** -/
theorem DSF_dg : ∀ i, i < 5 → ∀ k ∈ (DSF U b hdr hlc RD rE QE XE4 hcard i).ks,
    (DSF U b hdr hlc RD rE QE XE4 hcard i).dg k ≤ 80 :=
  relF_dg b.jp.P _ _

/-- **`hdegS` AT S's `Rel` SCHEDULE**: from the polynomials' degree bounds. -/
theorem DSF_hdeg : ∀ i < 5, ∀ k ∈ (DSF U b hdr hlc RD rE QE XE4 hcard i).ks, ∀ cu rt h,
    IndDegLE ((DSF U b hdr hlc RD rE QE XE4 hcard i).dg k) ((DSF U b hdr hlc RD rE QE XE4 hcard i).Φ cu rt k h) :=
  relF_hdeg b.jp.P _ _ (algSp_dg U _ _ hcard) (Help.helperU1_dg U hcard b.jp.P hdr _ _ _ b.Pb S.nG)

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: at the shield's draws the restriction keeps slot `3` of `[3, 20]`. -/
theorem fxWd_keep : (3 : ℕ) ∈ [3, 20].filter (fun j => decide (0 < ZK60.Exec.Block.W16R2.shieldDraws j)) := by
  decide +kernel

/-- **Failure control**: slot `20` (no draws) is dropped. -/
theorem fxWd_drop : (20 : ℕ) ∉ [3, 20].filter (fun j => decide (0 < ZK60.Exec.Block.W16R2.shieldDraws j)) := by
  decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises j := j ∈ [3, 20].filter (fun j => decide (0 < ZK60.Exec.Block.W16R2.shieldDraws j))
  honestAccepts _ := (20 : ℕ) ∉ [3, 20].filter (fun j => decide (0 < ZK60.Exec.Block.W16R2.shieldDraws j))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(3 : ℕ), fxWd_keep, fxWd_drop⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatWd
