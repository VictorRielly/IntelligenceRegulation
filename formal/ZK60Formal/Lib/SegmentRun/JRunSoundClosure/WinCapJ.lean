/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W22: **the block-root caps fixed at J's
installed parameters** where they allow it. J's installed block parameters `jPk … k` are W16R2's Shieldstral
`export_u1` block parameters (`JRunInst.jPk`, `InstGeo`), whose relation schedules the W16R2 port fixes: four relation
layers `CoverW16Inst.w16r2DR P (algSp …)` and one helper layer `w16r2DH P (spHU1 …)`, every schedule of escape count
`80` (`SlotPolyW16.schedOf … (fun _ => 80)`; certified degrees `BlockAlgInst.algSp_dg`, `BlockW16U1Help.helperU1_dg`,
both `≤ 80`; the installed instance in `RunBlkU1Doom`).

* `shieldSlots_dmax`, **`jPk_dmax`**: every slot of J's installed blocks has sumcheck degree at most `5`
  (`W16R2.shieldSlots`; `5` is attained: `shieldSlots_dmax_attained`), so `Sc`'s cap is `scEps 5`
  (`WinBF.scFacts` at `dmax = 5`);
* **`w16r2RelH`** (the `rel` window's `4 + 1` joined layers in `WinCvH.relHCover`'s form, relation layers first) and
  `w16r2RelH_dg` (every joined schedule's escape count is `80`), so the `rel` window's cap under option (b) is
  `(4 + 1)·scEps 80` (`WinBU.bUPlug_e` at `εmax = scEps 80`, with `WinBF.sqFacts` at `emax = 80`);
* **`jbwCapJ`**, **`sum_jbwCapJ`**: a block root's caps at J: `ε_F + ε_L + ε_M + scEps 5 + 5·scEps 80 + ε_Lk +
  scEps 1` (`ε_M = maskEps 34 23` at J, `Budget97.jcTot_eq`; `ε_Lk = scEps (|ι| + 2|π| + 2|image T|)` stays with the
  lookup lists; `ε_F`, `ε_L` the tower lanes').

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the degree bound is attained (`shieldSlots_dmax_attained`: a slot of
degree `5`), and the failure fixture `shieldSlots_not_dmax4`: `4` is not a bound, so `scEps 5` is the least cap this
argument gives; `sum_jbwCapJ` at zero tower, `M` and `Lk` terms reads `scEps 5 + 5·scEps 80 + scEps 1`. No new
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCap
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSc
import ZK60Formal.CoverW16Inst
import ZK60Formal.JRunInst

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JBW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCap (jbwCap sum_jbwCap)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open scoped ENNReal

/-! ## 1. `Sc`: the slots' degrees at J -/

/-- Every Shieldstral slot has sumcheck degree at most `5`. -/
theorem shieldSlots_dmax : ∀ x ∈ ZK60.Exec.Block.W16R2.shieldSlots, x.2.2 ≤ 5 := by decide

/-- The degree `5` is attained (slot `14`). -/
theorem shieldSlots_dmax_attained : ∃ x ∈ ZK60.Exec.Block.W16R2.shieldSlots, x.2.2 = 5 :=
  ⟨(19, 1, 5), by decide, rfl⟩

/-- **Failure fixture**: `4` does not bound the Shieldstral slot degrees. -/
theorem shieldSlots_not_dmax4 : ¬ ∀ x ∈ ZK60.Exec.Block.W16R2.shieldSlots, x.2.2 ≤ 4 := by decide

section Inst

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **Every slot of J's installed block `k` has sumcheck degree at most `5`** (`Sc`'s `dmax = 5`). -/
theorem jPk_dmax (k i : ℕ) (hi : i < (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length) :
    (slotShape (jPk tag ioIn ioOut checkOpening Rp k) i).2.2 ≤ 5 := by
  have hs := jPk_slots tag ioIn ioOut checkOpening Rp k
  rw [hs] at hi
  have hmem : ZK60.Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0) ∈ ZK60.Exec.Block.W16R2.shieldSlots := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  show ((jPk tag ioIn ioOut checkOpening Rp k).geom.slots.getD i (0, 0, 0)).2.2 ≤ 5
  rw [hs]
  exact shieldSlots_dmax _ hmem

end Inst

/-! ## 2. `Rel` with the helpers (option (b)): the joined layers at J -/

section Rel

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The `rel` window's joined layers at W16R2's schedules**: the four relation layers, then the helper layer
(`WinCvH.relHCover`'s `fun i => if i < nR then DR i else DH (i - nR)` at `nR = 4`). -/
def w16r2RelH (P : BlockParams) (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k))
    (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) : ℕ → DefSched K L P :=
  fun i => if i < 4 then w16r2DR P spR i else w16r2DH P spH (i - 4)

/-- **Every joined schedule's escape count is `80`.** -/
theorem w16r2RelH_dg (P : BlockParams) (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k))
    (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) (i k : ℕ) :
    (w16r2RelH P spR spH i).dg k = 80 := by
  unfold w16r2RelH
  split_ifs <;> rfl

end Rel

/-! ## 3. The block root's caps at J -/

/-- **A block root's caps at J** by kind: `Sc` at `scEps 5`, `Rel` (with the helpers) at `(4 + 1)·scEps 80`, `IO` at
`1·scEps 1`; the first rung, later rungs, `M` and `Lk` as given. -/
noncomputable def jbwCapJ (εF εL εM εLk : ℝ≥0∞) : JBW → ℝ≥0∞ :=
  jbwCap εF εL εM (scEps 5) (((4 + 1 : ℕ) : ℝ≥0∞) * scEps 80) εLk ((1 : ℝ≥0∞) * scEps 1)

/-- **The block root's caps at J sum to** `ε_F + ε_L + ε_M + scEps 5 + 5·scEps 80 + ε_Lk + scEps 1`. -/
theorem sum_jbwCapJ (εF εL εM εLk : ℝ≥0∞) :
    ∑ j, jbwCapJ εF εL εM εLk j = εF + εL + εM + scEps 5 + 5 * scEps 80 + εLk + scEps 1 := by
  unfold jbwCapJ
  rw [sum_jbwCap]
  norm_num

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): the slot degree bound `5` is attained and `4` is not a bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × ℕ
  premises x := x ∈ ZK60.Exec.Block.W16R2.shieldSlots
  honestAccepts x := x.2.2 = 5 ∧ (∀ y ∈ ZK60.Exec.Block.W16R2.shieldSlots, y.2.2 ≤ 5)
    ∧ ¬ ∀ y ∈ ZK60.Exec.Block.W16R2.shieldSlots, y.2.2 ≤ 4

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(19, 1, 5), (show ((19, 1, 5) : ℕ × ℕ × ℕ) ∈ ZK60.Exec.Block.W16R2.shieldSlots by decide), rfl, shieldSlots_dmax,
    shieldSlots_not_dmax4⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapJ
