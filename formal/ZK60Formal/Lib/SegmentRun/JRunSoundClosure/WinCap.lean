/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W19: **the per-root caps for
`WinF.hF_of_kinds` at J's window family** (`RelInst.JBW`: one window of each kind on a block root; the stage roots
carry one window each).

* `jbwCap`: a block root's cap by kind (first rung, later rungs, `M`, `Sc`, `Rel`, `Lk`, `IO`); `sum_jbw` (a sum over
  `JBW` is its seven values); **`sum_jbwCap`**: the block root's caps sum to
  `ε_F + ε_L + ε_M + ε_Sc + ε_Rel + ε_Lk + ε_IO`, with (window cores) `ε_M = maskEps nFunctionals S`
  (`WinBF.mFacts`), `ε_Sc = scEps dmax` (`WinBF.scFacts`), `ε_Rel = nR·scEps ddR` (the union window, `WinBU.bUPlug_e`;
  `(nR + nH)·scEps (max ddR ddH)` when the helper layers join it), `ε_Lk = scEps (|ι| + 2|π| + 2|image T|)`
  (`WinBF.sqFacts`), `ε_IO = 1·scEps 1` (the union window at `n = 1`); `ε_F`, `ε_L` the tower lanes'.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `sum_jbw` at the kind indicator of `Rel` gives `1` (`cap_rel_one`), and the
failure fixture: at the constant `0` the sum is `0` (`cap_zero`), so the sum reads every kind's value.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInst

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCap

open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JBW)
open scoped ENNReal

/-- **A block root's cap by window kind.** -/
def jbwCap (εF εL εM εSc εRel εLk εIO : ℝ≥0∞) : JBW → ℝ≥0∞
  | .first => εF
  | .later => εL
  | .m => εM
  | .sc => εSc
  | .rel => εRel
  | .lk => εLk
  | .io => εIO

/-- A sum over `JBW` is its seven values. -/
theorem sum_jbw (g : JBW → ℝ≥0∞) :
    ∑ j, g j = g .first + g .later + g .m + g .sc + g .rel + g .lk + g .io := by
  rw [show (Finset.univ : Finset JBW) = {JBW.first, .later, .m, .sc, .rel, .lk, .io} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

/-- **The block root's caps sum** (`hF_of_kinds`'s `hsum` at a block root). -/
theorem sum_jbwCap (εF εL εM εSc εRel εLk εIO : ℝ≥0∞) :
    ∑ j, jbwCap εF εL εM εSc εRel εLk εIO j = εF + εL + εM + εSc + εRel + εLk + εIO :=
  sum_jbw _

/-! ## Non-vacuity -/

/-- The kind indicator of `Rel` sums to `1`. -/
theorem cap_rel_one : ∑ j, jbwCap 0 0 0 0 1 0 0 j = 1 := by
  rw [sum_jbwCap]
  simp

/-- **Failure fixture**: the constant `0` sums to `0`. -/
theorem cap_zero : ∑ j, jbwCap 0 0 0 0 0 0 0 j = 0 := by
  rw [sum_jbwCap]
  simp

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℝ≥0∞
  premises x := x = 1
  honestAccepts x := ∑ j, jbwCap 0 0 0 0 x 0 0 j = x ∧ ∑ j, jbwCap 0 0 0 0 0 0 0 j = 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℝ≥0∞), rfl, cap_rel_one, cap_zero⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCap
