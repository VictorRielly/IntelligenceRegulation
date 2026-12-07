/-
Profile J (`w16b6j-dev-v1`): **the J7 constant plus the refined far case fold under the D63 target**.

* **`εJB_far_le`**: for every `qa`, `ConstJB.εJB 3909225842 qa + FarTightJ.jfxEpsFarT (qa + 613)
  ≤ qa·2^-100 + 2^-95`: per query `43,425,168 + 262,172 = 43,687,340 ≤ 2^28` units, constant
  `7,034,763,766 + 160,973,608 = 7,195,737,374 ≤ 2^33` units (about `2^-95.256`). `qa + 613` is the far case's stage
  prover budget at J (`InLenJ.jFarN_J`), and `εJB 3909225842 qa + b` is `SplitJTZ.jDeployed_closed_JTZ_le`'s bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the folded sum at `qa = 0` is below `1`; failure fixture
`far_old_fold_fails`: with the former far weight (`614·2,621,444` units) the constant is over `2^33`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarTightJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarFoldJ

open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ totQ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (εJB totCB totCB_NC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (jfxEpsFarT jfxEpsFarT_J)
open scoped ENNReal

/-- **THE J7 CONSTANT PLUS THE REFINED FAR CASE IS WITHIN `qa·2^-100 + 2^-95`.** -/
theorem εJB_far_le (qa : ℕ) :
    εJB 3909225842 qa + jfxEpsFarT (qa + 613) ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  rw [jfxEpsFarT_J]
  unfold εJB
  rw [totCB_NC, totQ_eq, ← u28, ← u33]
  have h : (qa : ℝ≥0∞) * ((43425168 : ℕ) : ℝ≥0∞) * uJ + ((7034763766 : ℕ) : ℝ≥0∞) * uJ
      + ((qa : ℝ≥0∞) * (262172 : ℝ≥0∞) * uJ + (160973608 : ℝ≥0∞) * uJ)
      = (qa : ℝ≥0∞) * (((43687340 : ℕ) : ℝ≥0∞) * uJ) + ((7195737374 : ℕ) : ℝ≥0∞) * uJ := by
    push_cast
    ring
  rw [h]
  gcongr <;> exact Nat.cast_le.mpr (by decide)

/-- **Failure fixture**: the former far weight does not fold (FINDING 18). -/
theorem far_old_fold_fails : ¬ (totCB 3909225842 + 614 * 2621444 ≤ 2 ^ 33) := by
  rw [totCB_NC]
  norm_num

/-! ## Non-vacuity -/

theorem fold_lt_one : εJB 3909225842 0 + jfxEpsFarT (0 + 613) < 1 := by
  refine lt_of_le_of_lt (εJB_far_le 0) ?_
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact pow_lt_one₀ (by norm_num) (ENNReal.inv_lt_one.mpr (by norm_num)) (by norm_num)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises qa := qa = 0
  honestAccepts qa := εJB 3909225842 qa + jfxEpsFarT (qa + 613) < 1 ∧ ¬ (totCB 3909225842 + 614 * 2621444 ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(0 : ℕ), rfl, fold_lt_one, far_old_fold_fails⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarFoldJ
