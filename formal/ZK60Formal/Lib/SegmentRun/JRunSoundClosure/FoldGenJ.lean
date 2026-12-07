/-
Profile J (`w16b6j-dev-v1`): **the extraction term's fold, generic in the run's constant** (the J7 lane's generic-budget
chain, coordinator note on the J7 lane's finding 16), and the far case's proved weight.

* **`u126_units`**: `u126 q c = (q + 1)·(4·c)·2^-128`;
* **`foldGen`**: for ANY run term `εR q ≤ q·rQ·u + rC·u` and extraction term `εX q ≤ q·xQ·u + xC·u` (both for
  `q < 2^100`), `εR q + εX q ≤ q·2^-100 + 2^-95` as soon as `rQ + xQ ≤ 2^28` and `rC + xC ≤ 2^33`;
* **`foldGenX`**: the same with `εX` in the extraction term's three-part form `q·a·u + (q + 1)·b·u + k·q²/|Dig|`,
  margins `rQ + (a + b + k) ≤ 2^28`, `rC + b ≤ 2^33` (`JDeployedUX.εX_units_J`);
* **`jfxEpsFar_units`**: the far case `FarBndJ.jfxEpsFar q = (q + 1)·2,621,444·2^-128`, so it is a `b`-part
  `b_far = 2,621,444` (`a_far = 0`);
* **`margins_J16`**: at the J7 lane's corrected constant `rC = 7,034,763,766` (finding 16) and per-query
  `rQ = totQ + 4 = 43,425,172`, the far case leaves `b ≤ 1,555,170,826` total and `a + b + k ≤ 225,010,284`; with
  `b = b_far` the collision weight may be up to `k = 222,388,840` (`margins_J16_far`; one more fails,
  `margins_J16_over`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the margins hold at those numbers, and failure fixture: one more unit of
collision weight breaks the per-query margin.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarBndJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FoldXJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedUX
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FoldGenJ

open ZK60 ZK60.Exec ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldXJ (sqDig_le_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarBndJ (jfxEpsFar jfxEpsFar_eq)
open scoped ENNReal

/-- **`u126` in units of `2^-128`.** -/
theorem u126_units (q c : ℕ) : u126 q c = ((q + 1 : ℕ) : ℝ≥0∞) * ((4 * c : ℕ) : ℝ≥0∞) * uJ := by
  have h4 : (4 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 2 = 1 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hinv : ((2 ^ 126 : ℕ) : ℝ≥0∞)⁻¹ = (2⁻¹ : ℝ≥0∞) ^ 126 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  unfold u126 uJ
  rw [div_eq_mul_inv, hinv, show (128 : ℕ) = 2 + 126 from rfl, pow_add]
  calc (((q + 1) * c : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 126
      = (((q + 1) * c : ℕ) : ℝ≥0∞) * ((4 * (2⁻¹ : ℝ≥0∞) ^ 2) * (2⁻¹ : ℝ≥0∞) ^ 126) := by rw [h4, one_mul]
    _ = _ := by push_cast; ring

/-- **THE FOLD, GENERIC IN THE RUN'S CONSTANTS.** -/
theorem foldGen (εR εX : ℕ → ℝ≥0∞) (rQ rC xQ xC : ℕ)
    (hR : ∀ q, q < 2 ^ 100 → εR q ≤ (q : ℝ≥0∞) * (rQ : ℝ≥0∞) * uJ + (rC : ℝ≥0∞) * uJ)
    (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
    (hQ : rQ + xQ ≤ 2 ^ 28) (hC : rC + xC ≤ 2 ^ 33) (q : ℕ) (hq : q < 2 ^ 100) :
    εR q + εX q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  refine (add_le_add (hR q hq) (hX q hq)).trans ?_
  rw [← u28, ← u33]
  have hsum : (q : ℝ≥0∞) * (rQ : ℝ≥0∞) * uJ + (rC : ℝ≥0∞) * uJ + ((q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
      = (q : ℝ≥0∞) * (((rQ + xQ : ℕ) : ℝ≥0∞) * uJ) + ((rC + xC : ℕ) : ℝ≥0∞) * uJ := by
    push_cast
    ring
  rw [hsum]
  exact add_le_add (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr hQ) _) _)
    (mul_le_mul_left (Nat.cast_le.mpr hC) _)

/-- **The fold with the extraction term in its three-part form.** -/
theorem foldGenX (εR εX : ℕ → ℝ≥0∞) (rQ rC a b k : ℕ)
    (hR : ∀ q, q < 2 ^ 100 → εR q ≤ (q : ℝ≥0∞) * (rQ : ℝ≥0∞) * uJ + (rC : ℝ≥0∞) * uJ)
    (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (a : ℝ≥0∞) * uJ + ((q + 1 : ℕ) : ℝ≥0∞) * (b : ℝ≥0∞) * uJ
      + ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞))
    (hQ : rQ + (a + b + k) ≤ 2 ^ 28) (hC : rC + b ≤ 2 ^ 33) (q : ℕ) (hq : q < 2 ^ 100) :
    εR q + εX q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 :=
  foldGen εR εX rQ rC (a + b + k) b hR
    (ZK60.Lib.SegmentRun.JPrivacy.JDeployedUX.εX_units_J εX a b k hX) hQ hC q hq

/-- **The far case in units**: `jfxEpsFar q = (q + 1)·2,621,444·2^-128`. -/
theorem jfxEpsFar_units (q : ℕ) :
    jfxEpsFar q = ((q + 1 : ℕ) : ℝ≥0∞) * ((2621444 : ℕ) : ℝ≥0∞) * uJ := by
  rw [jfxEpsFar_eq, u126_units]

/-- **The margins at the J7 lane's corrected constant** (finding 16): `rC = 7,034,763,766`, `rQ = 43,425,172`. -/
theorem margins_J16 : 7034763766 + 1555170826 ≤ 2 ^ 33 ∧ 43425172 + 225010284 ≤ 2 ^ 28 := by norm_num

/-- **With the far case's weight** `b = 2,621,444`, `a = 0`: the collision weight may be up to `k = 222,388,840`. -/
theorem margins_J16_far : 43425172 + (0 + 2621444 + 222388840) ≤ 2 ^ 28 ∧ 7034763766 + 2621444 ≤ 2 ^ 33 := by
  norm_num

/-- **Failure fixture**: one more unit of collision weight breaks the per-query margin. -/
theorem margins_J16_over : ¬ (43425172 + (0 + 2621444 + 222388841) ≤ 2 ^ 28) := by norm_num

/-- The margins hold at the far case's numbers; failure fixture: one more unit of collision weight fails. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (43425172 + (0 + 2621444 + 222388841) ≤ 2 ^ 28)
  honestAccepts _ := 43425172 + (0 + 2621444 + 222388840) ≤ 2 ^ 28 ∧ 7034763766 + 2621444 ≤ 2 ^ 33

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), margins_J16_over, margins_J16_far⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FoldGenJ
