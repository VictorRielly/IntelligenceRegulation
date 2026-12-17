/-
Profile J v2 (D109), D105's own-query route (3), step (c): **the fixed part with the later windows' per-block salted
extraction side events charged** (approved by the coordinator as missing accounting, not a parameter change),
**and the stage openings' salted extraction terms counted per row count**.

At S each of the 26 later rungs carries the side event `CenSrcSJ.XwLS` (W2's, W3's, BASE's data and BASE's mask salted
extraction failures), bounded by `CenSrcSJ.xwLS_bound`: `4·(collBound T + (2T² + 2T)/|Dig|)` at the rung's query bound
`T`. v1 never charged it (its `W2Good` was `True`); `FixNXS2.fixNX2_eq` does not contain it.

The stage openings' extraction at S (`OpnXS.XOpS`, `OpnXS.xOpS_u126`) is one salted event per opening row count: IN-C
has four (`A`, `H`, `M`, the input endpoint) where v1 charged two, OUT-C three (`A`, `H`, `M`) where v1 charged one.
Each extra term is `u126 q 2`, `8` units per query of its stage prover: `16·(qRIS + 1)` for IN-C and `16·(qROS + 1)`
for OUT-C in the fixed part, `2·16` units per adversary query.

* **`xw_units`**: for `qa < 2^100` and `T ≤ qa + 2^63` (the rung's verifier side within `2^63`, as `QRangeJ`), the
  bound is at most `16·qa·2^-128 + 16·2^-128` (below `2^64` total queries: `collBound ≤ 1`, the quadratic term `≤ 3`
  units; above: `T ≤ 2·qa`, each term at most `qa`, resp. `3·qa` units);
* **`xwLS_units`**: the same for the event `XwLS` itself (through `xwLS_bound`);
* **`xw26_units`**: the 26 rungs together: `416·qa·2^-128 + 416·2^-128`;
* **`fixNX3_eq`**: `FixNXS2`'s fixed part plus `26·16` and the extraction terms (`IN-C 14,696·(40 + 16)`, `OUT-C
  (32 + 16)·1,353,578`): `7,481,173,630` units of `2^-128` (`+21,892,800` against `FixNXS2`); **`fixNX3_le`**: within
  `2^33` (about `2^-95.20`); `fixNX3_room`: `1,108,760,962` units remain; **`fixNX3_perQ`**: the own-query route's
  per-query part (`OpenCSJ.ocs_q_own`, `52,346,368`) plus `416 + 32` is `52,346,816 ≤ 2^28`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `qa = 2^70` (above `2^64`) and `T = qa + 2^63` (the `T > 2^64`
branch) the unit bound holds and evaluates strictly below `1`; failure fixture `fixNX3_fail`: one unit more than the
room does not fit `2^33`, so the room is exact.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FixNXS2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QUnitsJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS3

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpenCSJ (ocsBase)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ collJ_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ (digDiv_le_units sq_le_units_q100)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ (coll_le_q100)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (XwLS xwLS_bound)
open scoped ENNReal

/-! ## 1. One rung's side event in units -/

/-- **One rung's side-event bound in units of `2^-128`**: `16·qa + 16`, for `qa < 2^100` and `T ≤ qa + 2^63`. -/
theorem xw_units (qa T : ℕ) (hqa : qa < 2 ^ 100) (hT : T ≤ qa + 2 ^ 63) :
    4 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig)
      ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ := by
  rcases le_or_gt T (2 ^ 64) with hle | hgt
  · have h1 : collBound T Dig ≤ ((1 : ℕ) : ℝ≥0∞) * uJ := collJ_le hle
    have hTT : T * T ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul hle hle
    have h2 : ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig ≤ ((3 : ℕ) : ℝ≥0∞) * uJ :=
      digDiv_le_units (by nlinarith)
    calc 4 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig)
        ≤ 4 * (((1 : ℕ) : ℝ≥0∞) * uJ + ((3 : ℕ) : ℝ≥0∞) * uJ) := by gcongr
      _ = ((16 : ℕ) : ℝ≥0∞) * uJ := by push_cast; ring
      _ ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ := le_add_self
  · have h2q : T ≤ 2 * qa := by omega
    have h1 : collBound T Dig ≤ (qa : ℝ≥0∞) * uJ := coll_le_q100 h2q hqa
    have hTT : T * T ≤ qa * 2 ^ 128 := sq_le_units_q100 h2q hqa
    have h4 : 4 * qa ≤ qa * 2 ^ 128 := by
      rw [Nat.mul_comm 4 qa]
      exact Nat.mul_le_mul_left qa (by norm_num)
    have h2 : ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig ≤ ((3 * qa : ℕ) : ℝ≥0∞) * uJ :=
      digDiv_le_units (by nlinarith)
    calc 4 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig)
        ≤ 4 * ((qa : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ) := by gcongr
      _ = ((16 * qa : ℕ) : ℝ≥0∞) * uJ := by push_cast; ring
      _ ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ := le_self_add

/-- **The side event `XwLS` in units**: `16·qa + 16` units of `2^-128` (`xwLS_bound`, then `xw_units`). -/
theorem xwLS_units (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {α β : Type} (s2 s3 sB : Shp)
    (h2 : 32 + 8 * s2.lanes ≤ L) (h3 : 32 + 8 * s3.lanes ≤ L) (hB : 32 + 8 * sB.lanes ≤ L)
    (hM : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L) (A : OC (QB L) Dig α) (rW r3f rBf rMf : α → Dig)
    (V : α → OC (QB L) Dig β) (qa T : ℕ) (hCm : (A.bind V).Bounded T) (hqa : qa < 2 ^ 100)
    (hT : T ≤ qa + 2 ^ 63) :
    prH (XwLS tags L h64 s2 s3 sB h2 h3 hB hM A rW r3f rBf rMf V)
      ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ :=
  (xwLS_bound tags L h64 s2 s3 sB h2 h3 hB hM A rW r3f rBf rMf V T hCm).trans (xw_units qa T hqa hT)

/-- **The 26 rungs together**: `416·qa + 416` units of `2^-128`. -/
theorem xw26_units (qa : ℕ) (P : ℕ → ℝ≥0∞)
    (hP : ∀ k < 26, P k ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ) :
    ∑ k ∈ Finset.range 26, P k ≤ ((416 * qa : ℕ) : ℝ≥0∞) * uJ + ((416 : ℕ) : ℝ≥0∞) * uJ := by
  calc ∑ k ∈ Finset.range 26, P k
      ≤ ∑ _k ∈ Finset.range 26, (((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ) :=
        Finset.sum_le_sum fun k hk => hP k (Finset.mem_range.mp hk)
    _ = ((416 * qa : ℕ) : ℝ≥0∞) * uJ + ((416 : ℕ) : ℝ≥0∞) * uJ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ## 2. The fixed part and the per-query part -/

/-- **The fixed part with the 26 rungs' side events.** -/
theorem fixNX3_eq : ocsBase + 2 * 12845060 + (14695 + 1) * (40 + 16) + (32 + 16) * (1353577 + 1) + (2 + 56) * 4456452 + 26 * 16
    = 7481173630 := by
  unfold ocsBase; norm_num

/-- **Within `2^33` units** (about `2^-95.20`). -/
theorem fixNX3_le : ocsBase + 2 * 12845060 + (14695 + 1) * (40 + 16) + (32 + 16) * (1353577 + 1) + (2 + 56) * 4456452 + 26 * 16
    ≤ 2 ^ 33 := by
  unfold ocsBase; norm_num

theorem fixNX3_room : 2 ^ 33 - (ocsBase + 2 * 12845060 + (14695 + 1) * (40 + 16) + (32 + 16) * (1353577 + 1)
    + (2 + 56) * 4456452 + 26 * 16) = 1108760962 := by
  unfold ocsBase; norm_num

/-- The increase against `FixNXS2.fixNX2_eq` is the 26 rungs' `416` units. -/
theorem fixNX3_delta : 7481173630 = 7459280830 + 26 * 16 + 16 * (14695 + 1) + 16 * (1353577 + 1) := by norm_num

/-- **The per-query part**: `OpenCSJ.ocs_q_own`'s `52,346,368` plus the rungs' `416` is within `2^28` (`2^-100`). -/
theorem fixNX3_perQ : 52346368 + 26 * 16 + 2 * 16 = 52346816 ∧ 52346816 ≤ 2 ^ 28 := by norm_num

/-- **Failure fixture**: one unit more than the room is over `2^33`. -/
theorem fixNX3_fail : ¬ (ocsBase + 2 * 12845060 + (14695 + 1) * (40 + 16) + (32 + 16) * (1353577 + 1) + (2 + 56) * 4456452
    + 26 * 16 + (1108760962 + 1) ≤ 2 ^ 33) := by
  unfold ocsBase; norm_num

/-! ## 3. Non-vacuity -/

/-- `n` units of `2^-128` are below `1` when `n < 2^128`. -/
theorem units_lt_one (n : ℕ) (h : n < 2 ^ 128) : (n : ℝ≥0∞) * uJ < 1 := by
  have hu : uJ = ((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold uJ
    rw [← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hu, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
    one_mul]
  exact_mod_cast h

/-- The fixture: `qa = 2^70`. -/
def fxQa : ℕ := 2 ^ 70

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises qa := qa = fxQa
  honestAccepts qa := qa < 2 ^ 100 ∧ 2 ^ 64 < qa + 2 ^ 63
    ∧ 4 * (collBound (qa + 2 ^ 63) Dig
        + ((2 * (qa + 2 ^ 63) * (qa + 2 ^ 63) + (1 + 1) * (qa + 2 ^ 63) : ℕ) : ℝ≥0∞) / Fintype.card Dig)
      ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ
    ∧ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ < 1
    ∧ ¬ (ocsBase + 2 * 12845060 + (14695 + 1) * (40 + 16) + (32 + 16) * (1353577 + 1) + (2 + 56) * 4456452
      + 26 * 16 + (1108760962 + 1) ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxQa, rfl, by unfold fxQa; norm_num, by unfold fxQa; norm_num,
    xw_units fxQa (fxQa + 2 ^ 63) (by unfold fxQa; norm_num) le_rfl,
    by
      rw [← add_mul, ← Nat.cast_add]
      exact units_lt_one _ (by unfold fxQa; norm_num),
    fixNX3_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS3
