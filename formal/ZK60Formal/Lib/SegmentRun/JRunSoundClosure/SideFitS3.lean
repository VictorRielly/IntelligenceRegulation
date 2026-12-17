/-
Profile J v2 (D109), the reduction lane: **the S bundle's side terms checked against `FixNXS3.fixNX3_le`** (the
side allowance `hSide` at S: `SWXw.hSide_S_SG`'s `εI + εO + blocks·(εF + εL) ≤ sideN·uJ + εS`).

The side events at S and their units of `2^-128` (per adversary query `qa`, fixed):

* `εI` (IN-C's opening, `OpnInBS.epsInS`: four salted extraction terms `u126 (qa + qRIS) 2` and three kinds
  `bndB K qa qRIS 2`): `qa·(4,456,492 + 16)` and `12,845,060 + 2·4,456,452 + (qRIS + 1)·56`, `qRIS = 14,695`;
* `εO` (OUT-C's opening: three salted extraction terms `u126 (qa + qROS) 2` and three kinds `bndB K qa qROS 56`):
  `qa·(4,456,484 + 16)` and `12,845,060 + 56·4,456,452 + (qROS + 1)·48`, `qROS = 1,353,577`;
* `εL` per block (`CenSrcSJ.xwLS_bound` through `FixNXS3.xwLS_units`): `16·qa + 16`;
* `εF` per block (the first rung's side event `EvFirstAHS`, `≤ 2·(collBound T + (2T² + 2T)/|Dig|)`): **`evF_units`**
  `8·qa + 8` (half of `FixNXS3.xw_units`). `FixNXS3.fixNX3_eq` does not list it.

* **`sideS3_fixed`**: the fixed parts sum to `sideN + 297,543,202` (`349,959,472` of them are `fixNX3_eq`'s terms
  beyond `ocsBase`, `26·8 = 208` are the first rungs');
* **`sideS3_perQ`**: the per-query parts sum to `sQ3 = 8,913,632`;
* so `hSide`'s `hc` holds at `εS := (sQ3·qa + sF3)·uJ` with `sF3 = 297,543,202` (given the per-term unit bounds), and
  `FinalCSJ3.badSU_leS`'s constant at that allowance is **`fixS3_final`**: per query `43,433,392 + 8,913,632 =
  52,347,024 ≤ 2^28`, fixed `totCB 3909225842 + 129,218,400 + 297,543,202 = 7,461,525,368 ≤ 2^33` (about
  `2^-95.20`); **`fixS3_vs_fixNX3`**: that is `fixNX3_eq`'s `7,481,173,630` less the joint tower's `19,648,470` (inside
  `sideN`, no side event at S's `XwS`) plus the first rungs' `208`. No constant moves beyond `2^33`; not FOR VICTOR.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the first rung's unit bound holds at `qa = 2^70`, `T = qa + 2^63` (the
`T > 2^64` branch) and the per-query units fit `2^28`; failure fixture `fixS3_fail`: an allowance larger by the room
(`2^33 − 7,461,525,368`) plus one is over `2^33`, so the comparison is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FixNXS3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SideFitS3

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpenCSJ (ocsBase)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB totCB_NC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS3 (xw_units)
open scoped ENNReal

/-! ## 1. The first rung's side event in units -/

/-- **The first rung's side-event bound in units**: `2·(collBound T + (2T² + 2T)/|Dig|) ≤ (8·qa + 8)·2^-128` for
`qa < 2^100`, `T ≤ qa + 2^63` (half of `FixNXS3.xw_units`). -/
theorem evF_units (qa T : ℕ) (hqa : qa < 2 ^ 100) (hT : T ≤ qa + 2 ^ 63) :
    2 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig)
      ≤ ((8 * qa : ℕ) : ℝ≥0∞) * uJ + ((8 : ℕ) : ℝ≥0∞) * uJ := by
  have h := xw_units qa T hqa hT
  set X := collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig
  have h2 : (2 * X) * (2 : ℝ≥0∞) ≤ (((8 * qa : ℕ) : ℝ≥0∞) * uJ + ((8 : ℕ) : ℝ≥0∞) * uJ) * 2 := by
    calc (2 * X) * (2 : ℝ≥0∞) = 4 * X := by rw [mul_comm, ← mul_assoc]; norm_num
      _ ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ := h
      _ = (((8 * qa : ℕ) : ℝ≥0∞) * uJ + ((8 : ℕ) : ℝ≥0∞) * uJ) * 2 := by push_cast; ring
  exact (ENNReal.mul_le_mul_iff_left (by norm_num) (by norm_num)).mp h2

/-! ## 2. The side terms against the fixed part -/

/-- The allowance's per-query units at S. -/
def sQ3 : ℕ := 8913632

/-- The allowance's fixed units at S. -/
def sF3 : ℕ := 297543202

/-- **The fixed parts**: IN-C's, OUT-C's, the 26 later rungs' and the 26 first rungs' sum to `sideN + sF3`. -/
theorem sideS3_fixed :
    (12845060 + 2 * 4456452 + (14695 + 1) * 56) + (12845060 + 56 * 4456452 + (1353577 + 1) * 48)
      + 26 * 16 + 26 * 8 = sideN + sF3 := by
  unfold sideN sF3; norm_num

/-- The same parts without the first rungs are exactly `fixNX3_eq`'s terms beyond `ocsBase`. -/
theorem sideS3_fixNX3 :
    (12845060 + 2 * 4456452 + (14695 + 1) * 56) + (12845060 + 56 * 4456452 + (1353577 + 1) * 48) + 26 * 16
      = 7481173630 - ocsBase := by
  unfold ocsBase; norm_num

/-- **The per-query parts** sum to `sQ3`. -/
theorem sideS3_perQ : (4456492 + 16) + (4456484 + 16) + 26 * 16 + 26 * 8 = sQ3 := by
  unfold sQ3; norm_num

/-- **The constant at the allowance `(sQ3·qa + sF3)·2^-128`**: per query `52,347,024 ≤ 2^28`, fixed
`7,461,525,368 ≤ 2^33`. -/
theorem fixS3_final :
    43433392 + sQ3 = 52347024 ∧ 52347024 ≤ 2 ^ 28
      ∧ totCB 3909225842 + 129218400 + sF3 = 7461525368 ∧ 7461525368 ≤ 2 ^ 33 := by
  rw [totCB_NC]; unfold sQ3 sF3; norm_num

/-- **Against `fixNX3_eq`**: the fixed part is `7,481,173,630 − 19,648,470 + 208`. -/
theorem fixS3_vs_fixNX3 : 7461525368 = 7481173630 - 19648470 + 26 * 8 := by norm_num

/-- **Failure fixture**: an allowance larger by the room plus one is over `2^33`. -/
theorem fixS3_fail : ¬ (totCB 3909225842 + 129218400 + sF3 + (2 ^ 33 - 7461525368 + 1) ≤ 2 ^ 33) := by
  rw [totCB_NC]; unfold sF3; norm_num

/-! ## 3. Non-vacuity -/

/-- Premises (failure control): an allowance over the room does not fit. Honest: the first rung's unit bound at
`qa = 2^70`, `T = qa + 2^63` (above `2^64`), and the per-query units within `2^28`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (totCB 3909225842 + 129218400 + sF3 + (2 ^ 33 - 7461525368 + 1) ≤ 2 ^ 33)
  honestAccepts _ :=
    2 * (collBound (2 ^ 70 + 2 ^ 63) Dig
        + ((2 * (2 ^ 70 + 2 ^ 63) * (2 ^ 70 + 2 ^ 63) + (1 + 1) * (2 ^ 70 + 2 ^ 63) : ℕ) : ℝ≥0∞) / Fintype.card Dig)
      ≤ ((8 * 2 ^ 70 : ℕ) : ℝ≥0∞) * uJ + ((8 : ℕ) : ℝ≥0∞) * uJ
    ∧ 43433392 + sQ3 ≤ 2 ^ 28

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fixS3_fail, evF_units (2 ^ 70) (2 ^ 70 + 2 ^ 63) (by norm_num) le_rfl, by unfold sQ3; norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SideFitS3
