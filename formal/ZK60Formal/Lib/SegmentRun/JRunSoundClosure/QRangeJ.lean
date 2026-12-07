/-
Profile J (`w16b6j-dev-v1`) run soundness, the query range: **the `2^64` limit on the adversary's queries is an
artifact of the constant evaluation, not of the run soundness bound.**

`FinJ4F.jrun_JH4F_d105` and `Stages.KnowJF` ask `hq64 : qa + bV + nV + 1 ≤ 2^64` (`qa` the adversary's hash
queries, `bV` the verifier's, `nV` the chain replay's). The premise has exactly two consumers, both arithmetic:
`FinJ4F.rhsJ_CBSegL_le` (the two collision terms `collBound n`, `collBound (n + 1)` charged at `2^-128` each) and
the guess term `T (T + 1) / |Dig|` (`FirstCtOrd.guessJ_prob_le`, charged at `2^-128`). The D63 statement
`KnowledgeSound` quantifies over every `q`, and `εsTarget q` (or D105's `q·2^-100 + 2^-95`) is below `1` up to
`q < 2^100`, so an adversary with `2^64 ≤ q < 2^100` queries was not covered.

Here the same right-hand side is bounded for every `qa < 2^100`, with only the verifier's own size bounded
(`bV + nV + 1 ≤ 2^63`):

* `digDiv_le_units`: `m / |Dig| ≤ k · 2^-128` when `m ≤ k · 2^128`;
* `sq_le_units_q100`: `a·a ≤ qa · 2^128` for `a ≤ 2·qa`, `qa < 2^100`;
* **`rhsJ_CBSegL_le_q100`**: `FinJ4F.rhsJ_CBSegL_le`'s left-hand side, with the guess term in its proved form
  `εXg ≤ T (T + 1) / |Dig|` (`T = qa + bV + nV`), is at most `qa · 2^-100 + 2^-95` for every `qa < 2^100`.
  Below `2^64` total queries it is `rhsJ_CBSegL_le`; above, the three quadratic terms are each at most
  `qa · 2^-128` (since `T + 1 ≤ 2 qa` and `4 qa ≤ 2^128`), absorbed by the per-query slack
  `2^28 - 41545240` units, and the constant stays `6281884124 · 2^-128 ≤ 2^-95`.

Consequence for the reduction lane: the statement's `q` range does not have to change; a run theorem whose
`hq64` is replaced by `qa < 2^100` and `bV + nV + 1 ≤ 2^63` follows by replacing the final arithmetic step of
`jrun_JH4F_d105` / `KnowJF` with `rhsJ_CBSegL_le_q100` (the per-window analysis never reads `hq64`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `qa = 2^70` (beyond the old `2^64` limit, `fx_old_fails`) the
premises are met with the replay budget, the side budget and the guess term at their caps, and the evaluated bound
`2^70 · 2^-100 + 2^-95` is strictly below `1`. Failure fixture `fx_q100_tight`: at `qa = 2^100` the bound is at
least `1`, so `qa < 2^100` is the honest range of the statement.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4F
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ

open scoped ENNReal
open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB εJ budN sideN budJ_eq u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F (sumSg_εJ_cR_le rhsJ_CBSegL_le)

/-! ## 1. Units of `2^-128` -/

/-- `|Dig| = 2^256`. -/
private theorem card_dig_256 : Fintype.card Dig = 2 ^ 256 := by
  rw [card_dig]
  simp

/-- **A fraction over `|Dig|` in units of `2^-128`**: `m / |Dig| ≤ k · 2^-128` when `m ≤ k · 2^128`. -/
theorem digDiv_le_units {m k : ℕ} (h : m ≤ k * 2 ^ 128) :
    (m : ℝ≥0∞) / Fintype.card Dig ≤ (k : ℝ≥0∞) * uJ := by
  rw [card_dig_256]
  unfold uJ
  rw [inv_two_pow_eq, Nat.cast_one, ← mul_div_assoc, mul_one]
  refine natCast_div_le_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) ?_
  calc m * 2 ^ 128 ≤ k * 2 ^ 128 * 2 ^ 128 := Nat.mul_le_mul_right _ h
    _ = k * 2 ^ 256 := by rw [mul_assoc, ← pow_add]

/-- **A square below `qa · 2^128`**: `a·a ≤ qa · 2^128` for `a ≤ 2·qa` and `qa < 2^100`. -/
theorem sq_le_units_q100 {a qa : ℕ} (ha : a ≤ 2 * qa) (hqa : qa < 2 ^ 100) : a * a ≤ qa * 2 ^ 128 := by
  have h4 : 4 * qa ≤ 2 ^ 128 :=
    (Nat.mul_le_mul_left 4 hqa.le).trans (by norm_num)
  calc a * a ≤ (2 * qa) * (2 * qa) := Nat.mul_le_mul ha ha
    _ = qa * (4 * qa) := by ring
    _ ≤ qa * 2 ^ 128 := Nat.mul_le_mul_left qa h4

/-! ## 2. The right-hand side for every `qa < 2^100` -/

/-- **`jrun_JH4F`'s right-hand side at J for every `qa < 2^100`** (the `2^64` limit removed): with the verifier's own
queries `bV + nV + 1 ≤ 2^63`, the replay budget `Bv`, the side events `Sx` and the guess term in its proved form
`εXg ≤ T (T + 1) / |Dig|` (`T = qa + bV + nV`, `FirstCtOrd.guessJ_prob_le`), the total is at most
`qa · 2^-100 + 2^-95`. -/
theorem rhsJ_CBSegL_le_q100 {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT)
    (qa bV nV : ℕ) (hqa : qa < 2 ^ 100) (hV : bV + nV + 1 ≤ 2 ^ 63) (Bv : ℝ≥0∞)
    (hBv : Bv ≤ ∑ w, (budN w : ℝ≥0∞) * uJ) (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ)
    (εXg : ℝ≥0∞)
    (hXg : εXg ≤ (((qa + bV + nV) * (qa + bV + nV + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig) :
    let εmax := max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
    (qa : ℝ≥0∞) * εmax + ((56 : ℕ) : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + Sx + εXg
      ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  intro εmax
  by_cases hsmall : qa + bV + nV + 1 ≤ 2 ^ 64
  · -- below `2^64` total queries: the existing evaluation, with the guess term at `2^-128`
    have hXgU : εXg ≤ uJ := by
      have hT : qa + bV + nV ≤ 2 ^ 64 := by omega
      refine hXg.trans ((digDiv_le_units (k := 1) ?_).trans (le_of_eq (by rw [Nat.cast_one, one_mul])))
      calc (qa + bV + nV) * (qa + bV + nV + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul hT hsmall
        _ = 1 * 2 ^ 128 := by norm_num
    exact rhsJ_CBSegL_le cR cT hRT qa bV nV hsmall Bv hBv Sx hSx εXg hXgU
  · -- above: every quadratic term is at most `qa · 2^-128`
    have h64 : (2 : ℕ) ^ 64 = 2 ^ 63 + 2 ^ 63 := by norm_num
    have hT2 : qa + bV + nV + 1 ≤ 2 * qa := by omega
    have hemax : εmax ≤ ((41545237 : ℕ) : ℝ≥0∞) * uJ := by
      refine max_le (sumSg_εJ_cR_le cR cT hRT) ?_
      have h1 : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ = ((2359298 : ℕ) : ℝ≥0∞) * uJ := by
        simp only [capB]; norm_num; rw [← add_mul]; norm_cast
      rw [h1]
      exact mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ
    rw [budJ_eq] at hBv
    have hc1 : collBound (qa + bV + nV) Dig ≤ (qa : ℝ≥0∞) * uJ := by
      unfold collBound
      refine digDiv_le_units ?_
      refine (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (le_refl _) (Nat.sub_le _ 1)).trans ?_)
      exact sq_le_units_q100 (by omega) hqa
    have hc2 : collBound (qa + bV + nV + 1) Dig ≤ (qa : ℝ≥0∞) * uJ := by
      unfold collBound
      refine digDiv_le_units ?_
      refine (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (le_refl _) (Nat.sub_le _ 1)).trans ?_)
      exact sq_le_units_q100 hT2 hqa
    have hXg' : εXg ≤ (qa : ℝ≥0∞) * uJ := by
      refine hXg.trans (digDiv_le_units ?_)
      exact (Nat.mul_le_mul (Nat.le_succ _) (le_refl _)).trans (sq_le_units_q100 hT2 hqa)
    calc (qa : ℝ≥0∞) * εmax + ((56 : ℕ) : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
          + collBound (qa + bV + nV + 1) Dig + Sx + εXg
        ≤ (qa : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ) + ((56 : ℕ) : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ)
            + ((3902934374 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + (sideN : ℝ≥0∞) * uJ
            + (qa : ℝ≥0∞) * uJ :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_right hemax _) (mul_le_mul_right hemax _)) hBv) hc1) hc2) hSx) hXg'
      _ = ((qa * 41545240 + (56 * 41545237 + 3902934374 + sideN) : ℕ) : ℝ≥0∞) * uJ := by
          push_cast
          ring
      _ ≤ ((qa * 2 ^ 28 + 2 ^ 33 : ℕ) : ℝ≥0∞) * uJ := by
          refine mul_le_mul_left (Nat.cast_le.mpr ?_) uJ
          simp only [sideN]
          omega
      _ = (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
          rw [Nat.cast_add, add_mul, Nat.cast_mul, mul_assoc, u28, u33]

/-! ## Non-vacuity -/

/-- The query count beyond the old limit used by the fixtures. -/
def fxQa : ℕ := 2 ^ 70

/-- **The old premise fails at the fixture** (`2^70 + 0 + 0 + 1 > 2^64`): the new range is load-bearing. -/
theorem fx_old_fails : ¬ (fxQa + 0 + 0 + 1 ≤ 2 ^ 64) := by
  unfold fxQa
  norm_num

/-- **The evaluated bound at the fixture is strictly below `1`**: `2^70 · 2^-100 + 2^-95 < 1`. -/
theorem fx_bound_lt_one : (fxQa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1 := by
  have h1 : (fxQa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 = (2⁻¹ : ℝ≥0∞) ^ 30 := by
    unfold fxQa
    rw [show (100 : ℕ) = 70 + 30 from rfl, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  rw [h1, inv_two_pow_eq, inv_two_pow_eq]
  have ha : ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 30 : ℕ) : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) ^ 2 := by
    rw [inv_two_pow_eq]
    exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)
  have hb : ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 95 : ℕ) : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) ^ 2 := by
    rw [inv_two_pow_eq]
    exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)
  have hq : (2⁻¹ : ℝ≥0∞) ^ 2 + (2⁻¹ : ℝ≥0∞) ^ 2 = 2⁻¹ := by
    rw [← two_mul, pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact lt_of_le_of_lt ((add_le_add ha hb).trans (le_of_eq hq)) (ENNReal.inv_lt_one.mpr (by norm_num))

/-- **Failure fixture**: at `qa = 2^100` the bound is at least `1`, so `qa < 2^100` is the statement's honest range
(the bound says nothing beyond it). -/
theorem fx_q100_tight : 1 ≤ ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  refine le_trans (le_of_eq ?_) le_self_add
  rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

/-- The component's non-vacuity: at `qa = 2^70` (beyond the old limit) with `bV = nV = 0`, the premises of
`rhsJ_CBSegL_le_q100` are met (`2^70 < 2^100`, `0 + 0 + 1 ≤ 2^63`, the budgets at their caps), the old premise
fails, and the bound it gives is strictly below `1`; at `qa = 2^100` the bound is at least `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises qa := qa = fxQa
  honestAccepts qa :=
    qa < 2 ^ 100 ∧ 0 + 0 + 1 ≤ 2 ^ 63 ∧ ¬ (qa + 0 + 0 + 1 ≤ 2 ^ 64)
      ∧ (∀ {ι : Type} [DecidableEq ι] (cR cT : ι), cR ≠ cT →
        let εmax := max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
        (qa : ℝ≥0∞) * εmax + ((56 : ℕ) : ℝ≥0∞) * εmax + ∑ w, (budN w : ℝ≥0∞) * uJ + collBound (qa + 0 + 0) Dig
            + collBound (qa + 0 + 0 + 1) Dig + (sideN : ℝ≥0∞) * uJ
            + (((qa + 0 + 0) * (qa + 0 + 0 + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig
          ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95)
      ∧ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1
      ∧ 1 ≤ ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  have hq : fxQa < 2 ^ 100 := by unfold fxQa; norm_num
  refine ⟨fxQa, rfl, hq, by norm_num, fx_old_fails, ?_, fx_bound_lt_one, fx_q100_tight⟩
  intro ι _ cR cT hRT
  exact rhsJ_CBSegL_le_q100 cR cT hRT fxQa 0 0 hq (by norm_num) _ le_rfl _ le_rfl _ le_rfl

end ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ
