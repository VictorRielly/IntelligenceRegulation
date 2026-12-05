/-
D102 step 7, lane J7 closure, session 13 (Neon ruling 2026-12-05T05:16:00Z on the closure lane's FINDING 2, option
(iii)): **the installed-instance witness at the probabilistic core**, at J's installed `M` parameters, non-blocking
(option (i), a member of an installed block's bad event through an accepting execution, waits on Sol's J8
honest-acceptance theorem).

`M`'s proximity round on J (`maskEps`'s third term) opens `256` uniform columns of `2^12` and accepts when the
re-encoded word and the committed combination agree on every one of them; `M` decodes up to radius `1024`. This file
exhibits, at exactly those parameters, a FALSE pair (a word and a combination disagreeing on `1025 = 1024 + 1` columns,
one more than the radius) and computes the probability that the round accepts it:
* `jcWD` (the first `1025` columns), `jcWD_card`, `jcWw`/`jcWv` (the zero word and the indicator of `jcWD`),
  `jcW_dis` (they disagree exactly on `jcWD`);
* **`jcWit_exact`**: over `256` uniform indices in `Fin (2^12)` the round accepts the false pair with probability
  EXACTLY `((2^12 − (1024 + 1))/2^12)^256` (`SoundColumnTest.column_miss_prob`), which is literally `maskEps`'s
  proximity term;
* **`jcWit_le_mask`** (the term is attained: the witness's probability is at most `maskEps k S` for every `k`, `S`, so
  `maskEps` is not loose here), **`jcWit_lb`** (`≥ 2^-107`), **`jcWit_pos`** (`> 0`): the bad event of `M`'s core
  has positive probability at the installed parameters.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the sample `J ≡ 4095` misses `jcWD`, so the round ACCEPTS the
false pair on it, and the probability is positive; failure fixture `jcWit_fix_hit`: the sample `J ≡ 0` hits column `0`
of `jcWD`, so the round REJECTS on it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Budget97
import ZK60Formal.SoundColumnTest
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WitCore

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.Budget97 (jcMaskFar_nat)
open ZK60.Circuit (gP GF)
open scoped ENNReal
open Finset

/-! ## The false pair -/

/-- **The disagreement set**: the first `1025 = 1024 + 1` of `M`'s `2^12` columns. -/
def jcWD : Finset (Fin (2 ^ 12)) := univ.map (Fin.castLEEmb (by norm_num : 1025 ≤ 2 ^ 12))

theorem jcWD_card : jcWD.card = 1024 + 1 := by
  rw [jcWD, card_map, card_univ, Fintype.card_fin]

/-- The re-encoded word (zero). -/
def jcWw : Fin (2 ^ 12) → GF := fun _ => 0

/-- The committed combination: the indicator of `jcWD`. -/
noncomputable def jcWv : Fin (2 ^ 12) → GF := fun j => if j ∈ jcWD then 1 else 0

/-- **They disagree exactly on `jcWD`** (`1025` columns: one past `M`'s radius `1024`). -/
theorem jcW_dis : univ.filter (fun j => jcWw j ≠ jcWv j) = jcWD := by
  ext j
  by_cases h : j ∈ jcWD <;> simp [jcWw, jcWv, h]

/-! ## The exact law, and the term attained -/

/-- **The proximity round accepts the false pair with probability exactly `((2^12 − 1025)/2^12)^256`.** -/
theorem jcWit_exact :
    (PMF.uniformOfFintype (Fin 256 → Fin (2 ^ 12))).toOuterMeasure {J | ∀ k, jcWw (J k) = jcWv (J k)}
      = (((Fintype.card (Fin (2 ^ 12)) - (1024 + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ 12))) ^ 256 := by
  have hset : {J : Fin 256 → Fin (2 ^ 12) | ∀ k, jcWw (J k) = jcWv (J k)} = {J | ∀ k, J k ∉ jcWD} := by
    ext J
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun k => ?_
    by_cases h : J k ∈ jcWD <;> simp [jcWw, jcWv, h]
  rw [hset, column_miss_prob, jcWD_card]

/-- **The witness's probability is at most `maskEps k S`** for every `k`, `S` (it IS `maskEps`'s proximity term). -/
theorem jcWit_le_mask {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (k S : ℕ) :
    (PMF.uniformOfFintype (Fin 256 → Fin (2 ^ 12))).toOuterMeasure {J | ∀ k, jcWw (J k) = jcWv (J k)}
      ≤ maskEps (K := K) k S := by
  rw [jcWit_exact]
  unfold maskEps
  refine le_max_of_le_right (le_max_of_le_right ?_)
  rw [mul_one]
  exact le_max_left _ _

/-- **At least `2^-107`.** -/
theorem jcWit_lb :
    (2⁻¹ : ℝ≥0∞) ^ 107
      ≤ (PMF.uniformOfFintype (Fin 256 → Fin (2 ^ 12))).toOuterMeasure {J | ∀ k, jcWw (J k) = jcWv (J k)} := by
  rw [jcWit_exact, Fintype.card_fin, natCast_div_pow, inv_two_pow_eq]
  exact natCast_div_le_div (by positivity) (by positivity) jcMaskFar_nat

/-- **The bad event of `M`'s core has positive probability at the installed parameters.** -/
theorem jcWit_pos :
    0 < (PMF.uniformOfFintype (Fin 256 → Fin (2 ^ 12))).toOuterMeasure {J | ∀ k, jcWw (J k) = jcWv (J k)} :=
  lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _) jcWit_lb

/-! ## Non-vacuity -/

section NonVac

/-- Column `4095` is outside `jcWD`. -/
theorem jcWD_not_mem : (⟨4095, by norm_num⟩ : Fin (2 ^ 12)) ∉ jcWD := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h
  have hv := congrArg Fin.val ha
  have hlt := a.isLt
  simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hv
  omega

/-- **Failure fixture**: the sample `J ≡ 0` hits column `0` of `jcWD`, so the round rejects on it. -/
theorem jcWit_fix_hit : ¬ ∀ k : Fin 256, jcWw ((fun _ => (0 : Fin (2 ^ 12))) k) = jcWv ((fun _ => 0) k) := by
  intro h
  have h0 : (0 : Fin (2 ^ 12)) ∈ jcWD := Finset.mem_map.mpr ⟨0, mem_univ _, rfl⟩
  have := h 0
  simp [jcWw, jcWv, h0] at this

/-- The component's non-vacuity (gate convention): the sample `J ≡ 4095` misses `jcWD`, so the proximity round accepts
the false pair on it, the acceptance probability is positive, and the sample `J ≡ 0` is rejected. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 256 → Fin (2 ^ 12)
  premises J := ∀ k, J k ∉ jcWD
  honestAccepts J := (∀ k, jcWw (J k) = jcWv (J k))
    ∧ 0 < (PMF.uniformOfFintype (Fin 256 → Fin (2 ^ 12))).toOuterMeasure {J | ∀ k, jcWw (J k) = jcWv (J k)}
    ∧ ¬ ∀ k : Fin 256, jcWw ((fun _ => (0 : Fin (2 ^ 12))) k) = jcWv ((fun _ => 0) k)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => ⟨4095, by norm_num⟩, fun _ => jcWD_not_mem,
    ⟨fun _ => by
      show (0 : GF) = if (⟨4095, by norm_num⟩ : Fin (2 ^ 12)) ∈ jcWD then 1 else 0
      exact (ite_eq_right_iff.mpr fun h => absurd h jcWD_not_mem).symm, jcWit_pos, jcWit_fix_hit⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WitCore
