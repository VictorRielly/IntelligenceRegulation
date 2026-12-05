/-
J100, piece 2: **a K4 challenge read from two squeezes, and its bias** (the derivation of the 100-bit variant's LogUp
and tower challenges).

The installed code reads one `challenge_fp2` from ONE squeeze: the digest's two 128-bit halves, each reduced mod `p`
(`fp2Chal`, `FSChallenge.lean`), with bias `(1 + p/2^128)²` (`prob_fp2_vec_le`, `FSWideRbr.lean`). The 100-bit variant
reads one challenge of a field `E` with `p⁴` elements from TWO consecutive squeezes: squeeze `2i` gives the coordinate
pair `v₀`, squeeze `2i + 1` gives `v₁`, and the challenge is `e4 (v₀, v₁)` for a coordinate equivalence
`e4 : (Fin 2 → ZMod p × ZMod p) ≃ E` (for `Fp4.K4`, `Fp4.e4`: `(v₀.1 + U v₀.2) + V (v₁.1 + U v₁.2)`).

* `pairOf` (one squeeze's coordinate pair), `chal4` (one challenge from two squeezes), **`chal4_prob_le`**: for every
  event, `Pr_b[Ev (chal4 b)] ≤ Pr_{y uniform in E}[Ev y]·(1 + p/2^128)⁴`;
* `chal4Rows` (one challenge per index `i : κ`, `κ ≃ Fin w`, from the squeezes `2·eR i` and `2·eR i + 1`;
  `chal4Rows_apply`), **`chal4Rows_prob_le`**: bias `(1 + p/2^128)^(4w)`;
* `fp2Bias_four_le`, `chal4_K4_prob_le`: at `Fp4.K4`, `Pr[Ev (chal4 b)] ≤ Pr_{K4}[Ev]·3/2`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `Fp4.K4` and the all-zero squeezes the challenge is `0` (the event
`chal4 b = 0` has a member, so positive probability), and the bound evaluates to `(1/p⁴)·(1 + p/2^128)⁴ < 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.J100.Fp4
import ZK60Formal.B6bFirstFS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.J100.Chal4

open ZK60.Sound
open ZK60.B6b (fp2Bias bias_pow_le_three_halves)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The derivations and their bias -/

section Gen

variable {E : Type} [Fintype E] [Nonempty E]

/-- **One squeeze's coordinate pair**: the digest's halves mod `p` (the code's `challenge_fp2` coordinates). -/
def pairOf (p : ℕ) (d : Dg) : ZMod p × ZMod p := fp2Field p (2 ^ 128) (Equiv.refl _) d

/-- **One K4 challenge from two squeezes**: `e4` of the two coordinate pairs. -/
def chal4 (p : ℕ) (e4 : (Fin 2 → ZMod p × ZMod p) ≃ E) (b : Fin 2 → Dg) : E := e4 (fun j => pairOf p (b j))

/-- **The bias of a K4 challenge** is at most `(1 + p/2^128)⁴`. -/
theorem chal4_prob_le (p : ℕ) [NeZero p] (e4 : (Fin 2 → ZMod p × ZMod p) ≃ E) (Ev : E → Prop) :
    (PMF.uniformOfFintype (Fin 2 → Dg)).toOuterMeasure {b | Ev (chal4 p e4 b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * fp2Bias p ^ 4 := by
  have h := prob_fp2_vec_le (F := ZMod p × ZMod p) p (Equiv.refl _) 2 (fun c => Ev (e4 c))
  rw [prob_equiv_comp e4 Ev] at h
  exact h

/-- The squeezes of a vector of `w` K4 challenges, rearranged: challenge `i` takes squeezes `2i` and `2i + 1`. -/
def rowsEquiv (p : ℕ) {κ : Type} {w : ℕ} (e4 : (Fin 2 → ZMod p × ZMod p) ≃ E) (eR : κ ≃ Fin w) :
    (Fin (w * 2) → ZMod p × ZMod p) ≃ (κ → E) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.curry (Fin w) (Fin 2) (ZMod p × ZMod p)).trans
      ((Equiv.arrowCongr (Equiv.refl (Fin w)) e4).trans (Equiv.arrowCongr eR.symm (Equiv.refl E))))

/-- **A vector of K4 challenges** indexed by `κ` (in the order `eR`), two squeezes each. -/
def chal4Rows (p : ℕ) {κ : Type} {w : ℕ} (e4 : (Fin 2 → ZMod p × ZMod p) ≃ E) (eR : κ ≃ Fin w)
    (b : Fin (w * 2) → Dg) : κ → E :=
  rowsEquiv p e4 eR (fun j => pairOf p (b j))

omit [Fintype E] [Nonempty E] in
/-- Entry `i` of the vector is `chal4` of the squeezes `2·eR i` and `2·eR i + 1`. -/
theorem chal4Rows_apply (p : ℕ) {κ : Type} {w : ℕ} (e4 : (Fin 2 → ZMod p × ZMod p) ≃ E) (eR : κ ≃ Fin w)
    (b : Fin (w * 2) → Dg) (i : κ) :
    chal4Rows p e4 eR b i = chal4 p e4 (fun j => b (finProdFinEquiv (eR i, j))) := rfl

/-- **The bias of `w` K4 challenges** is at most `(1 + p/2^128)^(4w)`. -/
theorem chal4Rows_prob_le (p : ℕ) [NeZero p] {κ : Type} [Fintype κ] [DecidableEq κ] {w : ℕ}
    (e4 : (Fin 2 → ZMod p × ZMod p) ≃ E) (eR : κ ≃ Fin w) (Ev : (κ → E) → Prop) :
    (PMF.uniformOfFintype (Fin (w * 2) → Dg)).toOuterMeasure {b | Ev (chal4Rows p e4 eR b)}
      ≤ (PMF.uniformOfFintype (κ → E)).toOuterMeasure {y | Ev y} * fp2Bias p ^ (4 * w) := by
  have h := prob_fp2_vec_le (F := ZMod p × ZMod p) p (Equiv.refl _) (w * 2) (fun c => Ev (rowsEquiv p e4 eR c))
  rw [prob_equiv_comp (rowsEquiv p e4 eR) Ev, show 2 * (w * 2) = 4 * w by ring] at h
  exact h

end Gen

/-! ## 2. At `Fp4.K4` -/

section AtK4

open ZK60.Lib.SegmentRun.J100.Fp4

/-- Four challenges' worth of bias is at most `3/2`. -/
theorem fp2Bias_four_le : fp2Bias gP ^ 4 ≤ ((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) :=
  bias_pow_le_three_halves (by norm_num) (by norm_num)

/-- **At `K4`**: `Pr[Ev (chal4 b)] ≤ Pr_{K4}[Ev]·3/2`. -/
theorem chal4_K4_prob_le (Ev : K4 → Prop) :
    (PMF.uniformOfFintype (Fin 2 → Dg)).toOuterMeasure {b | Ev (chal4 gP e4 b)}
      ≤ (PMF.uniformOfFintype K4).toOuterMeasure {y | Ev y} * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) :=
  (chal4_prob_le gP e4 Ev).trans (mul_le_mul' le_rfl fp2Bias_four_le)

end AtK4

/-! ## 3. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.J100.Fp4

/-- The all-zero squeezes. -/
def zeroSq : Fin 2 → Dg := fun _ => (0, 0)

/-- **The event `chal4 b = 0` has a member**: the all-zero squeezes read as `0`. -/
theorem chal4_zero : chal4 gP e4 zeroSq = 0 := by
  have hp : (fun j => pairOf gP (zeroSq j)) = fun _ => ((0 : GF), (0 : GF)) := by
    funext j
    simp [pairOf, zeroSq, fp2Field, fp2Chal]
  rw [chal4, hp, e4_apply]
  simp [ZK60.Hiding.fp2]

/-- **The event has positive probability.** -/
theorem chal4_zero_pos :
    0 < (PMF.uniformOfFintype (Fin 2 → Dg)).toOuterMeasure {b | chal4 gP e4 b = 0} := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff]
  intro hd
  exact Set.disjoint_left.mp hd (PMF.mem_support_uniformOfFintype zeroSq) chal4_zero

/-- **The evaluated bound is below `1`**: `Pr_{K4}[y = 0]·(1 + p/2^128)⁴ = (1/p⁴)·(1 + p/2^128)⁴ < 1`. -/
theorem chal4_zero_bound_lt :
    (PMF.uniformOfFintype K4).toOuterMeasure {y | y = 0} * fp2Bias gP ^ 4 < 1 := by
  rw [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, card_K4,
    ← one_div]
  calc 1 / ((gP ^ 4 : ℕ) : ℝ≥0∞) * fp2Bias gP ^ 4
      ≤ ((1 : ℕ) : ℝ≥0∞) / ((gP ^ 4 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) := by
        rw [Nat.cast_one]
        exact mul_le_mul' le_rfl fp2Bias_four_le
    _ = ((1 * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 4 * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
    _ < 1 := by
        rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
        exact_mod_cast (show 1 * 3 < gP ^ 4 * 2 by norm_num)

/-- The component's non-vacuity (gate convention): at `Fp4.K4` and the all-zero squeezes, the challenge is `0`, the
event `chal4 b = 0` has positive probability, `chal4_prob_le` bounds it, and the bound evaluates below `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 2 → Dg
  premises b := b = zeroSq
  honestAccepts b := chal4 gP e4 b = 0
    ∧ 0 < (PMF.uniformOfFintype (Fin 2 → Dg)).toOuterMeasure {b | chal4 gP e4 b = 0}
    ∧ (PMF.uniformOfFintype (Fin 2 → Dg)).toOuterMeasure {b | chal4 gP e4 b = 0}
      ≤ (PMF.uniformOfFintype K4).toOuterMeasure {y | y = 0} * fp2Bias gP ^ 4
    ∧ (PMF.uniformOfFintype K4).toOuterMeasure {y | y = 0} * fp2Bias gP ^ 4 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroSq, rfl, chal4_zero, chal4_zero_pos, chal4_prob_le gP e4 (fun y => y = 0), chal4_zero_bound_lt⟩

end NonVac

end ZK60.Lib.SegmentRun.J100.Chal4
