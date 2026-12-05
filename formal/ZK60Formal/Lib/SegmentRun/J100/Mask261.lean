/-
J100, piece 7: **`M` with `Q_M = 261` mask checks (`m2 = 66` index squeezes)**: the twin of `ExecOpeningFS.maskCSub`
with the proximity round's index count and query count as parameters (`θ` and `r` stay `Fp2` challenges, unchanged),
its round-by-round soundness on the code's chain, and the twin of `JBlockM.jMEps` with `Q` in place of `256`.

* `maskRoundsQ S m2` (`maskRounds` with `m2` squeezes in the proximity round; `maskRoundsQ_64`: at `64` it is
  `maskRounds`), `maskCSubQ` (`nQ` mask checks, `m2` squeezes, `nQ ≤ 4·m2`; error `Budget100.maskEpsQ k S nQ`),
  **`maskCSubQ_rbr`** (`ExecOpeningFS.rbrWide_toCode` on `mask_rbrWide_code` at `nQ`, `m2`); **`maskCSubQ_256`**: at
  `(m2, nQ) = (64, 256)` it IS the installed `maskCSub`;
* J100's instance: `maskCSub261` (`m2 = 66`, `nQ = 261`, `261 ≤ 264`), **`maskCSub261_rbr`**;
* **`maskEpsQ261_le_card`**: at any `K` with `|K| = p²` (J's installed `Fp2`), `maskEpsQ 34 23 261 ≤ 3004·2^-120
  ≤ 2^-108` (`2^-108.45`);
* `jMEpsQ` (`jMEps` with `Q·(12 + 2)` Merkle queries for `Q` columns of depth `12`), `jMEpsQ_256` (at `256` it is
  `jMEps`). The proof of `JBlockM.jM_bound` at `jMEpsQ 261` (the extraction at `261` columns) is not redone here.

No premise beyond `mask_rbrWide_code`'s (`ω` a primitive `512`-th root, `0 < k`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the evaluated error at J's parameters, `maskEpsQ 34 23 261 ≤ 2^-108`
over `Fp4.K2`; at `Q_M = 256` the mask term `78·maskEps 34 23` exceeds `2^-101` (`Budget100.m256_gt`, the failure
fixture: the count change is load-bearing); and `mask_rbrWide_code`'s own fixture at other `(m2, nQ) = (1, 4)`
(`Lib.MaskOpening`, `GF(16)`): the false claim exists (`gfMaskF_false`) and the evaluated FS bound is below `1`
(`mask_false_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.J100.Budget100
import ZK60Formal.Lib.MaskOpening
import ZK60Formal.JBlockM
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.J100.Mask261

open ZK60.Sound ZK60.Exec Code Prob
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.J100.Budget100 (maskEpsQ maskEpsQ_256 u120 frac_le_u120 small_le_u120 miss_le_u120
  u120_le_inv m256_gt)
open ZK60.B6b (fp2Bias bias_pow_le_three_halves)
open ZK60.Sound (natCast_div_mul_div natCast_div_pow)
open scoped ENNReal

/-! ## 1. `M`'s sub-protocol with `nQ` checks and `m2` index squeezes -/

section MChain

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)

/-- **`M`'s round schedule with `m2` index squeezes**: `θ` (one squeeze), `"mask-q"` then `2S + 2`, `"mask-prox"` then
`m2`. -/
def maskRoundsQ (S m2 : ℕ) : Rounds :=
  ⟨3, mW3 1 (2 * S + 2) m2, fun i => i != 0, fun i => if i = 1 then maskQLabel else maskProxLabel⟩

theorem maskRoundsQ_64 (S : ℕ) : maskRoundsQ S 64 = maskRounds S := rfl

/-- **`M` with `nQ` mask checks** as a sub-protocol of the code's chain (`maskCSub` with `(m2, nQ)` free). -/
noncomputable def maskCSubQ (eF : ZMod gP × ZMod gP ≃ K) (dom : Fin (2 ^ 12) ↪ K) (ω : K) {σ κ : Type} [Fintype σ]
    [Fintype κ] [DecidableEq κ] {k : ℕ} (S m2 nQ : ℕ) (hnQ : nQ ≤ m2 * 4) (a : ℕ)
    (dat : List (TItem × Dig) → MData K (Fin (2 ^ 12)) σ κ k 512) (eR : κ ≃ Fin (2 * S + 2))
    (rel : List (TItem × Dig) → Prop) : CSub Dig :=
  toCSub a (maskRoundsQ S m2) (maskEpsQ (K := K) k S nQ)
    (maskStCode gP eF dom ω 1024 1023 dat dg0 eR hnQ) id (decPoly U 1024) rel

omit [DecidableEq K] in
/-- **At `(m2, nQ) = (64, 256)` it is the installed `maskCSub`.** -/
theorem maskCSubQ_256 (eF : ZMod gP × ZMod gP ≃ K) (dom : Fin (2 ^ 12) ↪ K) (ω : K) {σ κ : Type} [Fintype σ]
    [Fintype κ] [DecidableEq κ] {k : ℕ} (S : ℕ) (a : ℕ) (dat : List (TItem × Dig) → MData K (Fin (2 ^ 12)) σ κ k 512)
    (eR : κ ≃ Fin (2 * S + 2)) (rel : List (TItem × Dig) → Prop) :
    maskCSubQ U eF dom ω S 64 256 (by norm_num) a dat eR rel = maskCSub U eF dom ω S a dat eR rel := rfl

/-- **`M` with `nQ` checks is round-by-round sound on the code's chain**, error `maskEpsQ k S nQ`. -/
theorem maskCSubQ_rbr (eF : ZMod gP × ZMod gP ≃ K) (dom : Fin (2 ^ 12) ↪ K) {ω : K} (hω : IsPrimitiveRoot ω 512)
    {σ κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {k : ℕ} (hk : 0 < k) (S m2 nQ : ℕ) (hnQ : nQ ≤ m2 * 4)
    (a : ℕ) (dat : List (TItem × Dig) → MData K (Fin (2 ^ 12)) σ κ k 512) (eR : κ ≃ Fin (2 * S + 2))
    (rel : List (TItem × Dig) → Prop) :
    RbrWide (maskCSubQ U eF dom ω S m2 nQ hnQ a dat eR rel).R.n (maskCSubQ U eF dom ω S m2 nQ hnQ a dat eR rel).R.w
      (maskCSubQ U eF dom ω S m2 nQ hnQ a dat eR rel).St (maskCSubQ U eF dom ω S m2 nQ hnQ a dat eR rel).ε :=
  rbrWide_toCode a (maskRoundsQ S m2) _ _ id (decPoly U 1024) rel
    (mask_rbrWide_code gP eF (h := 12) (by norm_num) dom hk (by norm_num) hω (e := 1024) (K := 1023) (dd := 1534)
      (by simp only [Fintype.card_fin]; norm_num) (by norm_num) (by norm_num) dat dg0 eR hnQ)

/-- **J100's `M`**: `261` mask checks, `66` index squeezes. -/
noncomputable def maskCSub261 (eF : ZMod gP × ZMod gP ≃ K) (dom : Fin (2 ^ 12) ↪ K) (ω : K) {σ κ : Type} [Fintype σ]
    [Fintype κ] [DecidableEq κ] {k : ℕ} (S : ℕ) (a : ℕ) (dat : List (TItem × Dig) → MData K (Fin (2 ^ 12)) σ κ k 512)
    (eR : κ ≃ Fin (2 * S + 2)) (rel : List (TItem × Dig) → Prop) : CSub Dig :=
  maskCSubQ U eF dom ω S 66 261 (by norm_num) a dat eR rel

theorem maskCSub261_rbr (eF : ZMod gP × ZMod gP ≃ K) (dom : Fin (2 ^ 12) ↪ K) {ω : K} (hω : IsPrimitiveRoot ω 512)
    {σ κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {k : ℕ} (hk : 0 < k) (S : ℕ) (a : ℕ)
    (dat : List (TItem × Dig) → MData K (Fin (2 ^ 12)) σ κ k 512) (eR : κ ≃ Fin (2 * S + 2))
    (rel : List (TItem × Dig) → Prop) :
    RbrWide (maskCSub261 U eF dom ω S a dat eR rel).R.n (maskCSub261 U eF dom ω S a dat eR rel).R.w
      (maskCSub261 U eF dom ω S a dat eR rel).St (maskCSub261 U eF dom ω S a dat eR rel).ε :=
  maskCSubQ_rbr U eF dom hω hk S 66 261 (by norm_num) a dat eR rel

end MChain

/-! ## 2. The evaluated error and the `M` term's twin -/

section Eval

set_option exponentiation.threshold 300

/-- **`maskEpsQ 34 23 261 ≤ 3004·2^-120` at any `|K| = p²`.** -/
theorem maskEpsQ261_le_card {K : Type} [Fintype K] (hK : Fintype.card K = gP ^ 2) :
    maskEpsQ (K := K) 34 23 261 ≤ u120 3004 := by
  unfold maskEpsQ
  refine max_le (small_le_u120 hK (by norm_num) (by norm_num) (by norm_num)) (max_le ?_ ?_)
  · rw [hK]
    calc ((1024 + 1 : ℕ) : ℝ≥0∞) / ((gP ^ 2 - 1 : ℕ) : ℝ≥0∞) * fp2Bias gP ^ (2 * (2 * 23 + 2))
        ≤ ((1024 + 1 : ℕ) : ℝ≥0∞) / ((gP ^ 2 - 1 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) :=
          mul_le_mul' le_rfl (bias_pow_le_three_halves (by norm_num) (by norm_num))
      _ = (((1024 + 1) * 3 : ℕ) : ℝ≥0∞) / (((gP ^ 2 - 1) * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
      _ ≤ u120 3004 := frac_le_u120 (by norm_num) (by norm_num)
  · rw [mul_one]
    refine max_le (miss_le_u120 (cl := 12) (by norm_num)) ?_
    rw [Fintype.card_fin, natCast_div_pow]
    exact frac_le_u120 (by positivity) (by norm_num)

/-- **`≤ 2^-108`.** -/
theorem maskEpsQ261_le_108 {K : Type} [Fintype K] (hK : Fintype.card K = gP ^ 2) :
    maskEpsQ (K := K) 34 23 261 ≤ (2⁻¹ : ℝ≥0∞) ^ 108 :=
  (maskEpsQ261_le_card hK).trans (u120_le_inv (by norm_num))

/-- **`M`'s term on J with `Q` columns** (`JBlockM.jMEps` with `Q·(12 + 2)` Merkle queries in place of
`256·(12 + 2)`). -/
noncomputable def jMEpsQ {K : Type} [Fintype K] (k S Q q : ℕ) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * maskEpsQ (K := K) k S Q + 3 * maskEpsQ (K := K) k S Q
    + collBound (q + 2 ^ 20 + 1) Dig + collBound (q + 2 ^ 20 + 1 + 1) Dig
    + (collBound (q + Q * (12 + 2)) Dig
      + ((2 * (q + Q * (12 + 2)) * (q + Q * (12 + 2)) + (1 + 1) * (q + Q * (12 + 2)) : ℕ) : ℝ≥0∞)
        / Fintype.card Dig)

/-- **At `Q = 256` it is `JBlockM.jMEps`.** -/
theorem jMEpsQ_256 {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (k S q : ℕ) :
    jMEpsQ (K := K) k S 256 q = ZK60.J.Blk.jMEps (K := K) k S q := rfl

end Eval

/-! ## 3. Fixtures -/

section NonVac

open ZK60.Lib.SegmentRun.J100.Fp4 (K2 card_K2)

/-- The component's non-vacuity (gate convention): `maskEpsQ 34 23 261 ≤ 2^-108` over `K2`; at `Q_M = 256` the mask
term `78·maskEps 34 23` exceeds `2^-101` (failure fixture); `mask_rbrWide_code`'s fixture at `(m2, nQ) = (1, 4)`
over `GF(16)` has a false claim and an evaluated FS bound below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := maskEpsQ (K := K2) 34 23 261 ≤ (2⁻¹ : ℝ≥0∞) ^ 108
  honestAccepts _ := (2⁻¹ : ℝ≥0∞) ^ 101 < ((26 * 3 : ℕ) : ℝ≥0∞) * maskEpsQ (K := K2) 34 23 256
    ∧ ¬ (ZK60.Lib.gfMask 1).lang ()
    ∧ ((0 : ℕ) : ℝ≥0∞) * ZK60.Lib.maskErr (Fintype.card ZK60.Lib.GF16) 1 0 1 (2 ^ 1) 4 1 4
        + ∑ i ∈ Finset.range (ZK60.Lib.gfMask 1).rounds, (ZK60.Lib.gfMask 1).err i
        + collBound (0 + ZK60.Sound.ℓW (ZK60.Lib.gfMask 1).rounds (ZK60.Lib.gfMask 1).width + 1) Dg
        + collBound (0 + ZK60.Sound.ℓW (ZK60.Lib.gfMask 1).rounds (ZK60.Lib.gfMask 1).width + 1 + 1) Dg < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), maskEpsQ261_le_108 card_K2, m256_gt, ZK60.Lib.gfMaskF_false, ZK60.Lib.mask_false_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.J100.Mask261
