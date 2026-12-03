/-
**Deprecated, D103 vacuity finding (2026-12-03).** The theorems here that take a `ChainEnc (PItem ..)` or
`ChainEnc (TItem ..)` hypothesis cannot be applied: `ChainEnc` asks for a link `D → It → Q` with a left inverse, so
the link is injective, while `PItem X M` is infinite (its squeeze counter is a natural number) and `Q` is finite
(`[Fintype Q]`, which `prH` needs). No such encoder exists. No production top uses these theorems (kernel trace,
2026-12-03). Replacement: the code's bounded chain, `ZK60.Exec.chainEncB` on `ItB`/`QB`, with
`fs_code_chain_sound_sched_log_pos_step` (`CountW16ChainStep.lean`); the first rung's code-chain forms
(`CodeHandoffStep.lean`'s `fs_code_handoff_log_pos_step`) and `FSCodec.lean`'s `fs_codec_sound_of_zpath`. The proofs
are unchanged.

D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 6, Audit L finding 1 (HIGH): **each round of
the first rung charged at its OWN error**, and the first rungs composed at run level.

`B6bFirstPath.lean` charged each of the child's `k + 3` rounds at the worst round's `2^-106` (`11·2^-106` per block). Here
the child is `RbrWideT` with per-round errors (`rung_rbrWideT_round`, the proof of `rung_rbrWide` with each round's own
bound): `ε` and the BAT draws `1/|E|·bias`, each fold round `max(B, 2)/|E|·bias`, the positions
`((N − (e + 1))/N)^t`. With the code's biases (`≤ 3/2`) and the column term below `2^-114`:
* `firstRoundV2_tot_le`: the /2 block's first rung (bind, `ε`, 7 fold rounds at `2^21`, positions, BAT) sums to at most
  `23/2^108` (about `2^-103.48`);
* `firstRoundJ_tot_le`: J's source rung (5 fold rounds at `2^20`) at most `9/2^108` (about `2^-104.83`);
* **`firstRound_run_le`**: all 26 block first rungs and J's source rung together at most `607/2^108` (about `2^-98.75`).
  This bound is ABOVE the approved query-free target `2^-100`. The exact rationals with the real biases (a Python
  computation in the lane record, not a Lean lower bound) give about `369/2^108 = 2^-99.47`, still above it: the first
  rungs cannot all be charged in ONE zone. The per-round count alone does not save the single-zone composition (Audit L's 295·2^-106 becomes about 607·2^-108);
* **`zone_block_first_le`**: a block-local zone (W16R2's `εZone8B`, one block's first rung, J's source rung, the
  collision terms for `T ≤ 2^76`) is within `2^-100`: `(155 + 92 + 36 + 129)/2^110 = 412/2^110`. So the first rung fits
  the D66(4) path-wise accounting only with zones that hold one block each (`FSPathBlock.lean`'s `hpath`: along every
  transcript the charged rounds belong to one block's zone). Whether the run's zone structure has that form for the
  first rungs is the open run-level premise.
* `firstPathT_rbrWideT`, `first_path_sound_round`: the bind and the child on one chain, each round at its own error.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstPath

set_option autoImplicit false

namespace ZK60.B6b

open scoped ENNReal
open Finset Prob Code Polynomial ZK60.Sound

/-- **A rung's error at round `i`**: `eE` for `ε`, `eR` for each fold round, `eJ` for the positions, `eB` for the BAT. -/
noncomputable def rungErI (eE eR eJ eB : ℝ≥0∞) (k i : ℕ) : ℝ≥0∞ :=
  if i = 0 then eE else if i ≤ k then eR else if i = k + 1 then eJ else eB

/-- The rung's round errors over its `k + 3` rounds: `eE + k·eR + eJ + eB`. -/
theorem sum_rungErI (eE eR eJ eB : ℝ≥0∞) (k : ℕ) :
    ∑ i ∈ range (k + 3), rungErI eE eR eJ eB k i = eE + (k : ℝ≥0∞) * eR + eJ + eB := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
  have h1 : ∑ i ∈ range k, rungErI eE eR eJ eB k (i + 1) = (k : ℝ≥0∞) * eR := by
    rw [Finset.sum_congr rfl (g := fun _ => eR) (fun i hi => by
      rw [rungErI, if_neg (by omega), if_pos (by have := Finset.mem_range.mp hi; omega)])]
    simp
  have r0 : rungErI eE eR eJ eB k 0 = eE := by simp [rungErI]
  have r1 : rungErI eE eR eJ eB k (k + 1) = eJ := by simp [rungErI]
  have r2 : rungErI eE eR eJ eB k (k + 2) = eB := by
    rw [rungErI, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [h1, r0, r1, r2]
  ring

section RungT

variable {E ι μ ν R Msg M D Sx : Type} [Field E] [Fintype ι] [Fintype R]
variable (Rd : RungRd E ι ν Msg M D) (G : Sx → LaterRung E ι μ ν R Msg) (dat : Sx → RungData E ι R)

/-- **A rung's rounds, each at its own error** (`rung_rbrWide`'s proof, round by round). -/
theorem rung_rbrWideT_round [Fintype E] [DecidableEq E] [DecidableEq ι] [Nonempty ι] [Nonempty R] [Fintype D] [Nonempty D]
    {d B dg e : ℕ} (hOk : ∀ x, (G x).Ok d B) (hk : ∀ x, (G x).k = Rd.k) (hdeg : ∀ x, (G x).deg ≤ dg)
    (he : ∀ x, (G x).e = e) (βE βR βJ βB : ℝ≥0∞)
    (hE : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wE → D)).toOuterMeasure {b | Ev (Rd.chE b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βE)
    (hR : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wR → D)).toOuterMeasure {b | Ev (Rd.chR b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βR)
    (hJ : ∀ Ev : (Fin Rd.t → ι) → Prop, (PMF.uniformOfFintype (Fin Rd.wJ → D)).toOuterMeasure {b | Ev (Rd.chJ b)}
      ≤ (PMF.uniformOfFintype (Fin Rd.t → ι)).toOuterMeasure {y | Ev y} * βJ)
    (hB : ∀ Ev : (Option (Fin Rd.t × Bool) → E) → Prop,
      (PMF.uniformOfFintype (Fin Rd.wB → D)).toOuterMeasure {b | Ev (Rd.chB b)}
        ≤ (PMF.uniformOfFintype (Option (Fin Rd.t × Bool) → E)).toOuterMeasure {y | Ev y} * βB) :
    RbrWideT (Rd.k + 3) Rd.w (rungSt Rd G dat)
      (fun _ τ _ => rungErI (((1 : ℕ) : ℝ≥0∞) / Fintype.card E * βE) (((max B dg : ℕ) : ℝ≥0∞) / Fintype.card E * βR) ((((Fintype.card ι - (e + 1) : ℕ) : ℝ≥0∞) / Fintype.card ι) ^ Rd.t * βJ) ((1 : ℝ≥0∞) / Fintype.card E * βB) Rd.k τ.length) where
  round x τ m hτ hns := by
    rcases (by omega : τ.length = 0 ∨ (1 ≤ τ.length ∧ τ.length ≤ Rd.k) ∨ τ.length = Rd.k + 1
        ∨ τ.length = Rd.k + 2) with h0 | ⟨h1, h2⟩ | h3 | h4
    · -- round `ε`
      obtain rfl : τ = [] := List.length_eq_zero_iff.mp h0
      refine (le_of_eq (prob_ofFn_congr (D := D) Rd.w_zero
        (fun ds => rungSt Rd G dat x ([] ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hE fun ε => (G x).AliveFold (dat x).V (dat x).u ε 0 (fun _ => 0) (Rd.gM m + ε * (dat x).T)).trans ?_)
      · have hb' : rungSt Rd G dat x [(m, List.ofFn b)] := hb
        have hl1 : 1 ≤ ([(m, List.ofFn b)] : List (M × List D)).length := by
          simp only [List.length_singleton]; omega
        have hl2 : ([(m, List.ofFn b)] : List (M × List D)).length ≤ Rd.k + 1 := by
          simp only [List.length_singleton]; omega
        rw [rungSt_fold Rd G dat x hl1 hl2, RungRd.eps_one, RungRd.rho_one, RungRd.tgt_one, vecOf_ofFn] at hb'
        exact hb'
      · refine le_trans (mul_le_mul' ((G x).eps_round (hOk x) ((rungSt_nil Rd G dat x).not.mp hns) _ _ _) le_rfl) ?_
        exact le_of_eq (by simp [rungErI])
    · -- a fold round
      have hne : τ ≠ [] := by
        rintro rfl
        simp at h1
      have hdead := (rungSt_fold Rd G dat x h1 (by omega)).not.mp hns
      refine (le_of_eq (prob_ofFn_congr (D := D) (Rd.w_fold h1 h2)
        (fun ds => rungSt Rd G dat x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hR fun z => (G x).AliveFold (dat x).V (dat x).u (Rd.eps τ) (τ.length - 1 + 1)
          (Function.update (Rd.rho τ) (τ.length - 1) z) (((G x).rp (Rd.gR m) (Rd.tgt (G x).rp (dat x).T τ)).eval z)).trans
          ?_)
      · have hb' : rungSt Rd G dat x (τ ++ [(m, List.ofFn b)]) := hb
        have hl1 : 1 ≤ (τ ++ [(m, List.ofFn b)]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have hl2 : (τ ++ [(m, List.ofFn b)]).length ≤ Rd.k + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        have hl : (τ ++ [(m, List.ofFn b)]).length - 1 = τ.length - 1 + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [rungSt_fold Rd G dat x hl1 hl2, RungRd.eps_snoc hne, RungRd.rho_snoc_lt h1 h2,
          RungRd.tgt_snoc_lt _ _ h1 h2, hl, vecOf_ofFn] at hb'
        exact hb'
      · have hi : τ.length - 1 < (G x).k := by rw [hk x]; omega
        refine le_trans (mul_le_mul' (le_trans ((G x).fold_round (hOk x) hi hdead (Rd.gR m))
          (ENNReal.div_le_div_right (Nat.cast_le.mpr (max_le_max le_rfl (hdeg x))) _)) le_rfl) ?_
        exact le_of_eq (by rw [rungErI, if_neg (by omega), if_pos h2])
    · -- the positions
      have hne : τ ≠ [] := by
        rintro rfl
        simp at h3
      have hdead0 := (rungSt_fold Rd G dat x (τ := τ) (by omega) (by omega)).not.mp hns
      have hkk : τ.length - 1 = (G x).k := by rw [hk x]; omega
      rw [hkk] at hdead0
      refine (le_of_eq (prob_ofFn_congr (D := D) (show Rd.w τ.length = Rd.wJ by rw [h3]; exact Rd.w_cols)
        (fun ds => rungSt Rd G dat x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hJ fun J => (G x).AliveCol (dat x).V (dat x).u (Rd.eps τ) (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ)
          (Rd.gY m) J).trans ?_)
      · have hb' : rungSt Rd G dat x (τ ++ [(m, List.ofFn b)]) := hb
        have hl : (τ ++ [(m, List.ofFn b)]).length = Rd.k + 2 := by
          simp only [List.length_append, List.length_singleton]; omega
        have hk1 : Rd.k + 1 ≤ τ.length := by omega
        rw [rungSt_col Rd G dat x hl, RungRd.eps_snoc hne, RungRd.rho_snoc_ge hk1,
          RungRd.tgt_snoc_ge _ _ hk1, RungRd.y_snoc_eq h3, RungRd.pos_snoc_eq h3, vecOf_ofFn] at hb'
        exact hb'
      · have hc := (G x).col_round (hOk x) hdead0 (Rd.gY m) Rd.t
        rw [he x] at hc
        refine le_trans (mul_le_mul' hc le_rfl) ?_
        exact le_of_eq (by rw [rungErI, if_neg (by omega), if_neg (by omega), if_pos h3])
    · -- the BAT draws
      have hne : τ ≠ [] := by
        rintro rfl
        simp at h4
      have hdead := (rungSt_col Rd G dat x h4).not.mp hns
      refine (le_of_eq (prob_ofFn_congr (D := D) (show Rd.w τ.length = Rd.wB by rw [h4]; exact Rd.w_bat)
        (fun ds => rungSt Rd G dat x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hB fun β => (G x).nextVal (Rd.eps τ) (Rd.rho τ) (Rd.y τ) (Rd.pos τ) β
          = (G x).nextTgt (dat x).V (dat x).u (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ) (Rd.pos τ) β).trans ?_)
      · have hb' : rungSt Rd G dat x (τ ++ [(m, List.ofFn b)]) := hb
        have hl : Rd.k + 3 ≤ (τ ++ [(m, List.ofFn b)]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have hk1 : Rd.k + 1 ≤ τ.length := by omega
        have hk2 : Rd.k + 2 ≤ τ.length := by omega
        rw [rungSt_fin Rd G dat x hl, RungRd.eps_snoc hne, RungRd.rho_snoc_ge hk1,
          RungRd.tgt_snoc_ge _ _ hk1, RungRd.y_snoc_ge hk2, RungRd.pos_snoc_ge hk2,
          RungRd.beta_snoc_eq h4, vecOf_ofFn] at hb'
        exact hb'
      · refine le_trans (mul_le_mul' ((G x).bat_round hdead) le_rfl) ?_
        exact le_of_eq (by rw [rungErI, if_neg (by omega), if_neg (by omega), if_neg (by omega)])


end RungT

/-! ## The bind then the child, each round at its own error -/

section PathT

variable {Sx M D : Type}

/-- The composed per-round errors: the bind's `e₁`, then the child's `er₂ i`. -/
def firstPathErT (e₁ : ℝ≥0∞) (er₂ : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => e₁
  | i + 1 => er₂ i

variable [Fintype D] [Nonempty D]

/-- **The bind then the child, each round at its own error.** -/
theorem firstPathT_rbrWideT {w0 n₂ : ℕ} {w₂ : ℕ → ℕ} {S₁ : Sx → List (M × List D) → Prop}
    {S₂ : Sx × List (M × List D) → List (M × List D) → Prop} {e₁ : ℝ≥0∞} {er₂ : ℕ → ℝ≥0∞}
    (h₁ : RbrWide 1 (fun _ => w0) S₁ e₁) (h₂ : RbrWideT n₂ w₂ S₂ (fun _ τ _ => er₂ τ.length))
    (hhand : ∀ x r, S₂ (x, [r]) [] → S₁ x [r]) :
    RbrWideT (n₂ + 1) (firstPathW w0 w₂) (firstPathSt S₁ S₂) (fun _ τ _ => firstPathErT e₁ er₂ τ.length) where
  round x τ m hτ hns := by
    cases τ with
    | nil =>
      have hns' : ¬ S₁ x [] := hns
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_) (h₁.round x [] m (by simp) hns')
      exact hhand x (m, List.ofFn b) hb
    | cons r τ' =>
      have hns' : ¬ S₂ (x, [r]) τ' := hns
      have hτ' : τ'.length < n₂ := by
        simp only [List.length_cons] at hτ
        omega
      exact h₂.round (x, [r]) τ' m hτ' hns'

/-- Along any transcript the composed errors sum to at most `e₁ + Σ_{i < n₂} er₂ i`. -/
theorem firstPathT_trSum_le (e₁ : ℝ≥0∞) (er₂ : ℕ → ℝ≥0∞) (n₂ : ℕ) (x : Sx) (τ : List (M × List D))
    (hτ : τ.length ≤ n₂ + 1) :
    trSumFrom (fun (_ : Sx) (τ : List (M × List D)) (_ : M) => firstPathErT e₁ er₂ τ.length) x [] τ
      ≤ e₁ + ∑ i ∈ range n₂, er₂ i := by
  refine (trSum_le_along _ x (firstPathErT e₁ er₂) [] τ (fun j hj => ?_)).trans ?_
  · exact le_of_eq (by simp [min_eq_left hj.le])
  · simp only [List.length_nil, zero_add]
    calc ∑ j ∈ range τ.length, firstPathErT e₁ er₂ j ≤ ∑ j ∈ range (n₂ + 1), firstPathErT e₁ er₂ j :=
          Finset.sum_le_sum_of_subset (range_subset_range.mpr hτ)
      _ = e₁ + ∑ i ∈ range n₂, er₂ i := by
          rw [Finset.sum_range_succ', add_comm]
          rfl

variable {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq D]

/-- **Fiat–Shamir soundness of the bind then the child, each round charged at its own error**:
`q·εmax + (e₁ + Σ_i er₂ i) + coll`. -/
theorem first_path_sound_round {Mf : Type} {w0 n₂ : ℕ} {w₂ : ℕ → ℕ} (hw0 : 0 < w0) (hw₂ : ∀ i, 0 < w₂ i)
    {S₁ : Sx → List (M × List D) → Prop} {S₂ : Sx × List (M × List D) → List (M × List D) → Prop}
    {e₁ : ℝ≥0∞} {er₂ : ℕ → ℝ≥0∞} (εmax : ℝ≥0∞) (he₁ : e₁ ≤ εmax) (her : ∀ i, er₂ i ≤ εmax)
    (h₁ : RbrWide 1 (fun _ => w0) S₁ e₁) (h₂ : RbrWideT n₂ w₂ S₂ (fun _ τ _ => er₂ τ.length))
    (hhand : ∀ x r, S₂ (x, [r]) [] → S₁ x [r]) {Lg : Sx → Prop} (hstart : ∀ x, ¬ Lg x → ¬ S₁ x [])
    (hasMsg : ℕ → Bool) (m₀ : M) (C : ChainEnc (PItem Sx M) Q D) (q : ℕ) (A : OC Q D (Sx × List M × Mf))
    (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ chainAcceptsW (n₂ + 1) (firstPathW w0 w₂) (firstPathW_pos hw0 hw₂) hasMsg m₀
          (fun x τ (_ : Mf) => firstPathSt S₁ S₂ x τ) C H (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + (e₁ + ∑ i ∈ range n₂, er₂ i)
        + collBound (q + ℓW (n₂ + 1) (firstPathW w0 w₂) + 1) D
        + collBound (q + ℓW (n₂ + 1) (firstPathW w0 w₂) + 1 + 1) D :=
  fs_chain_sound_of_rbrWideT (hasMsg := hasMsg) (m₀ := m₀) (firstPathW_pos hw0 hw₂) C
    (firstPathT_rbrWideT h₁ h₂ hhand) εmax
    (fun _ τ _ _ => by
      rcases τ.length with _ | i
      · exact he₁
      · exact her i)
    _ (fun x τ hτ => firstPathT_trSum_le e₁ er₂ n₂ x τ hτ) hstart (fun _ _ _ _ h1 h2 => h1 h2) q A hA

end PathT

/-! ## Numbers at the installed first rungs, each round at its own error -/

section Numbers

open ZK60.Circuit (gP)

/-- `a/p²` times a bias power `≤ 3/2` is at most `3a/(2p²)`. -/
theorem small_bias_le_frac {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) (a : ℕ) {j : ℕ} (hj : j ≤ 2 ^ 61) :
    (a : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ j ≤ ((a * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) := by
  rw [hF]
  calc (a : ℝ≥0∞) / ((gP ^ 2 : ℕ) : ℝ≥0∞) * fp2Bias gP ^ j
      ≤ (a : ℝ≥0∞) / ((gP ^ 2 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) :=
        mul_le_mul' le_rfl (bias_pow_le_three_halves (by norm_num [gP]) hj)
    _ = ((a * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _

set_option exponentiation.threshold 300 in
/-- The /2 block's column term within `2^-114`. -/
theorem firstRungV2_col114 :
    (2 ^ 21 - (firstRungV2.radius + 1)) ^ 275 * 2 ^ 114 ≤ 1 * (2 ^ 21) ^ 275 := by
  rw [show firstRungV2.radius = 524150 by decide]
  norm_num

set_option exponentiation.threshold 300 in
/-- J's column term within `2^-114`. -/
theorem jointSource_col114 :
    (2 ^ 20 - (ZK60.J.sourceRung.radius + 1)) ^ 275 * 2 ^ 114 ≤ 1 * (2 ^ 20) ^ 275 := by
  rw [show ZK60.J.sourceRung.radius = 262006 by decide]
  norm_num

/-- **A first rung's rounds, each at its own error, at code length `2^c` with `k` fold rounds**: the bind, `ε`, the
`k` fold rounds, the positions and the BAT sum to at most `3(k·2^c + 3)/(2p²) + 2^-114`. -/
theorem firstRound_tot_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT c e : ℕ} (k : ℕ)
    (hw : wT ≤ 2 ^ 30) (hc1 : 1 ≤ c) (hcol : (2 ^ c - (e + 1)) ^ 275 * 2 ^ 114 ≤ 1 * (2 ^ c) ^ 275) :
    (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT)
        + ∑ i ∈ range (k + 3), rungErI (((1 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2)
          (((max (2 ^ c) 2 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2)
          ((((Fintype.card (Fin (2 ^ c)) - (e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ c))) ^ 275 * 1)
          ((1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * (1 + 2 * 275))) k i
      ≤ (((k * 2 ^ c + 3) * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) ^ 114 := by
  have hN : 2 ≤ 2 ^ c := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
  rw [sum_rungErI, max_eq_left hN]
  have hb := small_bias_le_frac hF 1 (j := 2 * wT) (by omega)
  have hE := small_bias_le_frac hF 1 (j := 2) (by norm_num)
  have hR := small_bias_le_frac hF (2 ^ c) (j := 2) (by norm_num)
  have hB := small_bias_le_frac hF 1 (j := 2 * (1 + 2 * 275)) (by norm_num)
  rw [Nat.cast_one] at hb hB
  have hJ : (((Fintype.card (Fin (2 ^ c)) - (e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ c))) ^ 275 * 1
      ≤ (2⁻¹ : ℝ≥0∞) ^ 114 := by
    rw [mul_one, Fintype.card_fin, natCast_div_pow, inv_two_pow_eq]
    exact natCast_div_le_div (by positivity) (by positivity) hcol
  have hk : (k : ℝ≥0∞) * (((2 ^ c * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞))
      = ((k * (2 ^ c * 3) : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul k (2 ^ c * 3), mul_div_assoc]
  calc (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT)
        + ((((1 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2)
          + (k : ℝ≥0∞) * (((2 ^ c : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2)
          + ((((Fintype.card (Fin (2 ^ c)) - (e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ c))) ^ 275 * 1)
          + (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * (1 + 2 * 275)))
      ≤ ((1 * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞)
        + (((1 * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞)
          + ((k * (2 ^ c * 3) : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞)
          + (2⁻¹ : ℝ≥0∞) ^ 114 + ((1 * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞)) := by
        rw [← hk]
        exact add_le_add hb (add_le_add (add_le_add (add_le_add hE (mul_le_mul' le_rfl hR)) hJ) hB)
    _ = (((k * 2 ^ c + 3) * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) ^ 114 := by
        have e : (((k * 2 ^ c + 3) * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞)
            = ((1 * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) + ((1 * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞)
              + ((k * (2 ^ c * 3) : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞)
              + ((1 * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
          congr 1
          push_cast
          ring
        rw [e]
        ring

/-- `a/(2p²) + 2^-114 ≤ (x + 1)/2^108` from a natural-number check `a/(2p²) ≤ x/2^108`. -/
theorem frac_add_le108 {a x : ℕ} (h : a * 2 ^ 108 ≤ x * (gP ^ 2 * 2)) :
    ((a : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) ^ 114
      ≤ ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) := by
  calc ((a : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) ^ 114
      ≤ ((x : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) := by
        refine add_le_add (natCast_div_le_div (by norm_num [gP]) (by norm_num) h) ?_
        rw [inv_two_pow_eq]
        exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)
    _ = ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.div_add_div_same, ← Nat.cast_add]

/-- **The /2 block's first rung, each round at its own error: at most `23/2^108` (about `2^-103.48`).** -/
theorem firstRoundV2_tot_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT : ℕ} (hw : wT ≤ 2 ^ 30) :
    (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT)
        + ∑ i ∈ range (7 + 3), rungErI (((1 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2)
          (((max (2 ^ 21) 2 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2)
          ((((Fintype.card (Fin (2 ^ 21)) - (firstRungV2.radius + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ 21))) ^ 275 * 1)
          ((1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * (1 + 2 * 275))) 7 i
      ≤ ((23 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) :=
  ((firstRound_tot_le hF 7 hw (by norm_num) firstRungV2_col114).trans
    (frac_add_le108 (x := 22) (by norm_num [gP]))).trans_eq (by norm_num)

/-- **J's source rung, each round at its own error: at most `9/2^108` (about `2^-104.83`).** -/
theorem firstRoundJ_tot_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT : ℕ} (hw : wT ≤ 2 ^ 30) :
    (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT)
        + ∑ i ∈ range (5 + 3), rungErI (((1 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2)
          (((max (2 ^ 20) 2 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2)
          ((((Fintype.card (Fin (2 ^ 20)) - (ZK60.J.sourceRung.radius + 1) : ℕ) : ℝ≥0∞)
            / Fintype.card (Fin (2 ^ 20))) ^ 275 * 1)
          ((1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * (1 + 2 * 275))) 5 i
      ≤ ((9 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) :=
  ((firstRound_tot_le hF 5 hw (by norm_num) jointSource_col114).trans
    (frac_add_le108 (x := 8) (by norm_num [gP]))).trans_eq (by norm_num)

/-- **All first rungs of a run in one zone: 26 blocks and J's source rung, at most `607/2^108` (about `2^-98.75`)**, which
is above the approved query-free `2^-100`; a single zone cannot hold them all. -/
theorem firstRound_run_le {εb εj : ℝ≥0∞} (hb : εb ≤ ((23 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞))
    (hj : εj ≤ ((9 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞)) :
    (26 : ℝ≥0∞) * εb + εj ≤ ((607 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) := by
  calc (26 : ℝ≥0∞) * εb + εj ≤ (26 : ℝ≥0∞) * (((23 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞))
        + ((9 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) := by gcongr
    _ = ((607 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) := by
        rw [← mul_div_assoc, ENNReal.div_add_div_same]
        congr 1
        norm_num

/-- **A block-local zone with its first rung and J's source rung fits the approved query-free target**:
`εZone8B + 23/2^108 + 9/2^108 + collisions (T ≤ 2^76) ≤ 2^-100` (`412/2^110`). -/
theorem zone_block_first_le {T : ℕ} (hT : T ≤ 2 ^ 76) {εb εj : ℝ≥0∞}
    (hb : εb ≤ ((23 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞)) (hj : εj ≤ ((9 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞)) :
    εZone8B + εb + εj + collBound T Dg + collBound (T + 1) Dg ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
  have h4 : ∀ n : ℕ, ((n : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞) = ((n * 4 : ℕ) : ℝ≥0∞) / ((2 ^ 110 : ℕ) : ℝ≥0∞) := by
    intro n
    rw [show (2 ^ 110 : ℕ) = 2 ^ 108 * 4 by norm_num, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_div_mul_right _ _ (by norm_num) (by simp)]
  rw [add_assoc (εZone8B + εb + εj)]
  refine (add_le_add (add_le_add (add_le_add le_rfl hb) hj) (collBound_pair_le_129 hT)).trans ?_
  rw [h4, h4, εZone8B, ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same,
    ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, inv_two_pow_eq]
  exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)

end Numbers

end ZK60.B6b
