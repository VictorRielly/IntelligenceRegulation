/-
**Deprecated, D103 vacuity finding (2026-12-03).** The theorems here that take a `ChainEnc (PItem ..)` or
`ChainEnc (TItem ..)` hypothesis cannot be applied: `ChainEnc` asks for a link `D → It → Q` with a left inverse, so
the link is injective, while `PItem X M` is infinite (its squeeze counter is a natural number) and `Q` is finite
(`[Fintype Q]`, which `prH` needs). No such encoder exists. No production top uses these theorems (kernel trace,
2026-12-03). Replacement: the code's bounded chain, `ZK60.Exec.chainEncB` on `ItB`/`QB`, with
`fs_code_chain_sound_sched_log_pos_step` (`CountW16ChainStep.lean`); the first rung's code-chain forms
(`CodeHandoffStep.lean`'s `fs_code_handoff_log_pos_step`) and `FSCodec.lean`'s `fs_codec_sound_of_zpath`. The proofs
are unchanged.

D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 4, item (g) of Audit J (finding 4): **the
first rung under Fiat–Shamir with the PATH-WISE count** of D66(4) (`FSPathRbr.lean`, `FSPath.lean`), instead of the
coarse `(q + ℓT)·max` of `first_nest_sound_w2` (`B6bFirstNest.lean`).

**Why.** `first_nest_sound_w2` charges each of the verifier's own hash positions the largest round error: its query-free
part is `ℓT·2^-106`, `ℓT ≥ 784` at the /2 block, about `2^-96.4`, above the approved query-free target `2^-100`
(`Statements.lean`'s `εsTarget q = q·2^-100 + 2^-100`, D63). D66(4) closed the same gap for W16R2 (finding F25) by
charging each verifier position its OWN round's error (`chain_sound_wide_seq`, `fs_chain_sound_of_rbrWideT`): the
query-free part becomes the sum of the rounds' errors along the transcript, and the prover's `q` queries pay the
largest error, once.

**The chain.** The first rung is ONE round of the bind (on the outer clone, `wT` squeezes: one draw per source claim)
followed by the child's `k + 3` rounds (`ε`, the `k` fold points, the positions, the BAT draws). In the code the child
is a NEW tagged transcript that absorbs the clone's state digest and draw counter first (`source.rs:251-314`,
`native.rs:576-586`; J: `joint.rs:90-131`): as a hash chain it continues from the clone's state, so the digest model
here is one chain of `k + 4` rounds whose statement after the bind's round `r` is the child's at `(x, [r])`. That the
code's `new_tagged` anchor bytes are an injective chain link (the domain separation of `outer.key`, `K_open`/`K_joint`,
`trial → anchor → context → first`) is Audit J's item (e), not proved here.

**What is proved.**
* `firstPathSt`, `firstPathW`, `firstPathEr`: the composed state (the bind's before any round, the child's at
  `(x, [r])` after the bind's round `r`), widths and per-round errors (the bind's `e₁`, then the child's `e₂`).
* **`firstPath_rbrWideT`**: if the bind is `RbrWide 1` with `e₁`, the child `RbrWide n₂` with `e₂`, and the child's
  start state after `r` is the bind's state after `r` (`hhand`), the composition is `RbrWideT (n₂ + 1)` with the
  per-round errors `firstPathEr`.
* `firstPath_trSum_le`: along any transcript the rounds' errors sum to at most `e₁ + n₂·e₂`.
* **`first_path_sound`**: a `q`-query prover gets a false statement accepted with probability at most
  `q·max(e₁, e₂) + (e₁ + n₂·e₂) + collBound T + collBound (T + 1)`, `T = q + ℓW + 1`.
* **`first_path_sound_w2`**: the first rung: the bind (`bindSt`, `bind_rbrWide`) then the child (`rungSt` at
  `firstChildG`, `rung_rbrWide`); the event `¬ FirstSrcGood ∧ the chain reads as a whole transcript ∧ the W2 claim the
  rung hands down holds at its draws` (`rungSt` at full length, `nextVal = nextTgt`) has probability at most
  `q·firstNestErr + (bindErr + (k + 3)·rungErr) + coll`. Its acceptance is `first_nest_sound_w2`'s, field by field.
* Numbers, the code's derivations and biases: `firstPathV2_tot_le` (the /2 block, `k = 7`, 156 claims) and
  `firstPathJ_tot_le` (J's source rung, `k = 5`, 54 sites): the query-free sum is at most `11·2^-106` and `9·2^-106`
  (`2^-102.54`, `2^-102.83`); every round, and the bind, within `2^-106` (`firstPathErr_le`).
* **`first_path_le_target`**: `q·2^-106 + 11·2^-106 + coll ≤ εsTarget q` for `T ≤ 2^76`: one block's first rung
  alone meets the approved target for EVERY `q` in range (the query-free part `(176 + 129)/2^110 ≈ 2^-101.75`).
* `zone_with_first_le`: L18-2's single-zone run composition (`FSPathBlock.lean`, `εZone8B`) keeps the target with a
  first rung in the zone: `εZone8B + 11·2^-106 + collisions ≤ 2^-100` (`460/2^110 ≈ 2^-101.15`). The run-level
  composition itself (the zone structure `hpath` of `fs_path_run_8B` with the first rung as a sub-protocol) is not
  built here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstNest
import ZK60Formal.FSPathBlock

set_option autoImplicit false

namespace ZK60.B6b

open scoped ENNReal
open Finset Prob Code Polynomial ZK60.Sound

/-! ## Two protocols on one chain, per-round errors -/

section Path

variable {Sx M D : Type}

/-- **The composed state**: before any round, the bind's; after the bind's round `r`, the child's at `(x, [r])` on the
rounds after it. -/
def firstPathSt (S₁ : Sx → List (M × List D) → Prop) (S₂ : Sx × List (M × List D) → List (M × List D) → Prop)
    (x : Sx) : List (M × List D) → Prop
  | [] => S₁ x []
  | r :: τ => S₂ (x, [r]) τ

/-- The composed widths: the bind's `w0`, then the child's. -/
def firstPathW (w0 : ℕ) (w₂ : ℕ → ℕ) : ℕ → ℕ
  | 0 => w0
  | i + 1 => w₂ i

/-- The composed per-round errors: the bind's `e₁`, then the child's `e₂`. -/
def firstPathEr (e₁ e₂ : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => e₁
  | _ + 1 => e₂

theorem firstPathW_pos {w0 : ℕ} {w₂ : ℕ → ℕ} (h0 : 0 < w0) (h₂ : ∀ i, 0 < w₂ i) (i : ℕ) : 0 < firstPathW w0 w₂ i := by
  cases i with
  | zero => exact h0
  | succ i => exact h₂ i

theorem firstPathEr_le_max (e₁ e₂ : ℝ≥0∞) (i : ℕ) : firstPathEr e₁ e₂ i ≤ max e₁ e₂ := by
  cases i with
  | zero => exact le_max_left _ _
  | succ i => exact le_max_right _ _

variable [Fintype D] [Nonempty D]

/-- **The bind then the child, round by round, with their own errors.** -/
theorem firstPath_rbrWideT {w0 n₂ : ℕ} {w₂ : ℕ → ℕ} {S₁ : Sx → List (M × List D) → Prop}
    {S₂ : Sx × List (M × List D) → List (M × List D) → Prop} {e₁ e₂ : ℝ≥0∞}
    (h₁ : RbrWide 1 (fun _ => w0) S₁ e₁) (h₂ : RbrWide n₂ w₂ S₂ e₂)
    (hhand : ∀ x r, S₂ (x, [r]) [] → S₁ x [r]) :
    RbrWideT (n₂ + 1) (firstPathW w0 w₂) (firstPathSt S₁ S₂) (fun _ τ _ => firstPathEr e₁ e₂ τ.length) where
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

/-- **The rounds' errors along any transcript sum to at most `e₁ + n₂·e₂`.** -/
theorem firstPath_trSum_le (e₁ e₂ : ℝ≥0∞) (n₂ : ℕ) (x : Sx) (τ : List (M × List D)) (hτ : τ.length ≤ n₂ + 1) :
    trSumFrom (fun (_ : Sx) (τ : List (M × List D)) (_ : M) => firstPathEr e₁ e₂ τ.length) x [] τ
      ≤ e₁ + (n₂ : ℝ≥0∞) * e₂ := by
  refine (trSum_le_along _ x (firstPathEr e₁ e₂) [] τ (fun j hj => ?_)).trans ?_
  · exact le_of_eq (by simp [min_eq_left hj.le])
  · simp only [List.length_nil, zero_add]
    calc ∑ j ∈ range τ.length, firstPathEr e₁ e₂ j ≤ ∑ j ∈ range (n₂ + 1), firstPathEr e₁ e₂ j :=
          Finset.sum_le_sum_of_subset (range_subset_range.mpr hτ)
      _ = e₁ + (n₂ : ℝ≥0∞) * e₂ := by
          rw [Finset.sum_range_succ', add_comm]
          simp [firstPathEr]

variable {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq D]

/-- **Fiat–Shamir soundness of the bind then the child on one chain, with the path-wise count.** -/
theorem first_path_sound {Mf : Type} {w0 n₂ : ℕ} {w₂ : ℕ → ℕ} (hw0 : 0 < w0) (hw₂ : ∀ i, 0 < w₂ i)
    {S₁ : Sx → List (M × List D) → Prop} {S₂ : Sx × List (M × List D) → List (M × List D) → Prop}
    {e₁ e₂ : ℝ≥0∞} (h₁ : RbrWide 1 (fun _ => w0) S₁ e₁) (h₂ : RbrWide n₂ w₂ S₂ e₂)
    (hhand : ∀ x r, S₂ (x, [r]) [] → S₁ x [r]) {Lg : Sx → Prop} (hstart : ∀ x, ¬ Lg x → ¬ S₁ x [])
    (hasMsg : ℕ → Bool) (m₀ : M) (C : ChainEnc (PItem Sx M) Q D) (q : ℕ) (A : OC Q D (Sx × List M × Mf))
    (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ chainAcceptsW (n₂ + 1) (firstPathW w0 w₂) (firstPathW_pos hw0 hw₂) hasMsg m₀
          (fun x τ (_ : Mf) => firstPathSt S₁ S₂ x τ) C H (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * max e₁ e₂ + (e₁ + (n₂ : ℝ≥0∞) * e₂)
        + collBound (q + ℓW (n₂ + 1) (firstPathW w0 w₂) + 1) D
        + collBound (q + ℓW (n₂ + 1) (firstPathW w0 w₂) + 1 + 1) D :=
  fs_chain_sound_of_rbrWideT (hasMsg := hasMsg) (m₀ := m₀) (firstPathW_pos hw0 hw₂) C
    (firstPath_rbrWideT h₁ h₂ hhand) (max e₁ e₂) (fun _ τ _ _ => firstPathEr_le_max e₁ e₂ τ.length)
    (e₁ + (n₂ : ℝ≥0∞) * e₂) (fun x τ hτ => firstPath_trSum_le e₁ e₂ n₂ x τ hτ) hstart
    (fun _ _ _ _ h1 h2 => h1 h2) q A hA

end Path

/-! ## The first rung on one chain -/

section FirstPath

variable {E ι μ ν Q M D X : Type} [Field E] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype μ] [Fintype Q] [DecidableEq Q] {k : ℕ}

/-- **The first rung under Fiat–Shamir with the path-wise count** (`first_path_sound` at the bind and its child): the
event of `first_nest_sound_w2` (the source claims false, the chain a whole transcript, the W2 claim the rung hands down
true at the draws) has probability at most `q·max(bindErr, rungErr) + (bindErr + (k + 3)·rungErr) + coll`. -/
theorem first_path_sound_w2 {Qh : Type} [Fintype Qh] [DecidableEq Qh] [Fintype D] [Nonempty D] [DecidableEq D]
    {Mf : Type} (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E)
    (dat : X → BindData E ι μ Q k) (u : X → ι → E) (wT : ℕ) (hwT : 0 < wT) (chT : (Fin wT → D) → Q → E) (d₀ : D)
    (Rd : RungRd E ι ν (E × E) M D) (hRk : Rd.k = k) (hRd : 0 < Rd.wE ∧ 0 < Rd.wR ∧ 0 < Rd.wJ ∧ 0 < Rd.wB)
    {d N : ℕ} (henc : Function.Injective enc) (hd : MinDist (LinearMap.range enc) d) (h2 : 2 * e < d)
    (hmca : MCA (LinearMap.range enc) e N)
    (βT βE βR βJ βB : ℝ≥0∞)
    (hT : ∀ Ev : (Q → E) → Prop, (PMF.uniformOfFintype (Fin wT → D)).toOuterMeasure {b | Ev (chT b)}
      ≤ (PMF.uniformOfFintype (Q → E)).toOuterMeasure {y | Ev y} * βT)
    (hE : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wE → D)).toOuterMeasure {b | Ev (Rd.chE b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βE)
    (hR : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wR → D)).toOuterMeasure {b | Ev (Rd.chR b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βR)
    (hJ : ∀ Ev : (Fin Rd.t → ι) → Prop, (PMF.uniformOfFintype (Fin Rd.wJ → D)).toOuterMeasure {b | Ev (Rd.chJ b)}
      ≤ (PMF.uniformOfFintype (Fin Rd.t → ι)).toOuterMeasure {y | Ev y} * βJ)
    (hB : ∀ Ev : (Option (Fin Rd.t × Bool) → E) → Prop,
      (PMF.uniformOfFintype (Fin Rd.wB → D)).toOuterMeasure {b | Ev (Rd.chB b)}
        ≤ (PMF.uniformOfFintype (Option (Fin Rd.t × Bool) → E)).toOuterMeasure {y | Ev y} * βB)
    (hasMsg : ℕ → Bool) (m₀ : M) (C : ChainEnc (PItem X M) Qh D)
    (q : ℕ) (A : OC Qh D (X × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ FirstSrcGood enc e (dat (A.run H).1).C (dat (A.run H).1).v (dat (A.run H).1).V
        ∧ chainAcceptsW (Rd.k + 3 + 1) (firstPathW wT Rd.w) (firstPathW_pos hwT (Rd.w_pos_all hRd)) hasMsg m₀
          (fun x τ (_ : Mf) => firstPathSt (bindSt enc e uw src upart dat wT chT d₀)
            (rungSt Rd (firstChildG enc e uw src upart dat wT chT d₀) (firstChildDat dat u wT chT d₀)) x τ)
          C H (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * firstNestErr E ι N e Rd.t βT βE βR βJ βB
        + ((1 : ℝ≥0∞) / Fintype.card E * βT + ((Rd.k + 3 : ℕ) : ℝ≥0∞) * rungErr E ι N 2 e Rd.t βE βR βJ βB)
        + collBound (q + ℓW (Rd.k + 3 + 1) (firstPathW wT Rd.w) + 1) D
        + collBound (q + ℓW (Rd.k + 3 + 1) (firstPathW wT Rd.w) + 1 + 1) D := by
  have h₁ := bind_rbrWide (M := M) enc e uw src upart dat wT chT d₀ βT hT
  have hOk : ∀ xp, (firstChildG (M := M) enc e uw src upart dat wT chT d₀ xp).Ok d N :=
    fun xp => firstRung_ok enc e _ _ uw src upart henc hd h2 hmca
  have h₂ := rung_rbrWide Rd (firstChildG enc e uw src upart dat wT chT d₀) (firstChildDat dat u wT chT d₀)
    (d := d) (B := N) (dg := 2) (e := e) hOk (fun _ => hRk.symm) (fun _ => le_rfl) (fun _ => rfl) βE βR βJ βB hE hR hJ hB
  refine first_path_sound hwT (Rd.w_pos_all hRd) h₁ h₂ (fun x r h => ?_)
    (Lg := fun x => FirstSrcGood enc e (dat x).C (dat x).v (dat x).V) (fun x hx => hx) hasMsg m₀ C q A hA
  rw [rungSt_nil] at h
  exact h

end FirstPath

/-! ## Numbers at the installed first rungs -/

section Numbers

open ZK60.Circuit (gP)

/-- **Each round of the composed first rung within `2^-106`** (the bind for up to `2^30` claims, the child at code
length `2^c`, `c ≤ 21`, with the column term within `2^-106`), the code's derivations' biases included. -/
theorem firstPathErr_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT c e : ℕ} (hw : wT ≤ 2 ^ 30)
    (hc1 : 1 ≤ c) (hc : c ≤ 21) (hcol : (2 ^ c - (e + 1)) ^ 275 * 2 ^ 106 ≤ 1 * (2 ^ c) ^ 275) :
    max ((1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT))
      (rungErr F (Fin (2 ^ c)) (2 ^ c) 2 e 275 (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1 (fp2Bias gP ^ (2 * (1 + 2 * 275))))
      ≤ (2⁻¹ : ℝ≥0∞) ^ 106 :=
  max_le (bind_err_le hF hw) (rungErr_code_le hF hc1 hc hcol)

/-- The query-free sum of a first rung with `k` fold rounds: `bindErr + (k + 3)·rungErr ≤ (k + 4)·2^-106`. -/
theorem firstPath_tot_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT c e : ℕ} (k : ℕ)
    (hw : wT ≤ 2 ^ 30) (hc1 : 1 ≤ c) (hc : c ≤ 21) (hcol : (2 ^ c - (e + 1)) ^ 275 * 2 ^ 106 ≤ 1 * (2 ^ c) ^ 275) :
    (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT)
        + ((k + 3 : ℕ) : ℝ≥0∞)
          * rungErr F (Fin (2 ^ c)) (2 ^ c) 2 e 275 (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
            (fp2Bias gP ^ (2 * (1 + 2 * 275)))
      ≤ ((k + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 := by
  calc (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT)
        + ((k + 3 : ℕ) : ℝ≥0∞)
          * rungErr F (Fin (2 ^ c)) (2 ^ c) 2 e 275 (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
            (fp2Bias gP ^ (2 * (1 + 2 * 275)))
      ≤ (2⁻¹ : ℝ≥0∞) ^ 106 + ((k + 3 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 :=
        add_le_add (bind_err_le hF hw) (mul_le_mul' le_rfl (rungErr_code_le hF hc1 hc hcol))
    _ = ((k + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 := by
        push_cast
        ring

/-- **The /2 block's first rung, query-free part**: 156 claims bound, 7 fold rounds, code `2^21`:
`bindErr + 10·rungErr ≤ 11·2^-106 ≈ 2^-102.54`. -/
theorem firstPathV2_tot_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT : ℕ} (hw : wT ≤ 2 ^ 30) :
    (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT)
        + ((7 + 3 : ℕ) : ℝ≥0∞)
          * rungErr F (Fin (2 ^ 21)) (2 ^ 21) 2 firstRungV2.radius 275 (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
            (fp2Bias gP ^ (2 * (1 + 2 * 275)))
      ≤ ((7 + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 :=
  firstPath_tot_le hF 7 hw (by norm_num) le_rfl firstRungV2_col_nat

/-- **J's source rung, query-free part**: 54 sites bound, 5 fold rounds, code `2^20`:
`bindErr + 8·rungErr ≤ 9·2^-106 ≈ 2^-102.83`. -/
theorem firstPathJ_tot_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT : ℕ} (hw : wT ≤ 2 ^ 30) :
    (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT)
        + ((5 + 3 : ℕ) : ℝ≥0∞)
          * rungErr F (Fin (2 ^ 20)) (2 ^ 20) 2 ZK60.J.sourceRung.radius 275 (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
            (fp2Bias gP ^ (2 * (1 + 2 * 275)))
      ≤ ((5 + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 :=
  firstPath_tot_le hF 5 hw (by norm_num) (by norm_num) jointSource_col_nat

/-- `11·2^-106 = 176/2^110`, as an upper bound. -/
theorem eleven_pow106_le : ((11 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 ≤ ((176 : ℕ) : ℝ≥0∞) / ((2 ^ 110 : ℕ) : ℝ≥0∞) := by
  rw [inv_two_pow_eq, show ((11 : ℕ) : ℝ≥0∞) = ((11 : ℕ) : ℝ≥0∞) / ((1 : ℕ) : ℝ≥0∞) by rw [Nat.cast_one, div_one],
    natCast_div_mul_div]
  exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)

/-- **One first rung meets the approved target for every `q`** (`T ≤ 2^76`): per query at most `2^-106`, query-free
at most `11·2^-106`, the collision terms at most `129/2^110`; together within `εsTarget q = q·2^-100 + 2^-100`. -/
theorem first_path_le_target {q T : ℕ} (hT : T ≤ 2 ^ 76) {εq εB : ℝ≥0∞} (hq : εq ≤ (2⁻¹ : ℝ≥0∞) ^ 106)
    (hB : εB ≤ ((11 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106) :
    (q : ℝ≥0∞) * εq + εB + collBound T Dg + collBound (T + 1) Dg ≤ εsTarget q := by
  rw [εsTarget, add_assoc, add_assoc]
  refine add_le_add (mul_le_mul' le_rfl (hq.trans ?_)) ?_
  · rw [inv_two_pow_eq, inv_two_pow_eq]
    exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)
  · refine (add_le_add (hB.trans eleven_pow106_le) (collBound_pair_le_129 hT)).trans ?_
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, inv_two_pow_eq]
    exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)

/-- **L18-2's single zone with a first rung in it**: W16R2's zone budget `εZone8B` (`FSPathBlock.lean`), one first
rung's `11·2^-106` and the collision terms (`T ≤ 2^76`) stay within `2^-100`: `(155 + 176 + 129)/2^110`. -/
theorem zone_with_first_le {T : ℕ} (hT : T ≤ 2 ^ 76) {εB : ℝ≥0∞}
    (hB : εB ≤ ((11 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106) :
    εZone8B + εB + collBound T Dg + collBound (T + 1) Dg ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
  rw [add_assoc]
  refine (add_le_add (add_le_add le_rfl (hB.trans eleven_pow106_le)) (collBound_pair_le_129 hT)).trans ?_
  rw [εZone8B, ENNReal.div_add_div_same, ENNReal.div_add_div_same, ← Nat.cast_add, ← Nat.cast_add, inv_two_pow_eq]
  exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)

end Numbers

end ZK60.B6b
