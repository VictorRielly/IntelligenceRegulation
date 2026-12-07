/-
Point-by-point exposure (route (b1), D110): the generic conditioning lemma.

The draws `Ω` of one receipt are the prover's coins and the oracle's answers. A point (an oracle query) EXPOSES a
coordinate of the draws when its query is injective in that coordinate with everything else fixed. WHICH coordinate a
point exposes may depend on earlier answers: a selector `σ : Ω → B1Lens Ω E` picks a lawful coordinate view
(`get` / `set`) at every draw. The one condition (`LineInv`) is that the selector does not read the coordinate it
selects: `σ` is constant along the selected line `e ↦ (σ ω).set ω e`.

* `B1Lens`: a lawful coordinate view (`get_set`, `set_get`, `set_set`); `coordLens` (one coordinate of a function).
* `b1Swap`, `b1Swap_involutive`: `(ω, e) ↦ ((σ ω).set ω e, (σ ω).get ω)` is an involution of `Ω × E` when the selector
  is line-invariant. This is the conditioning argument.
* **`b1_line_card`** (the conditioning lemma, counted): if every selected line meets an event in at most `m ω` points,
  then `#event · |E| ≤ Σ_ω m ω`.
* **`b1_fresh_uniform`** (the same, as a law): the selected coordinate is uniform and independent of the rest of the
  draws: `#{rest ∈ S ∧ get = e} · |E| = #{rest ∈ S}` for every set `S` of rests and every value `e`.
* Corollaries: `b1_hit_card` (`#{q = z} · |E| ≤ |Ω|`), `b1_hit_card_on` (the same inside a line-invariant class),
  `b1_pair_card` (an earlier point is constant along the selected line or always different from the later one:
  `#{q' = q} · |E| ≤ |Ω|`), `b1_mem_card` (a query set read off a line-invariant output: `#{q ∈ Z (g ω)} · |E| ≤ |Ω|·m`).
* Fixtures on `Fin 3 → Bool`: an adaptive selector (`toySel`, coordinate `1` or `2` chosen by coordinate `0`) meets
  the bound with a bad event of positive mass and bound `1/2` (`toy_hit`); failure fixtures: a selector that reads its
  own coordinate gives a biased "fresh" value (`toySelf_biased`), and a coordinate reused by an earlier point with the
  same format collides on every draw (`toyReuse_pair_gt`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ZKW16Step
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Exposure

open Finset
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- **A lawful coordinate view** of the draws `Ω` with values in `E`. -/
structure B1Lens (Ω E : Type) where
  get : Ω → E
  set : Ω → E → Ω
  get_set : ∀ ω e, get (set ω e) = e
  set_get : ∀ ω, set ω (get ω) = ω
  set_set : ∀ ω e e', set (set ω e) e' = set ω e'

/-- One coordinate of a function, as a lens. -/
def coordLens {J E : Type} [DecidableEq J] (j : J) : B1Lens (J → E) E where
  get ω := ω j
  set ω e := Function.update ω j e
  get_set ω e := Function.update_self j e ω
  set_get ω := Function.update_eq_self j ω
  set_set ω e e' := Function.update_idem e e' ω

variable {Ω E Q : Type}

/-- **The selector does not read its own coordinate**: it is constant along every selected line. -/
def LineInv (σ : Ω → B1Lens Ω E) : Prop := ∀ ω e, σ ((σ ω).set ω e) = σ ω

/-- **A point exposes the selected coordinate**: its query is injective along every selected line. -/
def Exposes (σ : Ω → B1Lens Ω E) (q : Ω → Q) : Prop :=
  ∀ ω e e', q ((σ ω).set ω e) = q ((σ ω).set ω e') → e = e'

/-- The resampling swap at the selected coordinate. -/
def b1Swap (σ : Ω → B1Lens Ω E) (p : Ω × E) : Ω × E := ((σ p.1).set p.1 p.2, (σ p.1).get p.1)

/-- **The conditioning step**: with a line-invariant selector the swap is an involution. -/
theorem b1Swap_involutive {σ : Ω → B1Lens Ω E} (hσ : LineInv σ) : Function.Involutive (b1Swap σ) := by
  rintro ⟨ω, e⟩
  simp only [b1Swap]
  rw [hσ ω e, (σ ω).set_set, (σ ω).set_get, (σ ω).get_set]

/-- A count on `Ω × E`, summed over the first component's fibres. -/
theorem card_filter_prod_fst [Fintype Ω] [Fintype E] (p : Ω × E → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ ω : Ω, (univ.filter (fun e : E => p (ω, e))).card := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl (fun ω _ => ?_)
  rw [card_filter]

/-- **The conditioning lemma, counted.** If the selector is line-invariant and every selected line meets the event `P`
in at most `m ω` points, then `#P · |E| ≤ Σ_ω m ω`. -/
theorem b1_line_card [Fintype Ω] [Fintype E] {σ : Ω → B1Lens Ω E} (hσ : LineInv σ)
    (P : Ω → Prop) [DecidablePred P] (m : Ω → ℕ)
    (hP : ∀ ω, (univ.filter (fun e : E => P ((σ ω).set ω e))).card ≤ m ω) :
    (univ.filter P).card * Fintype.card E ≤ ∑ ω : Ω, m ω := by
  have h1 : (univ.filter P).card * Fintype.card E = (univ.filter (fun p : Ω × E => P p.1)).card := by
    rw [card_filter_prod_fst, card_filter P, sum_mul]
    refine sum_congr rfl (fun ω _ => ?_)
    by_cases h : P ω <;> simp [h]
  have hinv := b1Swap_involutive hσ
  have h2 : (univ.filter (fun p : Ω × E => P p.1)).card
      = (univ.filter (fun p : Ω × E => P (b1Swap σ p).1)).card := by
    refine card_nbij' (b1Swap σ) (b1Swap σ) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [hinv p]
      exact hp
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact hp
    · intro p _
      exact hinv p
    · intro p _
      exact hinv p
  have h3 : (univ.filter (fun p : Ω × E => P (b1Swap σ p).1)).card
      = ∑ ω : Ω, (univ.filter (fun e : E => P ((σ ω).set ω e))).card := by
    rw [card_filter_prod_fst]
    rfl
  rw [h1, h2, h3]
  exact sum_le_sum (fun ω _ => hP ω)

/-- **The conditioning lemma, as a law**: the selected coordinate is uniform and independent of the rest of the draws.
For every set `S` of rests (`(σ ω).set ω e₀`) and every value `e`, `#{rest ∈ S ∧ get = e} · |E| = #{rest ∈ S}`. -/
theorem b1_fresh_uniform [Fintype Ω] [Fintype E] [DecidableEq E] {σ : Ω → B1Lens Ω E} (hσ : LineInv σ) (e₀ : E)
    (S : Ω → Prop) [DecidablePred S] (e : E) :
    (univ.filter (fun ω => S ((σ ω).set ω e₀) ∧ (σ ω).get ω = e)).card * Fintype.card E
      = (univ.filter (fun ω => S ((σ ω).set ω e₀))).card := by
  -- every fibre of the selected value has the same size
  have hfib : ∀ a b : E, (univ.filter (fun ω => S ((σ ω).set ω e₀) ∧ (σ ω).get ω = a)).card
      = (univ.filter (fun ω => S ((σ ω).set ω e₀) ∧ (σ ω).get ω = b)).card := by
    intro a b
    refine card_nbij' (fun ω => (σ ω).set ω b) (fun ω => (σ ω).set ω a) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      rw [hσ ω b, (σ ω).set_set, (σ ω).get_set]
      exact ⟨hω.1, rfl⟩
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      rw [hσ ω a, (σ ω).set_set, (σ ω).get_set]
      exact ⟨hω.1, rfl⟩
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      simp only
      rw [hσ ω b, (σ ω).set_set, ← hω.2, (σ ω).set_get]
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      simp only
      rw [hσ ω a, (σ ω).set_set, ← hω.2, (σ ω).set_get]
  have hsum : (univ.filter (fun ω => S ((σ ω).set ω e₀))).card
      = ∑ b : E, (univ.filter (fun ω => S ((σ ω).set ω e₀) ∧ (σ ω).get ω = b)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun ω => (σ ω).get ω) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
    refine sum_congr rfl (fun b _ => ?_)
    rw [filter_filter]
  rw [hsum, ← sum_congr rfl (fun b _ => hfib e b), sum_const, card_univ, smul_eq_mul, mul_comm]

/-- **One fixed query, inside a line-invariant class `A`**: if the point is injective along the selected lines through
`A`, then `#{q = z ∧ A} · |E| ≤ #A`. -/
theorem b1_hit_card_on [Fintype Ω] [Fintype E] [DecidableEq Q] {σ : Ω → B1Lens Ω E} (hσ : LineInv σ) (q : Ω → Q)
    (A : Ω → Prop) [DecidablePred A] (hA : ∀ ω e, A ((σ ω).set ω e) ↔ A ω)
    (hq : ∀ ω, A ω → ∀ e e', q ((σ ω).set ω e) = q ((σ ω).set ω e') → e = e') (z : Q) :
    (univ.filter (fun ω => q ω = z ∧ A ω)).card * Fintype.card E ≤ (univ.filter A).card := by
  have h := b1_line_card hσ (fun ω => q ω = z ∧ A ω) (fun ω => if A ω then 1 else 0) (fun ω => by
    by_cases hω : A ω
    · rw [ite_eq_left hω]
      refine card_le_one.mpr (fun a ha b hb => ?_)
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact hq ω hω a b (ha.1.trans hb.1.symm)
    · rw [ite_eq_right hω]
      refine Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun e _ he => ?_)))
      exact hω ((hA ω e).mp he.2))
  rw [card_filter A]
  convert h using 2

/-- **One fixed query**: an exposing point hits a fixed query on at most a `1/|E|` fraction of the draws. -/
theorem b1_hit_card [Fintype Ω] [Fintype E] [DecidableEq Q] {σ : Ω → B1Lens Ω E} (hσ : LineInv σ) {q : Ω → Q}
    (hq : Exposes σ q) (z : Q) :
    (univ.filter (fun ω => q ω = z)).card * Fintype.card E ≤ Fintype.card Ω := by
  have h := b1_line_card hσ (fun ω => q ω = z) (fun _ => 1) (fun ω => by
    refine card_le_one.mpr (fun a ha b hb => ?_)
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact hq ω a b (ha.trans hb.symm))
  rw [sum_const, card_univ, smul_eq_mul, mul_one] at h
  convert h using 3

/-- **A pair**: if, along the later point's selected line, the earlier point is constant or always different from the
later one, the two collide on at most a `1/|E|` fraction of the draws. -/
theorem b1_pair_card [Fintype Ω] [Fintype E] [DecidableEq Q] {σ : Ω → B1Lens Ω E} (hσ : LineInv σ) {q : Ω → Q}
    (hq : Exposes σ q) (q' : Ω → Q)
    (hsep : ∀ ω, (∀ e, q' ((σ ω).set ω e) = q' ω) ∨ (∀ e, q' ((σ ω).set ω e) ≠ q ((σ ω).set ω e))) :
    (univ.filter (fun ω => q' ω = q ω)).card * Fintype.card E ≤ Fintype.card Ω := by
  have h := b1_line_card hσ (fun ω => q' ω = q ω) (fun _ => 1) (fun ω => by
    rcases hsep ω with hc | hd
    · refine card_le_one.mpr (fun a ha b hb => ?_)
      simp only [mem_filter, mem_univ, true_and] at ha hb
      rw [hc a] at ha
      rw [hc b] at hb
      exact hq ω a b (ha.symm.trans hb)
    · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun e _ he => hd e he))]
      exact Nat.zero_le _)
  rw [sum_const, card_univ, smul_eq_mul, mul_one] at h
  convert h using 3

/-- **A query set read off a line-invariant output**: if `g` is constant along the selected lines and every `Z o` has
at most `m` queries, an exposing point lands in `Z (g ω)` on at most an `m/|E|` fraction of the draws. -/
theorem b1_mem_card {O : Type} [Fintype Ω] [Fintype E] [DecidableEq Q] {σ : Ω → B1Lens Ω E} (hσ : LineInv σ)
    {q : Ω → Q} (hq : Exposes σ q) (g : Ω → O) (hg : ∀ ω e, g ((σ ω).set ω e) = g ω)
    (Z : O → Finset Q) (m : ℕ) (hZ : ∀ o, (Z o).card ≤ m) :
    (univ.filter (fun ω => q ω ∈ Z (g ω))).card * Fintype.card E ≤ Fintype.card Ω * m := by
  have h := b1_line_card hσ (fun ω => q ω ∈ Z (g ω)) (fun _ => m) (fun ω => by
    refine (card_le_card_of_injOn (fun e => q ((σ ω).set ω e)) (t := Z (g ω)) ?_ ?_).trans (hZ (g ω))
    · intro e he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
      rw [hg ω e] at he
      exact he
    · intro a _ b _ hab
      exact hq ω a b hab)
  rw [sum_const, card_univ, smul_eq_mul] at h
  convert h using 3

/-! ## Fixtures on `Fin 3 → Bool` -/

/-- An adaptive selector: coordinate `1` when coordinate `0` is set, else coordinate `2`. -/
def toySel (ω : Fin 3 → Bool) : B1Lens (Fin 3 → Bool) Bool := coordLens (if ω 0 then 1 else 2)

/-- The point: the selector's input and the selected value. -/
def toyQ (ω : Fin 3 → Bool) : Bool × Bool := (ω 0, ω (if ω 0 then 1 else 2))

theorem toySel_lineInv : LineInv toySel := by
  intro ω e
  by_cases h : ω 0 = true
  · simp [toySel, coordLens, h]
  · simp [toySel, coordLens, h]

theorem toyQ_exposes : Exposes toySel toyQ := by
  unfold Exposes toySel toyQ coordLens
  decide

/-- **Non-vacuity of the conditioning lemma**: the adaptive toy point hits `(true, true)` on `2` of `8` draws
(positive mass) and the lemma bounds it by `8 / 2` (a probability of `1/2 < 1`). -/
theorem toy_hit :
    0 < (univ.filter (fun ω : Fin 3 → Bool => toyQ ω = (true, true))).card ∧
      (univ.filter (fun ω : Fin 3 → Bool => toyQ ω = (true, true))).card * Fintype.card Bool
        ≤ Fintype.card (Fin 3 → Bool) ∧
      Fintype.card (Fin 3 → Bool) < Fintype.card (Fin 3 → Bool) * Fintype.card Bool := by
  refine ⟨?_, b1_hit_card toySel_lineInv toyQ_exposes (true, true), ?_⟩
  · unfold toyQ
    decide
  · decide

/-- Failure fixture (conditioning): a selector that reads its own coordinate (coordinate `0` when it is set, else
coordinate `1`). It is not line-invariant, and the "fresh" value it selects is biased: it is `true` on `6` of `8`
draws, not `4`. -/
def toySelf (ω : Fin 3 → Bool) : B1Lens (Fin 3 → Bool) Bool := coordLens (if ω 0 then 0 else 1)

theorem toySelf_biased :
    ¬ LineInv toySelf ∧
      (univ.filter (fun ω : Fin 3 → Bool => (toySelf ω).get ω = true)).card * Fintype.card Bool
        ≠ Fintype.card (Fin 3 → Bool) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg (fun L : B1Lens (Fin 3 → Bool) Bool => L.get (fun i => decide (i = 0)))
      (h (fun _ => true) false)
    revert h1
    unfold toySelf coordLens
    decide
  · unfold toySelf coordLens
    decide

/-- Failure fixture (reuse): the earlier point reads the coordinate the later one exposes, with the same format.
Neither branch of `b1_pair_card`'s premise holds and the pair collides on every draw: `8 · 2 > 8`. -/
def toyReuseQ (ω : Fin 3 → Bool) : Bool := ω 0

theorem toyReuse_pair_gt :
    ¬ (∀ ω : Fin 3 → Bool, (∀ e, toyReuseQ ((coordLens (E := Bool) (0 : Fin 3)).set ω e) = toyReuseQ ω) ∨
        (∀ e, toyReuseQ ((coordLens (E := Bool) (0 : Fin 3)).set ω e)
          ≠ toyReuseQ ((coordLens (E := Bool) (0 : Fin 3)).set ω e))) ∧
      Fintype.card (Fin 3 → Bool)
        < (univ.filter (fun ω : Fin 3 → Bool => toyReuseQ ω = toyReuseQ ω)).card * Fintype.card Bool := by
  refine ⟨fun h => ?_, ?_⟩
  · revert h
    unfold toyReuseQ coordLens
    decide
  · decide

/-- **Non-vacuity**: the adaptive toy selector and point meet the premises of `b1_hit_card`, and the bound holds
with a bad event of positive mass and a bound strictly below `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := LineInv toySel ∧ Exposes toySel toyQ
  honestAccepts _ :=
    0 < (univ.filter (fun ω : Fin 3 → Bool => toyQ ω = (true, true))).card ∧
      (univ.filter (fun ω : Fin 3 → Bool => toyQ ω = (true, true))).card * Fintype.card Bool
        ≤ Fintype.card (Fin 3 → Bool) ∧
      Fintype.card (Fin 3 → Bool) < Fintype.card (Fin 3 → Bool) * Fintype.card Bool

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨toySel_lineInv, toyQ_exposes⟩, toy_hit⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1Exposure
