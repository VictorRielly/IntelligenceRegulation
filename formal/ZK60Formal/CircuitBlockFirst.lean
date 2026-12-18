/-
D114, limit 6: **the softmax selector at the FIRST live maximum**.

`SoftmaxRowRel` asks for a selector that marks one column attaining the row maximum. On a tie, and for a row whose live
scores are all `-127` also at a masked column, more than one selector satisfies it. The code marks the first live maximum
(`witness_accuracy.rs:786`, `:873`). This file shows that every solution can be moved there with only the selector changed:

* `softmaxRow_first`: one softmax row;
* `SelFirst w`: in every row of `w` the selector marks the first live maximum of the committed scores;
* **`blockSat_first`**: a satisfiable block has a solution with `SelFirst`;
* `SelFirst.later_tie_zero`: under `SelFirst` a column tied with an earlier live one is never marked.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.CircuitBlock

set_option autoImplicit false

namespace ZK60.Block

open ZK60 ZK60.Model ZK60.Circuit

/-- Any solution of one softmax row can be moved to the FIRST LIVE maximum, changing only the selector. -/
theorem softmaxRow_first {T : ℕ} (fp wrho : ℕ) (exp : ℤ → ℤ) (t : Fin T) (s : Fin T → ℤ)
    (hs : ∀ j, -127 ≤ s j ∧ s j ≤ 127) (s8 : Fin T → GF) (hs8 : ∀ j, s8 j = (s j : GF)) (mx sum : GF)
    (zsel e P : Fin T → GF) (h : SoftmaxRowRel fp wrho exp t s8 mx sum zsel e P) :
    ∃ k : Fin T, k ≤ t ∧ (∀ j, j ≤ t → s j ≤ s k) ∧ (∀ j, j < k → s j < s k)
      ∧ SoftmaxRowRel fp wrho exp t s8 mx sum (zselOf k) e P := by
  obtain ⟨hexp, -, hc1, hsum, hz, hdiv⟩ := h
  have hsm : ∀ j, -127 ≤ smOf t s j ∧ smOf t s j ≤ 127 := by
    intro j
    unfold smOf maskScore
    by_cases hj : j ≤ t
    · rw [ite_eq_left hj]; exact hs j
    · rw [ite_eq_right hj]; constructor <;> norm_num
  choose ii hii0 hii1 hiiδ hiie using fun j => (expQuery_iff exp _ _).mp (hexp j)
  have hδ : ∀ j, mx - ((smOf t s j : ℤ) : GF) = ((ii j : ℤ) : GF) := fun j => by
    rw [← delta_eq t j s s8 (hs8 j) mx]; exact hiiδ j
  have hzδ : ∀ j, zsel j * (mx - ((smOf t s j : ℤ) : GF)) = 0 := fun j => by
    rw [← delta_eq t j s s8 (hs8 j) mx]; exact hc1 j
  obtain ⟨j0, hmax, hmx, -⟩ := rowmax_gf (smOf t s) hsm mx ii (fun j => ⟨hii0 j, hii1 j⟩) hδ zsel hz hzδ
  have hlive : ∀ j, j ≤ t → smOf t s j = s j := fun j hj => by unfold smOf; rw [ite_eq_left hj]
  have hle : ∀ j, j ≤ t → s j ≤ smOf t s j0 := fun j hj => by rw [← hlive j hj]; exact hmax j
  have hatt : ∃ j, j ≤ t ∧ s j = smOf t s j0 := by
    by_cases hj0 : j0 ≤ t
    · exact ⟨j0, hj0, (hlive j0 hj0).symm⟩
    · have hm : smOf t s j0 = -127 := by unfold smOf maskScore; rw [ite_eq_right hj0]
      exact ⟨t, le_rfl, le_antisymm (hle t le_rfl) (by rw [hm]; exact (hs t).1)⟩
  have hne : (Finset.univ.filter fun j : Fin T => j ≤ t ∧ s j = smOf t s j0).Nonempty := by
    obtain ⟨j, hj⟩ := hatt
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨hkt, hkm⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hkmin : ∀ j, j ≤ t → s j = smOf t s j0 → (Finset.univ.filter fun j : Fin T => j ≤ t ∧ s j = smOf t s j0).min' hne ≤ j :=
    fun j h1 h2 => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  generalize (Finset.univ.filter fun j : Fin T => j ≤ t ∧ s j = smOf t s j0).min' hne = k at hkt hkm hkmin
  refine ⟨k, hkt, fun j hj => hkm ▸ hle j hj, fun j hj => ?_, hexp, ?_, ?_, hsum, ?_, hdiv⟩
  · have hjt : j ≤ t := le_trans hj.le hkt
    refine lt_of_le_of_ne (hkm ▸ hle j hjt) fun he => ?_
    exact absurd (hkmin j hjt (he.trans hkm)) (not_le.mpr hj)
  · intro j
    unfold zselOf
    by_cases hj : j = k
    · rw [ite_eq_left hj]; ring
    · rw [ite_eq_right hj]; ring
  · intro j
    rw [delta_eq t j s s8 (hs8 j)]
    unfold zselOf
    by_cases hj : j = k
    · rw [ite_eq_left hj, hj, hlive k hkt, hkm, hmx]; ring
    · rw [ite_eq_right hj]; ring
  · simp [zselOf]

variable {S : BlockShape}

/-- **The selector marks the first live maximum** in every softmax row: with `s` the integer scores behind `S8`, the marked
column `k` is live, no live column is larger, every earlier one is smaller, and the selector is the indicator of `k`. -/
def SelFirst (w : BlockWit S) : Prop :=
  ∃ s : Fin S.H × S.Tok × S.Tok → ℤ, (∀ p, (-127 ≤ s p ∧ s p ≤ 127) ∧ w.S8 p = (s p : GF)) ∧
    ∀ r : Fin S.H × S.Tok, ∃ k : S.Tok, k ≤ r.2 ∧ (∀ j, j ≤ r.2 → s (r.1, r.2, j) ≤ s (r.1, r.2, k))
      ∧ (∀ j, j < k → s (r.1, r.2, j) < s (r.1, r.2, k)) ∧ ∀ j, w.ZSEL (r.1, r.2, j) = zselOf k j

/-- **A satisfiable block has a solution whose selector marks the first live maximum in every row.** Only `ZSEL` changes. -/
theorem blockSat_first (P : BlockPublic S) (X X2 : S.Pos → GF) (w : BlockWit S) (h : BlockSat P X X2 w) :
    ∃ w' : BlockWit S, BlockSat P X X2 w' ∧ SelFirst w' := by
  have hw : ∀ p, ∃ q : ℤ, -127 ≤ q ∧ q ≤ 127 ∧ w.S8 p = (q : GF) := fun p => by
    obtain ⟨R, -, hp, -⟩ := h.score p
    exact (wordS8_iff _).mp hp
  choose s hs0 hs1 hs8 using hw
  choose k hkt hkm hkf hrel using fun r : Fin S.H × S.Tok =>
    softmaxRow_first S.fp S.wrho P.exp r.2 (fun j => s (r.1, r.2, j)) (fun j => ⟨hs0 _, hs1 _⟩)
      (fun j => w.S8 (r.1, r.2, j)) (fun j => hs8 _) (w.MX r) (w.SUM r) _ _ _ (h.softmax r)
  exact ⟨{ w with ZSEL := fun p => zselOf (k (p.1, p.2.1)) p.2.2 },
    ⟨h.inX, h.normA, h.q, h.k, h.v, h.qr, h.kr, h.score, hrel, h.pv, h.ao, h.res1, h.normM, h.gate, h.up, h.prod,
      h.down, h.res2⟩,
    s, fun p => ⟨⟨hs0 p, hs1 p⟩, hs8 p⟩, fun r => ⟨k r, hkt r, hkm r, hkf r, fun _ => rfl⟩⟩

/-- **The later of two tied columns is not marked**: the committed scores of columns `i < j` are equal, so the selector is
`0` at `j`. -/
theorem SelFirst.later_tie_zero {w : BlockWit S} (h : SelFirst w) (a : Fin S.H) (t i j : S.Tok) (hij : i < j)
    (he : w.S8 (a, t, i) = w.S8 (a, t, j)) : w.ZSEL (a, t, j) = 0 := by
  obtain ⟨s, hs, hr⟩ := h
  obtain ⟨k, -, -, hf, hz⟩ := hr (a, t)
  rw [hz j]
  unfold zselOf
  by_cases hj : j = k
  · exfalso
    have h1 := hf i (hj ▸ hij)
    have h2 : s (a, t, i) = s (a, t, j) := by
      rw [(hs _).2, (hs _).2] at he
      have b1 := (hs (a, t, i)).1
      have b2 := (hs (a, t, j)).1
      exact int_eq_of_cast_eq he (by rw [gP_int]; linarith [b1.1, b2.2]) (by rw [gP_int]; linarith [b1.2, b2.1])
    rw [← hj] at h1
    exact absurd h2 (ne_of_lt h1)
  · exact ite_eq_right hj

end ZK60.Block
