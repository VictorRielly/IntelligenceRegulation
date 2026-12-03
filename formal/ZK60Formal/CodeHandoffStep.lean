/-
D63, ruling D98, the first rung MILESTONE 11, item (e) restated: **the hand-off composition on the step-local code-chain
theorem** (`CountW16ChainStep.lean`). `CodeHandoff.lean`'s `fs_code_handoff_log_pos` with its stability premises asked
only on the prefixes of a logged chain and of that chain and one step, so that the receiver (the first rung's child) may
read the log at a point fixed inside its own window (the W2 message at the W2 root's absorption). Generic (D102).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.CodeHandoff
import ZK60Formal.CountW16ChainStep

set_option autoImplicit false

namespace ZK60.Exec

open ZK60.Sound
open scoped ENNReal

section HandoffStep

variable {D : Type} [Fintype D] [Nonempty D] [DecidableEq D] {Q It' : Type} [Fintype Q] [DecidableEq Q]

/-- **Two log-reading sub-protocols with a hand-off on the code's chain, with the per-position count, the stability
premise step-local** (`fs_code_chain_sound_sched_log_pos_step`): each sub-protocol's statement is frozen on the
prefixes of a logged chain and of that chain and one step. -/
theorem fs_code_handoff_log_pos_step (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (c₁ c₂ : List (Q × D) → CSub D)
    (a₁ a₂ : ℕ) (ha₁ : ∀ P, (c₁ P).a = a₁) (ha₂ : ∀ P, (c₂ P).a = a₂) (ha : a₁ ≤ a₂) (sk₁ sk₂ : CSk)
    (hsk₁ : ∀ P, (c₁ P).sk = sk₁) (hsk₂ : ∀ P, (c₂ P).sk = sk₂) (εmax : ℝ≥0∞)
    (hR₁ : ∀ P, RbrWide (c₁ P).R.n (c₁ P).R.w (c₁ P).St (c₁ P).ε)
    (hR₂ : ∀ P, RbrWide (c₂ P).R.n (c₂ P).R.w (c₂ P).St (c₂ P).ε)
    (hε₁ : ∀ P, (c₁ P).ε ≤ εmax) (hε₂ : ∀ P, (c₂ P).ε ≤ εmax)
    (C : ChainEnc It' Q D) (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (s : ℕ) (hs₁ : s < a₁) (hhd : ∀ o, (((heads o).take s).flatMap S.items).length ≤ s)
    (hrd₁ : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ L : List (TItem × D), ((∃ j, L = (τ.map (toTE toT)).take j)
          ∨ ∃ (it : It') (ds : List D) (j : ℕ), L = ((τ ++ S.ents it ds).map (toTE toT)).take j) →
          (rdAlive W (c₁ P) L ↔ rdAlive W (c₁ P') L))
    (hrd₂ : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ L : List (TItem × D), ((∃ j, L = (τ.map (toTE toT)).take j)
          ∨ ∃ (it : It') (ds : List D) (j : ℕ), L = ((τ ++ S.ents it ds).map (toTE toT)).take j) →
          (rdAlive W (c₂ P) L ↔ rdAlive W (c₂ P') L))
    -- the receiver's START claim (its statement read off the header, no round read) is frozen
    (hst0 : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ L : List (TItem × D), ((c₂ P).St (L.take a₂) [] ↔ (c₂ P').St (L.take a₂) []))
    (hRn₁ : ∀ P P', (c₁ P).R = (c₁ P').R) (hRn₂ : ∀ P P', (c₂ P).R = (c₂ P').R)
    -- the hand-off: the receiver's start claim true makes the sender alive at the end
    (hhand : ∀ P (τ : List (TItem × D)), a₂ ≤ τ.length → tRem W (τ.take a₂) = some 0 →
      (c₂ P).St (τ.take a₂) [] → rdAlive W (c₁ P) τ)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => a₂ ≤ (cChain C toT S H (heads (A.run H))).length
        ∧ tRem W ((cChain C toT S H (heads (A.run H))).take a₁) = some 0
        ∧ tRem W ((cChain C toT S H (heads (A.run H))).take a₂) = some 0
        ∧ ¬ (c₁ ((C.stepRun S heads A).runLog H).2).St ((cChain C toT S H (heads (A.run H))).take a₁) []
        ∧ rdAlive W (c₂ ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q : ℝ≥0∞) * εmax + ([sk₁, sk₂].map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum
        + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  have hmain := fs_code_chain_sound_sched_log_pos_step W hW (fun P => handCs W (c₁ P) (c₂ P)) [sk₁, sk₂]
    (fun P => by rw [← hsk₁ P, ← hsk₂ P]; try rfl) εmax
    (fun P c hc => by
      simp only [handCs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hR₁ P
      · exact hR₂ P)
    (fun P c hc => by
      simp only [handCs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hε₁ P
      · exact hε₂ P)
    (fun P => handCs_frame W (c₁ P) (c₂ P)) C toT S hS heads ℓ hℓ s
    (fun P c hc => by
      simp only [handCs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · show s < (c₁ P).a
        rw [ha₁]; exact hs₁
      · show s < (c₂ P).a
        rw [ha₂]; omega) hhd
    (fun H P P' τ qs hc hl hq hpre hans => by
      have key : ∀ L : List (TItem × D), ((∃ j, L = (τ.map (toTE toT)).take j)
          ∨ ∃ (it : It') (ds : List D) (j : ℕ), L = ((τ ++ S.ents it ds).map (toTE toT)).take j) →
          (allSt W (handCs W (c₁ P) (c₂ P)) L ↔ allSt W (handCs W (c₁ P') (c₂ P')) L) := by
        intro L hLp
        rw [handCs, handCs, allSt_pair, allSt_pair]
        have r₁ := hrd₁ H P P' τ qs hc hl hq hpre hans L hLp
        have r₂ := hrd₂ H P P' τ qs hc hl hq hpre hans L hLp
        have z := hst0 H P P' τ qs hc hl hq hpre hans L
        refine and_congr ?_ ?_
        · show (L.length < (c₁ P).a ∨ rdAlive W (c₁ P) L ∨ handRel W (c₂ P).a (c₂ P).St L)
            ↔ (L.length < (c₁ P').a ∨ rdAlive W (c₁ P') L ∨ handRel W (c₂ P').a (c₂ P').St L)
          unfold handRel
          rw [ha₁, ha₁, ha₂, ha₂]
          exact or_congr Iff.rfl (or_congr r₁ (and_congr Iff.rfl (and_congr Iff.rfl (not_congr z))))
        · show (L.length < (c₂ P).a ∨ rdAlive W (c₂ P) L ∨ False)
            ↔ (L.length < (c₂ P').a ∨ rdAlive W (c₂ P') L ∨ False)
          rw [ha₂, ha₂]
          exact or_congr Iff.rfl (or_congr r₂ Iff.rfl)
      exact ⟨fun j => key _ (Or.inl ⟨j, rfl⟩), fun it ds j => key _ (Or.inr ⟨it, ds, j, rfl⟩)⟩) q A hA
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  obtain ⟨hlen, ht₁, ht₂, hS₁, hal₂⟩ := hH
  set P := ((C.stepRun S heads A).runLog H).2
  set ch := cChain C toT S H (heads (A.run H))
  refine ⟨⟨0, withRel (c₁ P) (handRel W (c₂ P).a (c₂ P).St), rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show (c₁ P).a ≤ ch.length
    rw [ha₁]; omega
  · show tRem W (ch.take (c₁ P).a) = some 0
    rw [ha₁]; exact ht₁
  · show ¬ (c₁ P).St (ch.take (c₁ P).a) []
    rw [ha₁]; exact hS₁
  · rintro ⟨hlt, -, -⟩
    simp only [withRel, List.length_take, ha₁, ha₂] at hlt
    omega
  · show allSt W (handCs W (c₁ P) (c₂ P)) ch
    rw [handCs, allSt_pair]
    refine ⟨?_, Or.inr (Or.inl hal₂)⟩
    by_cases hS₂ : (c₂ P).St (ch.take a₂) []
    · exact Or.inr (Or.inl (hhand P ch hlen ht₂ hS₂))
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · rw [ha₂]
        rcases Nat.lt_or_eq_of_le hlen with h | h
        · exact h
        · exfalso
          have := ((rdAlive_at_start W (c₂ P) ch (by rw [ha₂]; exact h.symm)).mp hal₂).2
          rw [ha₂] at this
          exact hS₂ this
      · rw [ha₂]; exact ht₂
      · rw [ha₂]; exact hS₂

end HandoffStep

end ZK60.Exec
