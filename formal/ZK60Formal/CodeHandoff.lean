/-
D63, ruling D98, the first rung MILESTONE 6, item (e) of Audit J, the composition step: **two sub-protocols on the
code's chain with a hand-off** (a claim passed from the first to the second), under Fiat–Shamir with log-reading
sub-protocols and the per-position count. Generic (D102): any chain encoding, any steps, any two sub-protocols.

**The hand-off.** The first sub-protocol `c₁` (window `a₁`; the first rung's bind) ends with a claim; the second `c₂`
(window `a₂ ≥ a₁`; the bind's child) starts with that claim (`c₂.St hdr []`, its statement read off the header). In
L8's schedule (`ExecComposeFS.lean`) a sub-protocol whose doom is handed on is RELEASED (`rel`), and `frame` asks that
a release happen only when a later sub-protocol is doomed. Here `c₁` is released (`handRel`) once the chain is past
`a₂` at a step's end with `c₂`'s start claim false; `c₂` is never released.
* `handRel`, `withRel`, `handCs`: the release and the two-element schedule.
* **`handCs_frame`**: the `hframe` premise holds for EVERY pair: a step that releases `c₁` either crosses `a₂` inside
  the step (impossible at a step's end: `tRem_stE_take`), or starts at `a₂` (then `c₂` is doomed: its start claim is
  false and it has read nothing), or starts past `a₂` (then `c₁` was already released).
* `allSt_pair`, `handCs_stab`: the two-element `allSt`, and its stability from each sub-protocol's.
* **`fs_code_handoff_log_pos`**: let `c₁ P`, `c₂ P` be log-reading sub-protocols (windows `a₁ ≤ a₂`, after the first
  `s` entries; skeletons independent of the log; round-by-round sound; their statements frozen once the chain's first
  `s` entries are logged), and let the hand-off hold (`hhand`: `c₂`'s start claim true at the chain's `a₂` prefix
  makes `c₁` alive at the end). Then a `q`-query prover makes `c₁` enter its window with a FALSE claim while `c₂` is
  alive at the end with probability at most `q·εmax + (n₁·ε₁ + n₂·ε₂) + collBound T + collBound (T + 1)`,
  `T = q + ℓ + 1` (`fs_code_chain_sound_sched_log_pos`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.CountW16Chain
import ZK60Formal.ExtractW16Open

set_option autoImplicit false

namespace ZK60.Exec

open ZK60.Sound
open scoped ENNReal

section Handoff

variable {D : Type}

/-- **The hand-off release**: past `a₂`, at a step's end there, with the receiver's start claim false. -/
def handRel (W : UInt64 → ℕ) (a₂ : ℕ) (S₂ : List (TItem × D) → List (List UInt8 × List D) → Prop)
    (τ : List (TItem × D)) : Prop :=
  a₂ < τ.length ∧ tRem W (τ.take a₂) = some 0 ∧ ¬ S₂ (τ.take a₂) []

/-- A sub-protocol with its release replaced. -/
def withRel (c : CSub D) (r : List (TItem × D) → Prop) : CSub D := { c with rel := r }

/-- **The hand-off schedule**: the sender, released by `handRel`, then the receiver, never released. -/
def handCs (W : UInt64 → ℕ) (c₁ c₂ : CSub D) : List (CSub D) :=
  [withRel c₁ (handRel W c₂.a c₂.St), withRel c₂ (fun _ => False)]

theorem allSt_pair (W : UInt64 → ℕ) (c₁ c₂ : CSub D) (τ : List (TItem × D)) :
    allSt W [c₁, c₂] τ ↔ subSt W c₁ τ ∧ subSt W c₂ τ := by
  constructor
  · intro h
    exact ⟨h 0 c₁ rfl, h 1 c₂ rfl⟩
  · rintro ⟨h1, h2⟩ k c hc
    rcases k with _ | _ | k
    · cases hc
      exact h1
    · cases hc
      exact h2
    · simp at hc

/-- The receiver read at its window start, having read nothing: alive exactly when its start claim holds. -/
theorem rdAlive_at_start (W : UInt64 → ℕ) (c : CSub D) (τ : List (TItem × D)) (hl : τ.length = c.a) :
    rdAlive W c τ ↔ tRem W (τ.take c.a) = some 0 ∧ c.St (τ.take c.a) [] := by
  unfold rdAlive
  rw [List.drop_eq_nil_of_le (by omega)]
  rfl

/-- **The hand-off schedule meets `frame`**, for every pair. -/
theorem handCs_frame (W : UInt64 → ℕ) (c₁ c₂ : CSub D) :
    ∀ (k : ℕ) (c : CSub D) (τ : List (TItem × D)) (h : TItem) (ks : List UInt64) (ds : List D),
      (handCs W c₁ c₂)[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h → ds.length = ks.length + 1 →
      ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) →
        ∃ k' c', k < k' ∧ (handCs W c₁ c₂)[k']? = some c' ∧ ¬ subSt W c' τ := by
  intro k c τ h ks ds hc hτ hk hd hns hrel
  rcases k with _ | _ | k
  · -- the sender
    simp only [handCs, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    obtain ⟨hlt, htr, hS⟩ := hrel
    have hnrel : ¬ handRel W c₂.a c₂.St τ := fun h' => hns (Or.inr (Or.inr h'))
    have hlen : (stE h ks ds).length = ks.length + 1 := by
      simp [stE, List.length_zip, hd]
    rcases lt_trichotomy c₂.a τ.length with h1 | h1 | h1
    · -- past `a₂` already: the sender was released before the step
      exfalso
      apply hnrel
      have ht : (τ ++ stE h ks ds).take c₂.a = τ.take c₂.a := List.take_append_of_le_length h1.le
      rw [ht] at htr hS
      exact ⟨h1, htr, hS⟩
    · -- at `a₂`: the receiver is doomed
      refine ⟨1, withRel c₂ (fun _ => False), Nat.zero_lt_one, rfl, ?_⟩
      have ht : (τ ++ stE h ks ds).take c₂.a = τ.take c₂.a := List.take_append_of_le_length h1.le
      rw [ht] at hS
      rintro (h2 | h2 | h2)
      · exact absurd h2 (by show ¬ τ.length < c₂.a; omega)
      · exact hS ((rdAlive_at_start W (withRel c₂ (fun _ => False)) τ h1.symm).mp h2).2
      · exact h2
    · -- inside the step: not a step's end
      exfalso
      simp only [List.length_append, hlen] at hlt
      have ht : (τ ++ stE h ks ds).take c₂.a = τ ++ (stE h ks ds).take (c₂.a - τ.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [ht] at htr
      exact tRem_stE_take W hτ h ks ds hk hd (c₂.a - τ.length) (by omega) (by omega) htr
  · -- the receiver is never released
    simp only [handCs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    exact False.elim hrel
  · simp [handCs] at hc

variable [Fintype D] [Nonempty D] [DecidableEq D] {Q It' : Type} [Fintype Q] [DecidableEq Q]

/-- **Two log-reading sub-protocols with a hand-off on the code's chain, with the per-position count.** -/
theorem fs_code_handoff_log_pos (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (c₁ c₂ : List (Q × D) → CSub D)
    (a₁ a₂ : ℕ) (ha₁ : ∀ P, (c₁ P).a = a₁) (ha₂ : ∀ P, (c₂ P).a = a₂) (ha : a₁ ≤ a₂) (sk₁ sk₂ : CSk)
    (hsk₁ : ∀ P, (c₁ P).sk = sk₁) (hsk₂ : ∀ P, (c₂ P).sk = sk₂) (εmax : ℝ≥0∞)
    (hR₁ : ∀ P, RbrWide (c₁ P).R.n (c₁ P).R.w (c₁ P).St (c₁ P).ε)
    (hR₂ : ∀ P, RbrWide (c₂ P).R.n (c₂ P).R.w (c₂ P).St (c₂ P).ε)
    (hε₁ : ∀ P, (c₁ P).ε ≤ εmax) (hε₂ : ∀ P, (c₂ P).ε ≤ εmax)
    (C : ChainEnc It' Q D) (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (s : ℕ) (hs₁ : s < a₁) (hhd : ∀ o, (((heads o).take s).flatMap S.items).length ≤ s)
    (hstab₁ : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ ext : List (TItem × D), (c₁ P).St ((τ.map (toTE toT) ++ ext).take a₁)
          = (c₁ P').St ((τ.map (toTE toT) ++ ext).take a₁))
    (hstab₂ : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ ext : List (TItem × D), (c₂ P).St ((τ.map (toTE toT) ++ ext).take a₂)
          = (c₂ P').St ((τ.map (toTE toT) ++ ext).take a₂))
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
  have hmain := fs_code_chain_sound_sched_log_pos W hW (fun P => handCs W (c₁ P) (c₂ P)) [sk₁, sk₂]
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
    (fun H P P' τ qs hc hl hq hpre hans ext => by
      rw [handCs, handCs, allSt_pair, allSt_pair]
      have e₁ := hstab₁ H P P' τ qs hc hl hq hpre hans ext
      have e₂ := hstab₂ H P P' τ qs hc hl hq hpre hans ext
      refine and_congr ?_ ?_
      · refine subSt_congr W _ _ _ (by simp only [withRel, ha₁]) (hRn₁ P P') ?_ ?_
        · simp only [withRel, handRel, ha₂, e₂]
        · simp only [withRel, ha₁, e₁]
      · refine subSt_congr W _ _ _ (by simp only [withRel, ha₂]) (hRn₂ P P') Iff.rfl ?_
        simp only [withRel, ha₂, e₂]) q A hA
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

end Handoff

end ZK60.Exec
