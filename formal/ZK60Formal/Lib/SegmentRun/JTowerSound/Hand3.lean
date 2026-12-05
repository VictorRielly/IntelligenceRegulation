/-
D102 step 7, lane J7 tower soundness, fix (E) step E1 (Neon ruling 2026-12-05T03:35:30Z): **three log-reading
sub-protocols with two hand-offs on the code's chain**, the stability asked on the step family only.

Fix (E) of the BAT-round reader gap (`ChildW.lean`) reads J's first rung as THREE sub-protocols: the bind, the rung's
rounds `0 … kr + 1`, and the BAT round (its window at the BAT label absorb). `jfs_handoff_fam` (`FirstFS.lean`) composes
two; this module composes three through the existing list-schedule lift `fs_code_chain_sound_sched_log_pos_step`
(`CountW16ChainStep.lean`):

* `handCs3` (sender `c₁` released by `handRel` of `c₂`, `c₂` released by `handRel` of `c₃`, `c₃` never), `allSt_three`;
* `sender_frame` (the frame argument of `CodeHandoff.handCs_frame` for one sender, its receiver released by any `r`
  that never holds at the receiver's window), **`handCs3_frame`** (premise `c₂.a ≤ c₃.a`);
* **`jfs_handoff3_fam`**: for a `q`-query prover, the first sub-protocol entering its window with a false claim while
  the third is alive at the end has probability at most
  `q·εmax + (n₁ε₁ + n₂ε₂ + n₃ε₃) + collBound (q + ℓ + 1) D + collBound (q + ℓ + 2) D`; premises: the three readers and the
  two receivers' start states frozen on the step family, the two hand-offs.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RbrSplit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open scoped ENNReal

section Hand3

variable {D : Type}

/-- **The three-sub-protocol hand-off schedule.** -/
def handCs3 (W : UInt64 → ℕ) (c₁ c₂ c₃ : CSub D) : List (CSub D) :=
  [withRel c₁ (handRel W c₂.a c₂.St), withRel c₂ (handRel W c₃.a c₃.St), withRel c₃ (fun _ => False)]

theorem allSt_three (W : UInt64 → ℕ) (c₁ c₂ c₃ : CSub D) (τ : List (TItem × D)) :
    allSt W [c₁, c₂, c₃] τ ↔ subSt W c₁ τ ∧ subSt W c₂ τ ∧ subSt W c₃ τ := by
  constructor
  · intro h
    exact ⟨h 0 c₁ rfl, h 1 c₂ rfl, h 2 c₃ rfl⟩
  · rintro ⟨h1, h2, h3⟩ k c hc
    rcases k with _ | _ | _ | k
    · cases hc; exact h1
    · cases hc; exact h2
    · cases hc; exact h3
    · simp at hc

/-- **One sender's frame step**: a sender released by `handRel` of its receiver right after a step of whole items, not
alive before it, leaves the receiver (released by any `r` that fails at the receiver's window) not alive before it. -/
theorem sender_frame (W : UInt64 → ℕ) (c cb : CSub D) (r : List (TItem × D) → Prop)
    (hr : ∀ τ : List (TItem × D), τ.length = cb.a → ¬ r τ) (τ : List (TItem × D)) (h : TItem) (ks : List UInt64)
    (ds : List D) (hτ : tRem W τ = some 0) (hk : ks.length + 1 = tWd W h) (hd : ds.length = ks.length + 1)
    (hns : ¬ subSt W (withRel c (handRel W cb.a cb.St)) τ) (hrel : handRel W cb.a cb.St (τ ++ stE h ks ds)) :
    ¬ subSt W (withRel cb r) τ := by
  obtain ⟨hlt, htr, hS⟩ := hrel
  have hnrel : ¬ handRel W cb.a cb.St τ := fun h' => hns (Or.inr (Or.inr h'))
  have hlen : (stE h ks ds).length = ks.length + 1 := by
    simp [stE, List.length_zip, hd]
  rcases lt_trichotomy cb.a τ.length with h1 | h1 | h1
  · exfalso
    apply hnrel
    have ht : (τ ++ stE h ks ds).take cb.a = τ.take cb.a := List.take_append_of_le_length h1.le
    rw [ht] at htr hS
    exact ⟨h1, htr, hS⟩
  · have ht : (τ ++ stE h ks ds).take cb.a = τ.take cb.a := List.take_append_of_le_length h1.le
    rw [ht] at hS
    rintro (h2 | h2 | h2)
    · exact absurd h2 (by show ¬ τ.length < cb.a; omega)
    · exact hS ((rdAlive_at_start W (withRel cb r) τ h1.symm).mp h2).2
    · exact hr τ h1.symm h2
  · exfalso
    simp only [List.length_append, hlen] at hlt
    have ht : (τ ++ stE h ks ds).take cb.a = τ ++ (stE h ks ds).take (cb.a - τ.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    rw [ht] at htr
    exact tRem_stE_take W hτ h ks ds hk hd (cb.a - τ.length) (by omega) (by omega) htr

/-- **The three-sub-protocol schedule meets `frame`** when the second window does not start after the third. -/
theorem handCs3_frame (W : UInt64 → ℕ) (c₁ c₂ c₃ : CSub D) (h23 : c₂.a ≤ c₃.a) :
    ∀ (k : ℕ) (c : CSub D) (τ : List (TItem × D)) (h : TItem) (ks : List UInt64) (ds : List D),
      (handCs3 W c₁ c₂ c₃)[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h →
      ds.length = ks.length + 1 → ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) →
        ∃ k' c', k < k' ∧ (handCs3 W c₁ c₂ c₃)[k']? = some c' ∧ ¬ subSt W c' τ := by
  intro k c τ h ks ds hc hτ hk hd hns hrel
  rcases k with _ | _ | _ | k
  · simp only [handCs3, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    refine ⟨1, _, Nat.zero_lt_one, rfl, sender_frame W c₁ c₂ _ (fun τ' hl hrel' => ?_) τ h ks ds hτ hk hd hns hrel⟩
    have := hrel'.1
    omega
  · simp only [handCs3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    exact ⟨2, _, by omega, rfl, sender_frame W c₂ c₃ _ (fun _ _ h' => h') τ h ks ds hτ hk hd hns hrel⟩
  · simp only [handCs3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    exact False.elim hrel
  · simp [handCs3] at hc

variable [Fintype D] [Nonempty D] [DecidableEq D] {Q It' : Type} [Fintype Q] [DecidableEq Q]

/-- **Three log-reading sub-protocols with two hand-offs**, the stability asked on the step family only. -/
theorem jfs_handoff3_fam (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (c₁ c₂ c₃ : List (Q × D) → CSub D)
    (a₁ a₂ a₃ : ℕ) (ha₁ : ∀ P, (c₁ P).a = a₁) (ha₂ : ∀ P, (c₂ P).a = a₂) (ha₃ : ∀ P, (c₃ P).a = a₃)
    (ha : a₁ ≤ a₂) (ha' : a₂ ≤ a₃) (sk₁ sk₂ sk₃ : CSk)
    (hsk₁ : ∀ P, (c₁ P).sk = sk₁) (hsk₂ : ∀ P, (c₂ P).sk = sk₂) (hsk₃ : ∀ P, (c₃ P).sk = sk₃) (εmax : ℝ≥0∞)
    (hR₁ : ∀ P, RbrWide (c₁ P).R.n (c₁ P).R.w (c₁ P).St (c₁ P).ε)
    (hR₂ : ∀ P, RbrWide (c₂ P).R.n (c₂ P).R.w (c₂ P).St (c₂ P).ε)
    (hR₃ : ∀ P, RbrWide (c₃ P).R.n (c₃ P).R.w (c₃ P).St (c₃ P).ε)
    (hε₁ : ∀ P, (c₁ P).ε ≤ εmax) (hε₂ : ∀ P, (c₂ P).ε ≤ εmax) (hε₃ : ∀ P, (c₃ P).ε ≤ εmax)
    (C : ChainEnc It' Q D) (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (s : ℕ) (hs₁ : s < a₁) (hhd : ∀ o, (((heads o).take s).flatMap S.items).length ≤ s)
    (hrd₁ : JFamEq C toT S s (fun P L => rdAlive W (c₁ P) L))
    (hrd₂ : JFamEq C toT S s (fun P L => rdAlive W (c₂ P) L))
    (hrd₃ : JFamEq C toT S s (fun P L => rdAlive W (c₃ P) L))
    (hst₂ : JFamEq C toT S s (fun P L => (c₂ P).St (L.take a₂) []))
    (hst₃ : JFamEq C toT S s (fun P L => (c₃ P).St (L.take a₃) []))
    (hhand₁ : ∀ P (τ : List (TItem × D)), a₂ ≤ τ.length → tRem W (τ.take a₂) = some 0 →
      (c₂ P).St (τ.take a₂) [] → rdAlive W (c₁ P) τ)
    (hhand₂ : ∀ P (τ : List (TItem × D)), a₃ ≤ τ.length → tRem W (τ.take a₃) = some 0 →
      (c₃ P).St (τ.take a₃) [] → rdAlive W (c₂ P) τ)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => a₃ ≤ (cChain C toT S H (heads (A.run H))).length
        ∧ tRem W ((cChain C toT S H (heads (A.run H))).take a₁) = some 0
        ∧ tRem W ((cChain C toT S H (heads (A.run H))).take a₂) = some 0
        ∧ tRem W ((cChain C toT S H (heads (A.run H))).take a₃) = some 0
        ∧ ¬ (c₁ ((C.stepRun S heads A).runLog H).2).St ((cChain C toT S H (heads (A.run H))).take a₁) []
        ∧ rdAlive W (c₃ ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q : ℝ≥0∞) * εmax + ([sk₁, sk₂, sk₃].map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum
        + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  have hmem : ∀ P c, c ∈ handCs3 W (c₁ P) (c₂ P) (c₃ P) →
      c = withRel (c₁ P) (handRel W (c₂ P).a (c₂ P).St) ∨ c = withRel (c₂ P) (handRel W (c₃ P).a (c₃ P).St)
        ∨ c = withRel (c₃ P) (fun _ => False) := by
    intro P c hc
    simpa [handCs3] using hc
  have hmain := fs_code_chain_sound_sched_log_pos_step W hW (fun P => handCs3 W (c₁ P) (c₂ P) (c₃ P))
    [sk₁, sk₂, sk₃] (fun P => by rw [← hsk₁ P, ← hsk₂ P, ← hsk₃ P]; try rfl) εmax
    (fun P c hc => by
      rcases hmem P c hc with rfl | rfl | rfl
      · exact hR₁ P
      · exact hR₂ P
      · exact hR₃ P)
    (fun P c hc => by
      rcases hmem P c hc with rfl | rfl | rfl
      · exact hε₁ P
      · exact hε₂ P
      · exact hε₃ P)
    (fun P => handCs3_frame W (c₁ P) (c₂ P) (c₃ P) (by rw [ha₂, ha₃]; exact ha')) C toT S hS heads ℓ hℓ s
    (fun P c hc => by
      rcases hmem P c hc with rfl | rfl | rfl
      · show s < (c₁ P).a
        rw [ha₁]; exact hs₁
      · show s < (c₂ P).a
        rw [ha₂]; omega
      · show s < (c₃ P).a
        rw [ha₃]; omega) hhd
    (fun H P P' τ qs hc hl hq hpre hans => by
      have key : ∀ L : List (TItem × D), JFam toT S τ L →
          (allSt W (handCs3 W (c₁ P) (c₂ P) (c₃ P)) L ↔ allSt W (handCs3 W (c₁ P') (c₂ P') (c₃ P')) L) := by
        intro L hLp
        rw [handCs3, handCs3, allSt_three, allSt_three]
        have r₁ := Iff.of_eq (hrd₁ H P P' τ qs hc hl hq hpre hans L hLp)
        have r₂ := Iff.of_eq (hrd₂ H P P' τ qs hc hl hq hpre hans L hLp)
        have r₃ := Iff.of_eq (hrd₃ H P P' τ qs hc hl hq hpre hans L hLp)
        have z₂ := Iff.of_eq (hst₂ H P P' τ qs hc hl hq hpre hans L hLp)
        have z₃ := Iff.of_eq (hst₃ H P P' τ qs hc hl hq hpre hans L hLp)
        refine and_congr ?_ (and_congr ?_ ?_)
        · show (L.length < (c₁ P).a ∨ rdAlive W (c₁ P) L ∨ handRel W (c₂ P).a (c₂ P).St L)
            ↔ (L.length < (c₁ P').a ∨ rdAlive W (c₁ P') L ∨ handRel W (c₂ P').a (c₂ P').St L)
          unfold handRel
          rw [ha₁, ha₁, ha₂, ha₂]
          exact or_congr Iff.rfl (or_congr r₁ (and_congr Iff.rfl (and_congr Iff.rfl (not_congr z₂))))
        · show (L.length < (c₂ P).a ∨ rdAlive W (c₂ P) L ∨ handRel W (c₃ P).a (c₃ P).St L)
            ↔ (L.length < (c₂ P').a ∨ rdAlive W (c₂ P') L ∨ handRel W (c₃ P').a (c₃ P').St L)
          unfold handRel
          rw [ha₂, ha₂, ha₃, ha₃]
          exact or_congr Iff.rfl (or_congr r₂ (and_congr Iff.rfl (and_congr Iff.rfl (not_congr z₃))))
        · show (L.length < (c₃ P).a ∨ rdAlive W (c₃ P) L ∨ False)
            ↔ (L.length < (c₃ P').a ∨ rdAlive W (c₃ P') L ∨ False)
          rw [ha₃, ha₃]
          exact or_congr Iff.rfl (or_congr r₃ Iff.rfl)
      exact ⟨fun j => key _ (Or.inl ⟨j, rfl⟩), fun it ds j => key _ (Or.inr ⟨it, ds, j, rfl⟩)⟩) q A hA
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  obtain ⟨hlen, ht₁, ht₂, ht₃, hS₁, hal₃⟩ := hH
  set P := ((C.stepRun S heads A).runLog H).2
  set ch := cChain C toT S H (heads (A.run H))
  -- the third is alive at its start when the chain ends there
  have hS₃end : ch.length = a₃ → (c₃ P).St (ch.take a₃) [] := by
    intro h
    have := ((rdAlive_at_start W (c₃ P) ch (by rw [ha₃]; exact h)).mp hal₃).2
    rwa [ha₃] at this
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
  · show allSt W (handCs3 W (c₁ P) (c₂ P) (c₃ P)) ch
    rw [handCs3, allSt_three]
    -- the second: alive, or released by the third's false start
    have hsub₂ : rdAlive W (c₂ P) ch ∨ handRel W (c₃ P).a (c₃ P).St ch := by
      by_cases hS₃ : (c₃ P).St (ch.take a₃) []
      · exact Or.inl (hhand₂ P ch hlen ht₃ hS₃)
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [ha₃]
          rcases Nat.lt_or_eq_of_le hlen with h | h
          · exact h
          · exact absurd (hS₃end h.symm) hS₃
        · rw [ha₃]; exact ht₃
        · rw [ha₃]; exact hS₃
    refine ⟨?_, Or.inr hsub₂, Or.inr (Or.inl hal₃)⟩
    by_cases hS₂ : (c₂ P).St (ch.take a₂) []
    · exact Or.inr (Or.inl (hhand₁ P ch (by omega) ht₂ hS₂))
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · rw [ha₂]
        rcases Nat.lt_or_eq_of_le (show a₂ ≤ ch.length by omega) with h | h
        · exact h
        · exfalso
          -- the chain ends at `a₂ = a₃`: the third is alive at its start, so the second is alive at its start
          have h3 : ch.length = a₃ := by omega
          rcases hsub₂ with h2 | h2
          · have := ((rdAlive_at_start W (c₂ P) ch (by rw [ha₂]; exact h.symm)).mp h2).2
            rw [ha₂] at this
            exact hS₂ this
          · have := h2.1
            rw [ha₃] at this
            omega
      · rw [ha₂]; exact ht₂
      · rw [ha₂]; exact hS₂

end Hand3

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.Hand3

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's sub-protocol: window `a`, no rounds, start state `ok`. -/
def nvCs (a : ℕ) (ok : Prop) : CSub ℕ := ⟨a, ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩, 0, fun _ _ => ok, fun _ => False⟩

/-- The fixture's chain: three absorbs. -/
def nvTau : List (TItem × ℕ) := [(TItem.absorb [] [], 0), (TItem.absorb [] [], 0), (TItem.absorb [] [], 0)]

/-- The component's non-vacuity (gate convention): on the schedule with windows `1, 2, 3`, no rounds, and a chain of
three absorbs, the schedule is alive when every start claim is true, and NOT alive when the second's start claim is
false while the third's is true (the second is then neither alive nor released: its release needs the third's start
claim false). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (nvCs 2 True).a ≤ (nvCs 3 True).a
  honestAccepts _ := allSt (fun _ => 1) (handCs3 (fun _ => 1) (nvCs 1 True) (nvCs 2 True) (nvCs 3 True)) nvTau
    ∧ ¬ allSt (fun _ => 1) (handCs3 (fun _ => 1) (nvCs 1 True) (nvCs 2 False) (nvCs 3 True)) nvTau

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), (by show (2 : ℕ) ≤ 3; omega), ?_, ?_⟩
  · rw [handCs3, allSt_three]
    refine ⟨Or.inr (Or.inl ⟨by decide, trivial⟩), Or.inr (Or.inl ⟨by decide, trivial⟩),
      Or.inr (Or.inl ⟨by decide, trivial⟩)⟩
  · rw [handCs3, allSt_three]
    rintro ⟨-, h2, -⟩
    rcases h2 with h | h | h
    · exact absurd h (by decide)
    · exact h.2
    · exact h.2.2 trivial

end ZK60.Lib.SegmentRun.JTowerSound.Hand3
