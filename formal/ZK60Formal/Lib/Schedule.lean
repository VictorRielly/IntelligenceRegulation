/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.1, §3.3 item 1): **the transcript layout as data**.

The block and J verifiers read transcript positions as literals (`hdrLen + k`, 721 offset lines across 73 modules,
§1.3). A `Schedule` is the list of operations; a position is COMPUTED: `pos s p k` is the index of the `k`-th
operation satisfying `p`. Composing two schedules in sequence (`seq`) appends their lists, and positions in the second
part shift by the first part's length, with their rank shifted by the first part's count (`pos_seq_right`).

* `Schedule`, `posL`, `Schedule.pos`, `Schedule.count`, `Schedule.seq`.
* **`posL_spec`**: when at least `k + 1` operations satisfy `p`, `pos` is a valid index and its operation satisfies
  `p`.
* **`posL_append_left`**, **`posL_append_right`**, `pos_seq_left`, `pos_seq_right`: positions under sequencing.
* `posL_count_lt`: the operations before the `k`-th match number exactly `k` matches (the position is the `k`-th, not
  merely some match).
* **Non-vacuity**: `pos_example` (a concrete schedule, positions by `decide`) and `posL_not_const` (two ranks give two
  positions: `pos` is not a constant).

Generic in the operation type (D102 §6: no literal sizes). Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib.Data.List.Basic
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

/-- **A transcript layout as data**: its operations in order. -/
structure Schedule (Op : Type) where
  ops : List Op

/-- The index of the `k`-th element satisfying `p` (the list's length if there are not that many). -/
def posL {Op : Type} : List Op → (Op → Bool) → ℕ → ℕ
  | [], _, _ => 0
  | o :: os, p, k =>
    if p o = true then
      match k with
      | 0 => 0
      | k + 1 => posL os p k + 1
    else posL os p k + 1

namespace Schedule

variable {Op : Type}

/-- **The position of the `k`-th operation satisfying `p`.** -/
def pos (s : Schedule Op) (p : Op → Bool) (k : ℕ) : ℕ := posL s.ops p k

/-- The number of operations satisfying `p`. -/
def count (s : Schedule Op) (p : Op → Bool) : ℕ := (s.ops.filter p).length

/-- **Sequencing**: the first schedule's operations, then the second's. -/
def seq (s₁ s₂ : Schedule Op) : Schedule Op := ⟨s₁.ops ++ s₂.ops⟩

end Schedule

section PosL

variable {Op : Type}

/-- **The position is valid and its operation satisfies `p`**, when at least `k + 1` operations do. -/
theorem posL_spec (p : Op → Bool) : ∀ (l : List Op) (k : ℕ), k < (l.filter p).length →
    ∃ h : posL l p k < l.length, p (l[posL l p k]'h) = true
  | [], k, hk => by simp at hk
  | o :: os, k, hk => by
    by_cases ho : p o = true
    · rw [List.filter_cons_of_pos ho, List.length_cons] at hk
      cases k with
      | zero =>
        refine ⟨by simp [posL, ho], ?_⟩
        simp [posL, ho]
      | succ k =>
        obtain ⟨h1, h2⟩ := posL_spec p os k (by omega)
        refine ⟨by simp [posL, ho]; omega, ?_⟩
        simp only [posL, ho, ↓reduceIte, List.getElem_cons_succ]
        exact h2
    · have ho' : p o = false := by simpa using ho
      rw [List.filter_cons_of_neg (by simpa using ho)] at hk
      obtain ⟨h1, h2⟩ := posL_spec p os k hk
      refine ⟨by simp [posL, ho']; omega, ?_⟩
      simp only [posL, ho', Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
      exact h2

/-- **Exactly `k` matches come before the `k`-th.** -/
theorem posL_count_lt (p : Op → Bool) : ∀ (l : List Op) (k : ℕ), k < (l.filter p).length →
    ((l.take (posL l p k)).filter p).length = k
  | [], k, hk => by simp at hk
  | o :: os, k, hk => by
    by_cases ho : p o = true
    · rw [List.filter_cons_of_pos ho, List.length_cons] at hk
      cases k with
      | zero => simp [posL, ho]
      | succ k =>
        have ih := posL_count_lt p os k (by omega)
        simp only [posL, ho, ↓reduceIte, List.take_succ_cons, List.filter_cons_of_pos ho, List.length_cons, ih]
    · have ho' : p o = false := by simpa using ho
      rw [List.filter_cons_of_neg (by simpa using ho)] at hk
      have ih := posL_count_lt p os k hk
      simp only [posL, ho', Bool.false_eq_true, ↓reduceIte, List.take_succ_cons,
        List.filter_cons_of_neg (by simpa using ho), ih]

/-- **A position in the first part of a sequence** is its position there. -/
theorem posL_append_left (p : Op → Bool) (l₂ : List Op) : ∀ (l₁ : List Op) (k : ℕ),
    k < (l₁.filter p).length → posL (l₁ ++ l₂) p k = posL l₁ p k
  | [], k, hk => by simp at hk
  | o :: os, k, hk => by
    by_cases ho : p o = true
    · rw [List.filter_cons_of_pos ho, List.length_cons] at hk
      cases k with
      | zero => simp [posL, ho]
      | succ k =>
        simp only [List.cons_append, posL, ho, ↓reduceIte]
        rw [posL_append_left p l₂ os k (by omega)]
    · have ho' : p o = false := by simpa using ho
      rw [List.filter_cons_of_neg (by simpa using ho)] at hk
      simp only [List.cons_append, posL, ho', Bool.false_eq_true, ↓reduceIte]
      rw [posL_append_left p l₂ os k hk]

/-- **A position in the second part of a sequence** is the first part's length plus its position there, at the rank
shifted by the first part's count. -/
theorem posL_append_right (p : Op → Bool) (l₂ : List Op) : ∀ (l₁ : List Op) (k : ℕ),
    (l₁.filter p).length ≤ k → posL (l₁ ++ l₂) p k = l₁.length + posL l₂ p (k - (l₁.filter p).length)
  | [], k, _ => by simp
  | o :: os, k, hk => by
    by_cases ho : p o = true
    · rw [List.filter_cons_of_pos ho, List.length_cons] at hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [List.cons_append, posL, ho, ↓reduceIte, List.filter_cons_of_pos ho, List.length_cons]
      rw [posL_append_right p l₂ os k (by omega), show k + 1 - ((os.filter p).length + 1) = k - (os.filter p).length
        by omega]
      omega
    · have ho' : p o = false := by simpa using ho
      rw [List.filter_cons_of_neg (by simpa using ho)] at hk
      simp only [List.cons_append, posL, ho', Bool.false_eq_true, ↓reduceIte,
        List.filter_cons_of_neg (by simpa using ho), List.length_cons]
      rw [posL_append_right p l₂ os k hk]
      omega

end PosL

namespace Schedule

variable {Op : Type}

theorem pos_seq_left (s₁ s₂ : Schedule Op) (p : Op → Bool) (k : ℕ) (hk : k < s₁.count p) :
    (s₁.seq s₂).pos p k = s₁.pos p k :=
  posL_append_left p s₂.ops s₁.ops k hk

theorem pos_seq_right (s₁ s₂ : Schedule Op) (p : Op → Bool) (k : ℕ) (hk : s₁.count p ≤ k) :
    (s₁.seq s₂).pos p k = s₁.ops.length + s₂.pos p (k - s₁.count p) :=
  posL_append_right p s₂.ops s₁.ops k hk

theorem count_seq (s₁ s₂ : Schedule Op) (p : Op → Bool) : (s₁.seq s₂).count p = s₁.count p + s₂.count p := by
  simp [count, seq, List.filter_append]

end Schedule

/-! ## Non-vacuity -/

/-- **A concrete schedule, positions computed**: in `[a, b, a, c, a]` the matches of `a` are at `0`, `2`, `4`. -/
theorem pos_example :
    (⟨[0, 1, 0, 2, 0]⟩ : Schedule ℕ).pos (fun n => n == 0) 0 = 0
      ∧ (⟨[0, 1, 0, 2, 0]⟩ : Schedule ℕ).pos (fun n => n == 0) 1 = 2
      ∧ (⟨[0, 1, 0, 2, 0]⟩ : Schedule ℕ).pos (fun n => n == 0) 2 = 4 := by
  decide

/-- **`pos` is not a constant**: two ranks give two positions. -/
theorem posL_not_const : ∃ (l : List ℕ) (p : ℕ → Bool), posL l p 0 ≠ posL l p 1 :=
  ⟨[0, 0], fun n => n == 0, by decide⟩


/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Schedule

/-- **Premises and honest acceptance of `pos`**: a schedule, a predicate and a rank with at least `k + 1` matches
(premises); the computed position is valid and its operation matches (honest acceptance, `posL_spec`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Schedule ℕ × (ℕ → Bool) × ℕ
  premises x := x.2.2 < x.1.count x.2.1
  honestAccepts x := ∃ h : x.1.pos x.2.1 x.2.2 < x.1.ops.length, x.2.1 (x.1.ops[x.1.pos x.2.1 x.2.2]'h) = true

/-- The fixture `[0, 1, 0, 2, 0]`, matches of `0`, rank `1` (position `2`, `pos_example`). -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨((⟨[0, 1, 0, 2, 0]⟩ : Schedule ℕ), fun n => n == 0, 1),
    (by show 1 < (([0, 1, 0, 2, 0] : List ℕ).filter (fun n => n == 0)).length; decide), posL_spec _ _ _ (by decide)⟩

end Schedule

end ZK60.Lib
