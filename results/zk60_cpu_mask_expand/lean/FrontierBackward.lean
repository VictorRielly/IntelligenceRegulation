import FrontierTableModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierTables

open Aeneas Aeneas.Std Result ControlFlow

theorem backward_find {A B : Type} (xs : List A) (test : A → Bool) (project : A → B)
    (body : Usize → Result (ControlFlow Usize (Option B)))
    (atZero : ∀ i, i.val = 0 → body i = ok (done none))
    (atStep : ∀ i, 0 < i.val → i.val ≤ xs.length →
      ∃ (j : Usize) (inside : j.val < xs.length), j.val + 1 = i.val ∧
        body i = ok (if test xs[j.val] then done (some (project xs[j.val])) else cont j))
    (remaining : Nat) (i : Usize) (value : i.val = remaining) (bound : remaining ≤ xs.length) :
    loop body i = ok (((xs.take remaining).reverse.find? test).map project) := by
  induction remaining generalizing i with
  | zero =>
    rw [loop, atZero i value, bind_ok]
    rfl
  | succ remaining ih =>
    obtain ⟨j, inside, moved, step⟩ := atStep i (by omega) (by omega)
    have earlier : j.val = remaining := by omega
    have takeStep : xs.take (remaining + 1) = xs.take remaining ++ [xs[j.val]] := by
      simpa only [earlier] using List.take_succ_eq_append_getElem inside
    have modelStep : ((xs.take (remaining + 1)).reverse.find? test).map project =
        if test xs[j.val] then some (project xs[j.val])
        else ((xs.take remaining).reverse.find? test).map project := by
      rw [takeStep, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
      cases test xs[j.val] <;> simp
    rw [loop, step, bind_ok, modelStep]
    cases test xs[j.val]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih j earlier (by omega)
    · simp only [↓reduceIte]

end SlotVerify.FrontierTables

#print axioms SlotVerify.FrontierTables.backward_find
