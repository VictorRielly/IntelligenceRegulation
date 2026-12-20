import SlotIrEvalBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotIrEval

open Aeneas.Std Result ControlFlow

/-- Indexed traversal with a native state and a distinct final return type. -/
theorem indexed_result_loop {A S M O : Type} (xs : List A) (step : M → A → M)
    (body : S → Result (ControlFlow S O)) (index : S → Nat) (finish : S → O)
    (inv : Nat → S → M → Prop)
    (atEnd : ∀ s, index s = xs.length → body s = ok (done (finish s)))
    (advance : ∀ s a (within : index s < xs.length), inv (index s) s a →
      ∃ next, body s = ok (cont next) ∧ index next = index s + 1 ∧
        inv (index next) next (step a xs[index s]))
    (remaining : Nat) : ∀ s a, index s + remaining = xs.length → inv (index s) s a →
    ∃ final, loop body s = ok (finish final) ∧
      inv xs.length final ((xs.drop (index s)).foldl step a) := by
  induction remaining with
  | zero =>
    intro s a length valid
    have ending : index s = xs.length := by omega
    refine ⟨s, ?_, ?_⟩
    · rw [loop]
      simp only [atEnd s ending, bind_ok]
    · simpa only [ending, List.drop_length, List.foldl_nil] using valid
  | succ remaining ih =>
    intro s a length valid
    have within : index s < xs.length := by omega
    obtain ⟨next, ran, moved, nextValid⟩ := advance s a within valid
    obtain ⟨final, tailRun, tailValid⟩ := ih next (step a xs[index s]) (by omega) nextValid
    refine ⟨final, ?_, ?_⟩
    · rw [loop]
      simpa only [ran, bind_ok] using tailRun
    · rw [List.drop_eq_getElem_cons within, List.foldl_cons, ← moved]
      exact tailValid

end SlotIrEval

#print axioms SlotIrEval.indexed_result_loop
