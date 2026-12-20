import Aeneas

set_option autoImplicit false
set_option Elab.async false

namespace SlotIrGraph

open Aeneas Aeneas.Std Result ControlFlow

/-- Stop at the first refusal and retain the state produced by that step.
    In particular, that step may already have advanced the reader. -/
def runOrdered {A M E : Type} (step : M → A → M × Option E) : List A → M → M × Option E
  | [], state => (state, none)
  | item :: rest, state =>
    match step state item with
    | (next, none) => runOrdered step rest next
    | (next, some error) => (next, some error)

/-- The loop step corresponding to a model transition. -/
def follows {S M E O : Type} (body : S → Result (ControlFlow S O)) (index : S → Nat)
    (rel : S → M → Prop) (outRel : O → M → Option E → Prop) (s : S) : M × Option E → Prop
  | (state, none) => ∃ next, index next = index s + 1 ∧ body s = ok (cont next) ∧ rel next state
  | (state, some error) => ∃ out, body s = ok (done out) ∧ outRel out state (some error)

/-- A bounded Rust loop preserves order, the first refusal, and its returned
    state whenever each extracted step satisfies the corresponding relation. -/
theorem ordered_loop {A S M E O : Type} (xs : List A) (step : M → A → M × Option E)
    (body : S → Result (ControlFlow S O)) (index : S → Nat) (rel : S → M → Prop)
    (outRel : O → M → Option E → Prop)
    (atEnd : ∀ s a, index s = xs.length → rel s a →
      ∃ out, body s = ok (done out) ∧ outRel out a none)
    (advance : ∀ s a (bound : index s < xs.length), rel s a →
      follows body index rel outRel s (step a xs[index s]))
    (remaining : Nat) : ∀ s a, index s + remaining = xs.length → rel s a →
    ∃ out, loop body s = ok out ∧ outRel out (runOrdered step (xs.drop (index s)) a).1
      (runOrdered step (xs.drop (index s)) a).2 := by
  induction remaining with
  | zero =>
    intro s a hlen hs
    have atLast : index s = xs.length := by omega
    obtain ⟨out, run, h⟩ := atEnd s a atLast hs
    refine ⟨out, ?_, ?_⟩
    · rw [loop]
      simp [run]
    · simpa [atLast, runOrdered] using h
  | succ remaining ih =>
    intro s a hlen hs
    have bound : index s < xs.length := by omega
    have runNext := advance s a bound hs
    rw [List.drop_eq_getElem_cons bound, runOrdered]
    generalize hstep : step a xs[index s] = result at runNext ⊢
    obtain ⟨nextModel, signal⟩ := result
    cases signal with
    | none =>
      obtain ⟨next, hk, run, nextRel⟩ := runNext
      obtain ⟨out, rest, result⟩ := ih next nextModel (by omega) nextRel
      refine ⟨out, ?_, ?_⟩
      · rw [loop]
        simp only [run, bind_ok]
        exact rest
      · simpa only [hk] using result
    | some error =>
      obtain ⟨out, run, result⟩ := runNext
      refine ⟨out, ?_, result⟩
      rw [loop]
      simp [run]

#print axioms ordered_loop

end SlotIrGraph
