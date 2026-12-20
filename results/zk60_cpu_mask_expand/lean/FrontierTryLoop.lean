import FrontierReadModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierLoop

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open FrontierRead (message)

def ResultsMatch {N M : Type} (relation : N → M → Prop)
    (native : core.result.Result N frontier_read.Refusal) (model : Except String M) : Prop :=
  match native with
  | .Err error => model = .error (message error)
  | .Ok value => ∃ final, model = .ok final ∧ relation value final

/-- Relational simulation of an indexed native loop that can return the model's first refusal. -/
theorem indexed_try_loop {A S N M : Type} (xs : List A) (step : M → A → Except String M)
    (body : S → Result (ControlFlow S (core.result.Result N frontier_read.Refusal)))
    (inv : Nat → S → M → Prop) (relation : N → M → Prop)
    (atEnd : ∀ state model, inv xs.length state model →
      ∃ value, body state = ok (done (.Ok value)) ∧ relation value model)
    (advance : ∀ index state model (within : index < xs.length), inv index state model →
      (∃ error, body state = ok (done (.Err error)) ∧
        step model xs[index] = .error (message error)) ∨
      (∃ next newModel, body state = ok (cont next) ∧ step model xs[index] = .ok newModel ∧
        inv (index + 1) next newModel))
    (remaining : Nat) : ∀ index state model, index + remaining = xs.length → inv index state model →
      ∃ result, loop body state = ok result ∧
        ResultsMatch relation result ((xs.drop index).foldlM step model) := by
  induction remaining with
  | zero =>
    intro index state model distance valid
    have ending : index = xs.length := by omega
    obtain ⟨value, ran, related⟩ := atEnd state model (by simpa only [← ending] using valid)
    refine ⟨.Ok value, ?_, ?_⟩
    · rw [loop, ran, bind_ok]
    · refine ⟨model, ?_, related⟩
      simp only [ending, List.drop_length, List.foldlM_nil]
      rfl
  | succ remaining ih =>
    intro index state model distance valid
    have within : index < xs.length := by omega
    rcases advance index state model within valid with refused | continued
    · obtain ⟨error, ran, modelRun⟩ := refused
      refine ⟨.Err error, ?_, ?_⟩
      · rw [loop, ran, bind_ok]
      · change (xs.drop index).foldlM step model = .error (message error)
        rw [List.drop_eq_getElem_cons within, List.foldlM_cons, modelRun]
        rfl
    · obtain ⟨next, newModel, ran, modelRun, nextInv⟩ := continued
      obtain ⟨result, loopRun, related⟩ := ih (index + 1) next newModel (by omega) nextInv
      refine ⟨result, ?_, ?_⟩
      · rw [loop, ran, bind_ok]
        exact loopRun
      · rw [List.drop_eq_getElem_cons within, List.foldlM_cons, modelRun]
        exact related

end SlotVerify.FrontierLoop

#print axioms SlotVerify.FrontierLoop.indexed_try_loop
