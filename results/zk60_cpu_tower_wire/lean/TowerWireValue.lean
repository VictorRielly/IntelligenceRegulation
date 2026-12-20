import TowerWireCompose

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval

/-- A parser result, including refusal, observed through an explicit value map. -/
def ValueRefines {A X : Type} (native : Result (core.result.Result A frontier_read.Refusal))
    (view : A → X) (model : Option X) : Prop :=
  ∃ result, native = ok result ∧ observe view result = model

def bindValue {A B : Type} (first : Result (core.result.Result A frontier_read.Refusal))
    (next : A → Result (core.result.Result B frontier_read.Refusal)) :
    Result (core.result.Result B frontier_read.Refusal) := do
  let result ← first
  thenResult result next

theorem bind_value_refines {A B X Y : Type}
    (first : Result (core.result.Result A frontier_read.Refusal))
    (next : A → Result (core.result.Result B frontier_read.Refusal))
    (viewA : A → X) (viewB : B → Y) (modelFirst : Option X) (modelNext : X → Option Y)
    (firstRefines : ValueRefines first viewA modelFirst)
    (nextRefines : ∀ value, ValueRefines (next value) viewB (modelNext (viewA value))) :
    ValueRefines (bindValue first next) viewB (modelFirst.bind modelNext) := by
  obtain ⟨firstOut, firstRun, firstModel⟩ := firstRefines
  cases firstOut with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_⟩
    · simp only [bindValue, firstRun, bind_ok, thenResult]
    · rw [← firstModel]
      rfl
  | Ok value =>
    obtain ⟨out, ran, same⟩ := nextRefines value
    refine ⟨out, ?_, ?_⟩
    · simp only [bindValue, firstRun, bind_ok, thenResult, ran]
    · rw [← firstModel]
      exact same

theorem bind_value_refines_reached {A B X Y : Type}
    (first : Result (core.result.Result A frontier_read.Refusal))
    (next : A → Result (core.result.Result B frontier_read.Refusal))
    (viewA : A → X) (viewB : B → Y) (modelFirst : Option X) (modelNext : X → Option Y)
    (firstRefines : ValueRefines first viewA modelFirst)
    (nextRefines : ∀ value, first = ok (.Ok value) →
      ValueRefines (next value) viewB (modelNext (viewA value))) :
    ValueRefines (bindValue first next) viewB (modelFirst.bind modelNext) := by
  obtain ⟨firstOut, firstRun, firstModel⟩ := firstRefines
  cases firstOut with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_⟩
    · simp only [bindValue, firstRun, bind_ok, thenResult]
    · rw [← firstModel]
      rfl
  | Ok value =>
    obtain ⟨out, ran, same⟩ := nextRefines value firstRun
    refine ⟨out, ?_, ?_⟩
    · simp only [bindValue, firstRun, bind_ok, thenResult, ran]
    · rw [← firstModel]
      exact same

theorem value_pure {A X : Type} (value : A) (view : A → X) :
    ValueRefines (ok (.Ok value)) view (some (view value)) := ⟨.Ok value, rfl, rfl⟩

theorem value_refused {A X : Type} (reason : frontier_read.Refusal) (view : A → X) :
    ValueRefines (ok (.Err reason)) view none := ⟨.Err reason, rfl, rfl⟩

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.bind_value_refines
#print axioms SlotVerify.TowerWire.value_pure
#print axioms SlotVerify.TowerWire.value_refused

#print axioms SlotVerify.TowerWire.bind_value_refines_reached
