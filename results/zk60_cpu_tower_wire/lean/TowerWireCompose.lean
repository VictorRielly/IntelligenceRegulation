import TowerWireReadBase

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec

def thenResult {A B : Type} (result : core.result.Result A frontier_read.Refusal)
    (next : A → Result (core.result.Result B frontier_read.Refusal)) :
    Result (core.result.Result B frontier_read.Refusal) :=
  match result with
  | .Ok value => next value
  | .Err reason => ok (.Err reason)

theorem try_result_eq {A B : Type} (result : core.result.Result A frontier_read.Refusal)
    (next : A → Result (core.result.Result B frontier_read.Refusal)) :
    (do
      let branch ← core.result.Result.Insts.CoreOpsTry.branch result
      match branch with
      | .Continue value => next value
      | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual B (core.convert.FromSame frontier_read.Refusal) residual) = thenResult result next := by
  cases result <;> simp [thenResult, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def ReaderRefines {A B : Type}
    (native : Slice U8 → Result (core.result.Result (A × Slice U8) frontier_read.Refusal))
    (view : A → B) (model : Rd B) : Prop :=
  ∀ wire, ∃ out, native wire = ok out ∧ readView view out = model (toExecBytes wire.val)

def bindReader {A B : Type}
    (first : Slice U8 → Result (core.result.Result (A × Slice U8) frontier_read.Refusal))
    (next : A → Slice U8 → Result (core.result.Result (B × Slice U8) frontier_read.Refusal))
    (wire : Slice U8) : Result (core.result.Result (B × Slice U8) frontier_read.Refusal) := do
  let result ← first wire
  thenResult result (fun (value, rest) => next value rest)

theorem bind_reader_refines {A B X Y : Type}
    (first : Slice U8 → Result (core.result.Result (A × Slice U8) frontier_read.Refusal))
    (next : A → Slice U8 → Result (core.result.Result (B × Slice U8) frontier_read.Refusal))
    (viewA : A → X) (viewB : B → Y) (modelFirst : Rd X) (modelNext : X → Rd Y)
    (firstRefines : ReaderRefines first viewA modelFirst)
    (nextRefines : ∀ value, ReaderRefines (next value) viewB (modelNext (viewA value))) :
    ReaderRefines (bindReader first next) viewB (fun bytes => do
      let (value, rest) ← modelFirst bytes
      modelNext value rest) := by
  intro wire
  obtain ⟨firstOut, firstRun, firstModel⟩ := firstRefines wire
  cases firstOut with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_⟩
    · simp only [bindReader, firstRun, bind_ok, thenResult]
    · dsimp only
      rw [← firstModel]
      rfl
  | Ok pair =>
    rcases pair with ⟨value, rest⟩
    obtain ⟨out, ran, same⟩ := nextRefines value rest
    refine ⟨out, ?_, ?_⟩
    · simp only [bindReader, firstRun, bind_ok, thenResult, ran]
    · dsimp only
      rw [← firstModel]
      exact same

theorem pure_reader_refines {A B : Type} (value : A) (view : A → B) :
    ReaderRefines (fun wire => ok (.Ok (value, wire))) view
      (fun bytes => some (view value, bytes)) := by
  intro wire
  exact ⟨.Ok (value, wire), rfl, rfl⟩

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.try_result_eq
#print axioms SlotVerify.TowerWire.bind_reader_refines
#print axioms SlotVerify.TowerWire.pure_reader_refines
