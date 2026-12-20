import SlotLoopInstalled
set_option autoImplicit false
namespace SlotVerify.Ordered
open Aeneas.Std slot_ir_eval
open ZK60.Exec (HIn Dig Tr MTag)
open ZK60.Exec.Block
open ZK60.J (Lane blocks)
open ZK60.J.Blk (jSlotsLoop selected)
open SlotIrEval (toWord)
open SlotVerify.Accumulate (modelAcc)
open SlotVerify.Whole (proofOf)
open SlotVerify.Routed (compactEndpoint)
open SlotVerify.Endpoint (project routesEveryDefinition loop_project)

private theorem view_rows (P : BlockParams) (a b i : Nat) (ps : List Proof) (entries : List slots_loop.CompletedSlot) :
    slotsView P i ps entries = slotsView (project P compactEndpoint a b) i ps entries := by
  induction ps generalizing i entries with
  | nil => rfl
  | cons p ps ih =>
    cases entries with
    | nil => rfl
    | cons entry rest =>
      simp only [slotsView, ih]
      rfl

theorem modelRun_rows (P : BlockParams) (a b : Nat) (names : U32 → String) (proofs : Slice Proof)
    (result : core.result.Result Completed slots_loop.LoopRefusal × Transcript × accumulator.Accumulator × slots_loop.History) :
    modelRun P names proofs result = modelRun (project P compactEndpoint a b) names proofs result := by
  rcases result with ⟨outcome, t, acc, history⟩
  cases outcome with
  | Ok done => simp only [modelRun, view_rows P a b]
  | Err first =>
    cases first with
    | mk slot why =>
      cases why with
      | TerminalLayout | TerminalRecord => rfl
      | Step reason => cases reason <;> rfl

theorem installed_loop_rows (H : HIn → Dig) (P : BlockParams) (a b k : Nat) (names : U32 → String)
    (proofs : Slice Proof) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History)
    (result : core.result.Result Completed slots_loop.LoopRefusal × Transcript × accumulator.Accumulator × slots_loop.History)
    (routing : routesEveryDefinition P k)
    (exactRun : modelRun (project P compactEndpoint a b) names proofs result =
      jSlotsLoop H (project P compactEndpoint a b) k (toWord history.beta) (toWord history.gamma) (toWord history.alpha)
        [] 0 (proofs.val.map proofOf) (modelAcc acc) [] (modelTr t)) :
    modelRun P names proofs result =
      jSlotsLoop H P k (toWord history.beta) (toWord history.gamma) (toWord history.alpha)
        [] 0 (proofs.val.map proofOf) (modelAcc acc) [] (modelTr t) := by
  rw [modelRun_rows P a b, exactRun]
  exact loop_project H P compactEndpoint a b k routing _ _ _ [] 0 _ _ [] _
end SlotVerify.Ordered
#print axioms SlotVerify.Ordered.installed_loop_rows
