import FrontierInitialStep

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierInitial

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (slice_read next_index)
open FrontierTables
open FrontierRead (observe message)
open ZK60.Exec (HIn Dig MTag)
open D102.TranscriptBridge (toExecBytes)

theorem initial_body_advance {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (count depth : Nat) (rows payloadLength : Usize) (selected : Slice Usize)
    (lengthEq : payloadLength.val = 8 * rows.val + 32)
    (index : Nat) (state : NativeState) (model : ModelState)
    (within : index < selected.val.length) (valid : InitialInv index state model) :
    (∃ error, frontier_initial.initial_loop.body step hash (tag.leaf.map ofExecDig)
        rows payloadLength selected state.1 state.2.1 state.2.2.1 state.2.2.2 =
          ok (done (.Err error)) ∧
      initialStep H tag ⟨count, rows.val, depth⟩ model selected.val[index].val = .error (message error)) ∨
    (∃ next newModel, frontier_initial.initial_loop.body step hash (tag.leaf.map ofExecDig)
        rows payloadLength selected state.1 state.2.1 state.2.2.1 state.2.2.2 = ok (cont next) ∧
      initialStep H tag ⟨count, rows.val, depth⟩ model selected.val[index].val = .ok newModel ∧
      InitialInv (index + 1) next newModel) := by
  rcases valid with ⟨indexEq, wireEq, recordsEq, nodesEq, recordSize, nodeSize⟩
  let position := selected.val[index]
  have inside : state.2.2.2.val < selected.val.length := by omega
  have more : state.2.2.2 < selected.len := inside
  have readCurrent : Slice.index_usize selected state.2.2.2 = ok position := by
    simpa only [indexEq] using slice_read selected state.2.2.2 inside
  obtain ⟨read, readRun, readModel⟩ := initial_one_refines step hash H agrees tag count depth
    rows payloadLength state.1 lengthEq
  rw [wireEq] at readModel
  cases read with
  | Err error =>
    refine Or.inl ⟨error, ?_, ?_⟩
    · simp only [frontier_initial.initial_loop.body, more, ↓reduceIte, readCurrent,
        bind_ok, readRun, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · rw [initialStep_read, ← readModel]
      rfl
  | Ok triple =>
    rcases triple with ⟨payload, digest, rest⟩
    have recordRoom : state.2.1.val.length < Usize.max := by
      have := selected.length_ineq
      omega
    have nodeRoom : state.2.2.1.val.length < Usize.max := by
      have := selected.length_ineq
      omega
    obtain ⟨newRecords, putRecord, recordValues, newRecordsEq⟩ :=
      record_put_refines state.2.1 position payload model.1 recordsEq recordRoom
    obtain ⟨newNodes, putNode, nodeValues, newNodesEq⟩ :=
      node_put_refines state.2.2.1 0#usize position digest model.2.1 nodesEq nodeRoom
    obtain ⟨j, inc, moved⟩ := next_index state.2.2.2 selected.val.length inside selected.length_ineq
    let newModel : ModelState :=
      (model.1.insert position.val (toExecBytes payload.val),
        model.2.1.insert (0, position.val) (toExecDig digest), toExecBytes rest.val)
    refine Or.inr ⟨(rest, newRecords, newNodes, j), newModel, ?_, ?_, ?_⟩
    · simp only [frontier_initial.initial_loop.body, more, ↓reduceIte, readCurrent,
        bind_ok, readRun, core.result.Result.Insts.CoreOpsTry.branch,
        uncurry_apply_pair, putRecord, putNode, inc]
    · rw [initialStep_read, ← readModel]
      rfl
    · refine ⟨by change j.val = index + 1; omega, rfl, newRecordsEq, newNodesEq, ?_, ?_⟩
      · simp only [recordValues, List.length_append, List.length_singleton, recordSize]
      · simp only [nodeValues, List.length_append, List.length_singleton, nodeSize]

end SlotVerify.FrontierInitial

#print axioms SlotVerify.FrontierInitial.initial_body_advance
