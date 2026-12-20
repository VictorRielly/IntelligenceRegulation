import FrontierRestoreAdvance

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open FrontierTables FrontierLoop
open FrontierInitial (RecordsSized)
open D102.TranscriptBridge (toExecBytes)
open private Records Nodes readRestored from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem restore_refines (count rows : Nat) (depth : Usize) (positions : Slice Usize)
    (records : Slice NativeRecord) (nodes : Slice NativeNode) (modelRecords : Records) (tree : Nodes)
    (recordsSame : RecordsMatch (records.val.map recordView) modelRecords)
    (nodesSame : NodesMatch (nodes.val.map nodeView) tree)
    (sized : RecordsSized (8 * rows + 32) modelRecords)
    (room : positions.val.length * recordWidth rows depth.val ≤ Usize.max) :
    ∃ result, frontier_expand.restore depth positions records nodes = ok result ∧
      ResultsMatch (PathOutput (positions.val.length * recordWidth rows depth.val)) result
        ((positions.val.map UScalar.val).foldlM (restoreStep ⟨count, rows, depth.val⟩ modelRecords tree) []) := by
  let body := fun state : RestoreState => frontier_expand.restore_loop.body depth positions records nodes state.1 state.2
  let modelStep := fun bytes (position : Usize) => restoreStep ⟨count, rows, depth.val⟩ modelRecords tree bytes position.val
  have atEnd (state : RestoreState) (bytes : List UInt8)
      (valid : RestoreInv (recordWidth rows depth.val) positions.val.length state bytes) :
      ∃ value, body state = ok (done (.Ok value)) ∧
        PathOutput (positions.val.length * recordWidth rows depth.val) value bytes := by
    have indexEq := valid.1
    have stop : ¬ state.2 < positions.len := by change ¬ state.2.val < positions.val.length; omega
    refine ⟨state.1, ?_, valid.2.1, valid.2.2⟩
    simp only [body, frontier_expand.restore_loop.body, stop, ↓reduceIte]
  have advance (index : Nat) (state : RestoreState) (bytes : List UInt8)
      (within : index < positions.val.length) (valid : RestoreInv (recordWidth rows depth.val) index state bytes) :=
    restore_body_advance count rows depth positions records nodes modelRecords tree recordsSame nodesSame
      sized room index state bytes within valid
  have initial : RestoreInv (recordWidth rows depth.val) 0 (alloc.vec.Vec.new U8, 0#usize) [] := by
    refine ⟨rfl, rfl, ?_⟩
    simp
  obtain ⟨result, ran, related⟩ := indexed_try_loop positions.val modelStep body
    (RestoreInv (recordWidth rows depth.val)) (PathOutput (positions.val.length * recordWidth rows depth.val))
    atEnd advance positions.val.length 0 (alloc.vec.Vec.new U8, 0#usize) [] (by simp) initial
  refine ⟨result, ?_, ?_⟩
  · simpa only [frontier_expand.restore, frontier_expand.restore_loop, body] using ran
  · rw [FrontierInitial.foldlM_map]
    simpa only [List.drop_zero] using related

theorem restore_observes (count rows : Nat) (depth : Usize) (positions : Slice Usize)
    (records : Slice NativeRecord) (nodes : Slice NativeNode) (modelRecords : Records) (tree : Nodes)
    (recordsSame : RecordsMatch (records.val.map recordView) modelRecords)
    (nodesSame : NodesMatch (nodes.val.map nodeView) tree)
    (sized : RecordsSized (8 * rows + 32) modelRecords)
    (room : positions.val.length * recordWidth rows depth.val ≤ Usize.max) :
    ∃ result, frontier_expand.restore depth positions records nodes = ok result ∧
      FrontierRead.observe (fun out => toExecBytes out.val) result =
        (do let restored ← (positions.val.map UScalar.val).mapM (readRestored ⟨count, rows, depth.val⟩ modelRecords tree)
            .ok restored.flatten) := by
  obtain ⟨result, ran, related⟩ := restore_refines count rows depth positions records nodes modelRecords tree
    recordsSame nodesSame sized room
  refine ⟨result, ran, ?_⟩
  rw [← restoration_fold]
  cases result with
  | Err error => exact related.symm
  | Ok out =>
    rcases related with ⟨bytes, modelRun, view, _⟩
    rw [modelRun]
    exact congrArg Except.ok view

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.restore_refines
#print axioms SlotVerify.FrontierRestore.restore_observes
