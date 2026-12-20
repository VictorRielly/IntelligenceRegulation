import FrontierFinishModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierFinish

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierTables
open FrontierRestore (recordWidth)
open FrontierInitial (RecordsSized)
open FrontierRead (observe message)
open D102.TranscriptBridge (toExecBytes)
open private Records Nodes from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private CpuMerkleAuthenticate.digest_ne from CpuMerkleAuthenticateBridge

theorem finish_refines (count rows : Nat) (depth : Usize) (positions : alloc.vec.Vec Usize)
    (records : alloc.vec.Vec NativeRecord) (nodes : alloc.vec.Vec NativeNode)
    (ending : Slice U8) (root : NativeDigest) (modelRecords : Records) (tree : Nodes)
    (recordsSame : RecordsMatch (records.val.map recordView) modelRecords)
    (nodesSame : NodesMatch (nodes.val.map nodeView) tree)
    (sized : RecordsSized (8 * rows + 32) modelRecords)
    (room : positions.val.length * recordWidth rows depth.val ≤ Usize.max) :
    ∃ result, finishNative depth positions records nodes ending root = ok result ∧
      observe (fun out => toExecBytes out.val) result =
        finishModel ⟨count, rows, depth.val⟩ (positions.val.map UScalar.val) modelRecords tree
          (toExecBytes ending.val) (toExecDig root) := by
  have nodeSame : NodesMatch (nodes.deref.val.map nodeView) tree := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using nodesSame
  obtain ⟨found, nodeRun, nodeModel⟩ := FrontierRestore.node_slice_read nodes.deref depth 0#usize tree nodeSame
  simp only [show (0#usize).val = 0 from rfl] at nodeModel
  cases found with
  | none =>
    refine ⟨.Err .MissingNode, ?_, ?_⟩
    · simp only [finishNative, nodeRun, bind_ok]
    · simp [finishModel, nodeModel, observe, message, Bind.bind, Except.bind]
  | some actual =>
    by_cases empty : (toExecBytes ending.val).isEmpty = true
    · by_cases different : toExecDig actual ≠ toExecDig root
      · refine ⟨.Err .RootOrExtent, ?_, ?_⟩
        · simp only [finishNative, nodeRun, bind_ok, FrontierPayload.slice_empty_refines,
            empty, ↓reduceIte]
          simp [CpuMerkleAuthenticate.digest_ne, different]
        · simp [finishModel, nodeModel, observe, message, Bind.bind, Except.bind, empty, different]
      · obtain ⟨result, restoredRun, restoredModel⟩ := FrontierRestore.restore_observes count rows depth
          positions.deref records.deref nodes.deref modelRecords tree
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using recordsSame) nodeSame sized
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using room)
        have equality : toExecDig actual = toExecDig root := not_ne_iff.mp different
        refine ⟨result, ?_, ?_⟩
        · simp only [finishNative, nodeRun, bind_ok, FrontierPayload.slice_empty_refines,
            empty, ↓reduceIte]
          simp [CpuMerkleAuthenticate.digest_ne, equality, restoredRun]
        · simpa [finishModel, nodeModel, Bind.bind, Except.bind, empty, equality,
            alloc.vec.Vec.deref, Slice.from_val] using restoredModel
    · refine ⟨.Err .RootOrExtent, ?_, ?_⟩
      · simp only [finishNative, nodeRun, bind_ok, FrontierPayload.slice_empty_refines,
          empty, Bool.false_eq_true, ↓reduceIte]
      · simp [finishModel, nodeModel, observe, message, Bind.bind, Except.bind, empty]

end SlotVerify.FrontierFinish

#print axioms SlotVerify.FrontierFinish.finish_refines
