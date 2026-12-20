import FrontierExpandBounds

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierExpand

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierTables FrontierLoop
open FrontierInitial (RecordsSized)
open FrontierRead (observe message)
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open D102.TranscriptBridge (toExecBytes)
open private Records Nodes readParentLevel from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def afterInitialNative {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (tag : MTag) (depth : Usize) (positions selected : alloc.vec.Vec Usize)
    (records : alloc.vec.Vec NativeRecord) (nodes : alloc.vec.Vec NativeNode)
    (wire : Slice U8) (root : NativeDigest) :
    Result (core.result.Result (alloc.vec.Vec U8) frontier_read.Refusal) := do
  let result ← frontier_expand.levels step hash (tag.node.map ofExecDig) depth selected nodes wire
  let flow ← core.result.Result.Insts.CoreOpsTry.branch result
  match flow with
  | core.ops.control_flow.ControlFlow.Continue pair =>
    let (tree, ending) := pair
    FrontierFinish.finishNative depth positions records tree ending root
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec U8) (core.convert.FromSame frontier_read.Refusal) residual

def afterInitialModel (H : HIn → Dig) (tag : MTag) (D : Columns)
    (positions selected : List Nat) (records : Records) (tree : Nodes) (wire : List UInt8) (root : Dig) :
    Except String (List UInt8) := do
  let (_, finalTree, ending) ← (List.range D.depth).foldlM
    (fun state level => readParentLevel H tag level state) (selected, tree, wire)
  FrontierFinish.finishModel D positions records finalTree ending root

theorem afterInitial_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (count rows : Nat) (depth : Usize) (supported : depth.val ≤ 30)
    (positions selected : alloc.vec.Vec Usize) (records : alloc.vec.Vec NativeRecord)
    (nodes : alloc.vec.Vec NativeNode) (wire : Slice U8) (root : NativeDigest)
    (modelRecords : Records) (tree : Nodes)
    (recordsSame : RecordsMatch (records.val.map recordView) modelRecords)
    (nodesSame : NodesMatch (nodes.val.map nodeView) tree)
    (sized : RecordsSized (8 * rows + 32) modelRecords)
    (selectedBound : selected.val.length ≤ count)
    (storage : nodes.val.length + 2 * count * depth.val ≤ Usize.max)
    (outputRoom : positions.val.length * FrontierRestore.recordWidth rows depth.val ≤ Usize.max) :
    ∃ result, afterInitialNative step hash tag depth positions selected records nodes wire root = ok result ∧
      observe (fun out => toExecBytes out.val) result =
        afterInitialModel H tag ⟨count, rows, depth.val⟩ (positions.val.map UScalar.val)
          (selected.val.map UScalar.val) modelRecords tree (toExecBytes wire.val) (toExecDig root) := by
  obtain ⟨levels, levelRun, related⟩ := FrontierLevel.levels_refines step hash H agrees tag count depth
    supported selected nodes wire tree nodesSame selectedBound storage
  cases levels with
  | Err error =>
    refine ⟨.Err error, ?_, ?_⟩
    · simp only [afterInitialNative, levelRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · change (List.range depth.val).foldlM (fun state level => readParentLevel H tag level state)
        (selected.val.map UScalar.val, tree, toExecBytes wire.val) = .error (message error) at related
      rw [afterInitialModel, related]
      rfl
  | Ok pair =>
    rcases pair with ⟨finalNodes, ending⟩
    rcases related with ⟨⟨finalSelected, finalTree, endingBytes⟩, modelRun, finalRelated, endingEq⟩
    obtain ⟨result, finishRun, finishModel⟩ := FrontierFinish.finish_refines count rows depth positions
      records finalNodes ending root modelRecords finalTree recordsSame finalRelated sized outputRoom
    refine ⟨result, ?_, ?_⟩
    · simp only [afterInitialNative, levelRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        uncurry_apply_pair, finishRun]
    · rw [afterInitialModel, modelRun]
      rw [endingEq] at finishModel
      exact finishModel

end SlotVerify.FrontierExpand

#print axioms SlotVerify.FrontierExpand.afterInitial_refines
