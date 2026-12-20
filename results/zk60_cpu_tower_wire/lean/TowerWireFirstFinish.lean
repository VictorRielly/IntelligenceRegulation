import TowerWirePairedNative
import TowerWirePairedComplete
import TowerWireValue
import FrontierPayloadNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec

def firstOf (first : tower_first.First) : FirstRungP :=
  ⟨toExecDig first.w2_root, foldOf first.fold, first.columns.val.map oldColumnOf⟩

def firstEndNative (root : Array U8 32#usize) (fold : tower_read.Fold)
    (columns : alloc.vec.Vec tower_first.OldColumn) (aRest hRest : Slice U8) :
    Result (core.result.Result tower_first.First frontier_read.Refusal) := do
  let aEmpty ← core.slice.Slice.is_empty aRest
  if aEmpty then
    let hEmpty ← core.slice.Slice.is_empty hRest
    if hEmpty then ok (.Ok ⟨root, fold, columns⟩) else ok (.Err .PayloadExtent)
  else ok (.Err .PayloadExtent)

theorem first_end_refines (root : Array U8 32#usize) (fold : tower_read.Fold)
    (columns : alloc.vec.Vec tower_first.OldColumn) (aRest hRest : Slice U8) :
    ValueRefines (firstEndNative root fold columns aRest hRest) firstOf
      (if toExecBytes aRest.val = [] ∧ toExecBytes hRest.val = [] then
        some (⟨toExecDig root, foldOf fold, columns.val.map oldColumnOf⟩ : FirstRungP) else none) := by
  by_cases aEmpty : toExecBytes aRest.val = []
  · by_cases hEmpty : toExecBytes hRest.val = []
    · refine ⟨.Ok ⟨root, fold, columns⟩, ?_, ?_⟩
      · simp only [firstEndNative, FrontierPayload.slice_empty_refines, aEmpty, hEmpty,
          List.isEmpty_nil, bind_ok, ↓reduceIte]
      · simp only [observe, firstOf, aEmpty, hEmpty, and_self, ↓reduceIte]
    · refine ⟨.Err .PayloadExtent, ?_, ?_⟩
      · have hTest := List.isEmpty_eq_false_iff.mpr hEmpty
        simp only [firstEndNative, FrontierPayload.slice_empty_refines, aEmpty, hTest,
          List.isEmpty_nil, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · simp only [observe, aEmpty, hEmpty, and_false, ↓reduceIte]
  · refine ⟨.Err .PayloadExtent, ?_, ?_⟩
    · have aTest := List.isEmpty_eq_false_iff.mpr aEmpty
      simp only [firstEndNative, FrontierPayload.slice_empty_refines, aTest, bind_ok,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [observe, aEmpty, false_and, ↓reduceIte]

def firstFinishNative (g : tower_first.Geometry) (root : Array U8 32#usize) (fold : tower_read.Fold)
    (positions : Slice Usize) (a h : Slice U8) :=
  bindValue (tower_first.paired g.a g.h positions a h) fun triple =>
    firstEndNative root fold triple.1 triple.2.1 triple.2.2

def firstFinishModel (aShape hShape : Cols) (root : ZK60.Exec.Dig) (fold : FoldP)
    (positions : List Nat) (a h : List UInt8) : Option FirstRungP := do
  let (columns, aRest, hRest) ← pairedModel aShape hShape positions a h
  if aRest = [] ∧ hRest = [] then some ⟨root, fold, columns⟩ else none

theorem first_finish_refines (g : tower_first.Geometry) (root : Array U8 32#usize) (fold : tower_read.Fold)
    (positions : Slice Usize) (a h : Slice U8)
    (aDepth : g.a.depth.val ≤ 30) (hDepth : g.h.depth.val ≤ 30) :
    ValueRefines (firstFinishNative g root fold positions a h) firstOf
      (firstFinishModel (colsOf g.a) (colsOf g.h) (toExecDig root) (foldOf fold)
        (positions.val.map UScalar.val) (toExecBytes a.val) (toExecBytes h.val)) := by
  unfold firstFinishNative firstFinishModel
  refine bind_value_refines _ _
    (fun triple : alloc.vec.Vec tower_first.OldColumn × Slice U8 × Slice U8 =>
      (triple.1.val.map oldColumnOf, toExecBytes triple.2.1.val, toExecBytes triple.2.2.val))
    firstOf _ (fun triple => if triple.2.1 = [] ∧ triple.2.2 = [] then
      some (⟨toExecDig root, foldOf fold, triple.1⟩ : FirstRungP) else none) ?_ ?_
  · exact paired_refines g.a g.h positions aDepth hDepth a h
  · intro triple
    rcases triple with ⟨columns, aRest, hRest⟩
    exact first_end_refines root fold columns aRest hRest

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.first_end_refines
#print axioms SlotVerify.TowerWire.first_finish_refines
