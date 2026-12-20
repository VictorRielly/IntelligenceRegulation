import FrontierLevelsAdvance

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierLevel

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open FrontierTables FrontierLoop
open ZK60.Exec (HIn Dig MTag)
open D102.TranscriptBridge (toExecBytes)
open private Nodes readParentLevel from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem levels_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (count : Nat) (depth : Usize) (supported : depth.val ≤ 30)
    (selected : alloc.vec.Vec Usize) (nodes : alloc.vec.Vec NativeNode) (wire : Slice U8)
    (tree : Nodes) (same : NodesMatch (nodes.val.map nodeView) tree)
    (selectedBound : selected.val.length ≤ count)
    (budget : nodes.val.length + 2 * count * depth.val ≤ Usize.max) :
    ∃ result, frontier_expand.levels step hash (tag.node.map ofExecDig) depth selected nodes wire = ok result ∧
      ResultsMatch LevelsOutput result ((List.range depth.val).foldlM
        (fun state level => readParentLevel H tag level state)
        (selected.val.map UScalar.val, tree, toExecBytes wire.val)) := by
  let body := fun state : LevelsState => frontier_expand.levels_loop.body step hash
    (tag.node.map ofExecDig) depth state.1 state.2.1 state.2.2.1 state.2.2.2
  let modelStep := fun model level => readParentLevel H tag level model
  have atEnd (state : LevelsState) (model : ModelState)
      (valid : LevelsInv count depth.val (List.range depth.val).length state model) :
      ∃ value, body state = ok (done (.Ok value)) ∧ LevelsOutput value model := by
    have indexEq : state.2.2.2.val = depth.val := by
      simpa only [List.length_range] using valid.1
    have stop : ¬ state.2.2.2 < depth := by change ¬ state.2.2.2.val < depth.val; omega
    refine ⟨(state.2.1, state.2.2.1), ?_, valid.2.2.1, valid.2.2.2.1⟩
    simp only [body, frontier_expand.levels_loop.body, stop, ↓reduceIte]
  have advance (index : Nat) (state : LevelsState) (model : ModelState)
      (within : index < (List.range depth.val).length) (valid : LevelsInv count depth.val index state model) :
      (∃ error, body state = ok (done (.Err error)) ∧
        modelStep model (List.range depth.val)[index] = .error (FrontierRead.message error)) ∨
      (∃ next newModel, body state = ok (cont next) ∧
        modelStep model (List.range depth.val)[index] = .ok newModel ∧
        LevelsInv count depth.val (index + 1) next newModel) := by
    have below : index < depth.val := by simpa only [List.length_range] using within
    simpa only [List.getElem_range] using
      levels_body_advance step hash H agrees tag count depth supported index state model below valid
  let state : LevelsState := (selected, nodes, wire, 0#usize)
  let model : ModelState := (selected.val.map UScalar.val, tree, toExecBytes wire.val)
  have initial : LevelsInv count depth.val 0 state model := by
    refine ⟨rfl, rfl, same, rfl, selectedBound, ?_⟩
    simpa only [state, Nat.sub_zero] using budget
  obtain ⟨result, ran, related⟩ := indexed_try_loop (List.range depth.val) modelStep body
    (LevelsInv count depth.val) LevelsOutput atEnd advance depth.val 0 state model
    (by simp) initial
  refine ⟨result, ?_, ?_⟩
  · simpa only [frontier_expand.levels, frontier_expand.levels_loop, body, state] using ran
  · simpa only [List.drop_zero] using related

end SlotVerify.FrontierLevel

#print axioms SlotVerify.FrontierLevel.levels_refines
