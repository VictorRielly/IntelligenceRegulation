import FrontierLevelBudget

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierLevel

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (next_index)
open FrontierTables FrontierLoop
open FrontierRead (message)
open ZK60.Exec (HIn Dig MTag)
open D102.TranscriptBridge (toExecBytes)
open private readParentLevel from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

abbrev LevelsState := alloc.vec.Vec Usize × alloc.vec.Vec NativeNode × Slice U8 × Usize
abbrev LevelsNativeOutput := alloc.vec.Vec NativeNode × Slice U8

def LevelsInv (count depth index : Nat) (state : LevelsState) (model : ModelState) : Prop :=
  state.2.2.2.val = index ∧ state.1.val.map UScalar.val = model.1 ∧
    NodesMatch (state.2.1.val.map nodeView) model.2.1 ∧
    toExecBytes state.2.2.1.val = model.2.2 ∧ state.1.val.length ≤ count ∧
    state.2.1.val.length + 2 * count * (depth - index) ≤ Usize.max

def LevelsOutput (native : LevelsNativeOutput) (model : ModelState) : Prop :=
  NodesMatch (native.1.val.map nodeView) model.2.1 ∧ toExecBytes native.2.val = model.2.2

theorem levels_body_advance {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (count : Nat) (depth : Usize) (supported : depth.val ≤ 30)
    (index : Nat) (state : LevelsState) (model : ModelState)
    (within : index < depth.val) (valid : LevelsInv count depth.val index state model) :
    (∃ error, frontier_expand.levels_loop.body step hash (tag.node.map ofExecDig) depth
        state.1 state.2.1 state.2.2.1 state.2.2.2 = ok (done (.Err error)) ∧
      readParentLevel H tag index model = .error (message error)) ∨
    (∃ next newModel, frontier_expand.levels_loop.body step hash (tag.node.map ofExecDig) depth
        state.1 state.2.1 state.2.2.1 state.2.2.2 = ok (cont next) ∧
      readParentLevel H tag index model = .ok newModel ∧ LevelsInv count depth.val (index + 1) next newModel) := by
  rcases valid with ⟨indexEq, selectedEq, nodesEq, wireEq, selectedBound, budget⟩
  have inside : state.2.2.2.val < depth.val := by omega
  have more : state.2.2.2 < depth := inside
  have selectedSize : state.1.deref.val.length = state.1.val.length := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
  have selectedView : state.1.deref.val.map UScalar.val = model.1 := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using selectedEq
  have room : state.2.1.val.length + 2 * state.1.deref.val.length ≤ Usize.max := by
    rw [selectedSize]
    exact level_room Usize.max count depth.val index state.2.1.val.length state.1.val.length
      within selectedBound budget
  obtain ⟨result, run, related⟩ := parent_level_refines step hash H agrees tag state.2.2.2 (by omega)
    state.1.deref state.2.1 state.2.2.1 model.2.1 nodesEq room
  rw [indexEq, selectedView, wireEq] at related
  cases result with
  | Err error =>
    refine Or.inl ⟨error, ?_, related⟩
    simp only [frontier_expand.levels_loop.body, more, ↓reduceIte, run, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | Ok triple =>
    rcases triple with ⟨parents, nextNodes, rest⟩
    rcases related with ⟨newModel, modelRun, parentsEq, nextNodesEq, restEq, parentsBound, growth⟩
    change parents.val.length ≤ state.1.deref.val.length at parentsBound
    change nextNodes.val.length ≤ state.2.1.val.length + 2 * state.1.deref.val.length at growth
    rw [selectedSize] at parentsBound growth
    obtain ⟨j, inc, moved⟩ := next_index state.2.2.2 depth.val inside (by scalar_tac)
    refine Or.inr ⟨(parents, nextNodes, rest, j), newModel, ?_, modelRun, ?_⟩
    · simp only [frontier_expand.levels_loop.body, more, ↓reduceIte, run, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, inc]
    · refine ⟨by change j.val = index + 1; omega, parentsEq, nextNodesEq, restEq, ?_, ?_⟩
      · change parents.val.length ≤ count
        omega
      · change nextNodes.val.length + 2 * count * (depth.val - (index + 1)) ≤ Usize.max
        exact level_budget_next Usize.max count depth.val index state.2.1.val.length
          state.1.val.length nextNodes.val.length within selectedBound budget growth

end SlotVerify.FrontierLevel

#print axioms SlotVerify.FrontierLevel.levels_body_advance
