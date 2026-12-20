import FrontierParentNative
import FrontierTryLoop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierParentsRead

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (slice_read next_index)
open FrontierTables FrontierLoop
open FrontierRead (message)
open ZK60.Exec (HIn Dig MTag hashPair)
open private Nodes node from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

abbrev ParentState := alloc.vec.Vec NativeNode × Usize

def parentStep (H : HIn → Dig) (tag : MTag) (level : Nat) (tree : Nodes) (position : Nat) :
    Except String Nodes := do
  let left ← node tree level (2 * position)
  let right ← node tree level (2 * position + 1)
  .ok (tree.insert (level + 1, position) (hashPair H tag left right))

def ParentInv (base index : Nat) (state : ParentState) (tree : Nodes) : Prop :=
  state.2.val = index ∧ NodesMatch (state.1.val.map nodeView) tree ∧ state.1.val.length = base + index

def ParentOutput (size : Nat) (nodes : alloc.vec.Vec NativeNode) (tree : Nodes) : Prop :=
  NodesMatch (nodes.val.map nodeView) tree ∧ nodes.val.length = size

theorem parent_body_advance {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (level : Usize) (supported : level.val ≤ 30) (parents : Slice Usize)
    (children : ∀ position ∈ parents.val, 2 * position.val + 1 ≤ Usize.max)
    (base : Nat) (room : base + parents.val.length ≤ Usize.max)
    (index : Nat) (state : ParentState) (tree : Nodes)
    (within : index < parents.val.length) (valid : ParentInv base index state tree) :
    (∃ error, frontier_expand.parent_nodes_loop.body step hash (tag.node.map ofExecDig)
        level parents state.1 state.2 = ok (done (.Err error)) ∧
      parentStep H tag level.val tree parents.val[index].val = .error (message error)) ∨
    (∃ next nextTree, frontier_expand.parent_nodes_loop.body step hash (tag.node.map ofExecDig)
        level parents state.1 state.2 = ok (cont next) ∧
      parentStep H tag level.val tree parents.val[index].val = .ok nextTree ∧
      ParentInv base (index + 1) next nextTree) := by
  rcases valid with ⟨indexEq, nodesEq, nodeSize⟩
  let position := parents.val[index]
  have inside : state.2.val < parents.val.length := by omega
  have more : state.2 < parents.len := inside
  have readCurrent : Slice.index_usize parents state.2 = ok position := by
    simpa only [indexEq] using slice_read parents state.2 inside
  have member : position ∈ parents.val := List.getElem_mem ..
  obtain ⟨leftIndex, rightIndex, multiply, rightInc, leftValue, rightValue⟩ :=
    child_coordinates position (children position member)
  obtain ⟨left, leftRun, leftModel⟩ := node_read_refines state.1 level leftIndex tree nodesEq
  rw [leftValue] at leftModel
  cases left with
  | none =>
    refine Or.inl ⟨.MissingNode, ?_, ?_⟩
    · simp only [frontier_expand.parent_nodes_loop.body, more, ↓reduceIte,
        readCurrent, bind_ok, multiply, leftRun]
    · rw [parentStep, leftModel]
      rfl
  | some left =>
    obtain ⟨right, rightRun, rightModel⟩ := node_read_refines state.1 level rightIndex tree nodesEq
    rw [rightValue] at rightModel
    cases right with
    | none =>
      refine Or.inl ⟨.MissingNode, ?_, ?_⟩
      · simp only [frontier_expand.parent_nodes_loop.body, more, ↓reduceIte,
          readCurrent, bind_ok, multiply, leftRun, rightInc, rightRun]
      · rw [parentStep, leftModel]
        simp only [Bind.bind, Except.bind]
        rw [rightModel]
        rfl
    | some right =>
      obtain ⟨digest, hashRun, hashValue⟩ := parent_hash_refines step hash H agrees tag left right
      obtain ⟨levelNext, levelInc, levelValue⟩ := next_level level supported
      obtain ⟨newNodes, putRun, putValues, newNodesEq⟩ :=
        node_put_refines state.1 levelNext position digest tree nodesEq (by omega)
      rw [levelValue, hashValue] at newNodesEq
      obtain ⟨j, inc, moved⟩ := next_index state.2 parents.val.length inside parents.length_ineq
      let nextTree := tree.insert (level.val + 1, position.val)
        (hashPair H tag (toExecDig left) (toExecDig right))
      refine Or.inr ⟨(newNodes, j), nextTree, ?_, ?_, ?_⟩
      · simp only [frontier_expand.parent_nodes_loop.body, more, ↓reduceIte,
          readCurrent, bind_ok, multiply, leftRun, rightInc, rightRun, hashRun,
          levelInc, putRun, inc]
      · rw [parentStep, leftModel]
        simp only [Bind.bind, Except.bind]
        rw [rightModel]
      · refine ⟨by change j.val = index + 1; omega, newNodesEq, ?_⟩
        simp only [putValues, List.length_append, List.length_singleton, nodeSize]
        omega

end SlotVerify.FrontierParentsRead

#print axioms SlotVerify.FrontierParentsRead.parent_body_advance
