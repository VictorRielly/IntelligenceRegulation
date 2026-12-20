import FrontierParentAdvance
import FrontierInitialLoop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierParentsRead

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open FrontierTables FrontierLoop
open ZK60.Exec (HIn Dig MTag)
open private Nodes from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem parent_nodes_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (level : Usize) (supported : level.val ≤ 30) (parents : Slice Usize)
    (children : ∀ position ∈ parents.val, 2 * position.val + 1 ≤ Usize.max)
    (nodes : alloc.vec.Vec NativeNode) (tree : Nodes)
    (same : NodesMatch (nodes.val.map nodeView) tree)
    (room : nodes.val.length + parents.val.length ≤ Usize.max) :
    ∃ result, frontier_expand.parent_nodes step hash (tag.node.map ofExecDig) level parents nodes = ok result ∧
      ResultsMatch (ParentOutput (nodes.val.length + parents.val.length)) result
        ((parents.val.map UScalar.val).foldlM (parentStep H tag level.val) tree) := by
  let body := fun state : ParentState => frontier_expand.parent_nodes_loop.body step hash
    (tag.node.map ofExecDig) level parents state.1 state.2
  let modelStep := fun tree (position : Usize) => parentStep H tag level.val tree position.val
  have atEnd (state : ParentState) (model : Nodes)
      (valid : ParentInv nodes.val.length parents.val.length state model) :
      ∃ value, body state = ok (done (.Ok value)) ∧
        ParentOutput (nodes.val.length + parents.val.length) value model := by
    have indexEq := valid.1
    have stop : ¬ state.2 < parents.len := by change ¬ state.2.val < parents.val.length; omega
    refine ⟨state.1, ?_, valid.2.1, valid.2.2⟩
    simp only [body, frontier_expand.parent_nodes_loop.body, stop, ↓reduceIte]
  have advance (index : Nat) (state : ParentState) (model : Nodes)
      (within : index < parents.val.length) (valid : ParentInv nodes.val.length index state model) :=
    parent_body_advance step hash H agrees tag level supported parents children nodes.val.length room
      index state model within valid
  have initial : ParentInv nodes.val.length 0 (nodes, 0#usize) tree :=
    ⟨rfl, same, by change nodes.val.length = nodes.val.length + 0; omega⟩
  obtain ⟨result, ran, related⟩ := indexed_try_loop parents.val modelStep body
    (ParentInv nodes.val.length) (ParentOutput (nodes.val.length + parents.val.length))
    atEnd advance parents.val.length 0 (nodes, 0#usize) tree (by simp) initial
  refine ⟨result, ?_, ?_⟩
  · simpa only [frontier_expand.parent_nodes, frontier_expand.parent_nodes_loop, body] using ran
  · rw [FrontierInitial.foldlM_map]
    simpa only [List.drop_zero] using related

end SlotVerify.FrontierParentsRead

#print axioms SlotVerify.FrontierParentsRead.parent_nodes_refines
