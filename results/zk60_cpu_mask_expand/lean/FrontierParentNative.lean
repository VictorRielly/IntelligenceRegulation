import FrontierParentHash
import FrontierParentBounds

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierParentsRead

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (spec_success)
open FrontierTables
open ZK60.Exec (Dig)
open private Nodes node from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem node_read_refines (nodes : alloc.vec.Vec NativeNode) (level position : Usize)
    (tree : Nodes) (same : NodesMatch (nodes.val.map nodeView) tree) :
    ∃ value, frontier_tables.node_get nodes.deref level position = ok value ∧
      node tree level.val position.val =
        match value with
        | none => .error "missing frontier node"
        | some digest => .ok (toExecDig digest) := by
  obtain ⟨value, ran, view⟩ := node_get_refines nodes.deref level position tree
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using same)
  refine ⟨value, ran, ?_⟩
  unfold node
  change value.map toExecDig = tree.get? (level.val, position.val) at view
  rw [← view]
  cases value <;> rfl

theorem child_coordinates (position : Usize) (room : 2 * position.val + 1 ≤ Usize.max) :
    ∃ left right, 2#usize * position = ok left ∧ left + 1#usize = ok right ∧
      left.val = 2 * position.val ∧ right.val = 2 * position.val + 1 := by
  obtain ⟨left, multiplied, leftValue⟩ := spec_success
    (Usize.mul_spec (x := 2#usize) (y := position) (by change 2 * position.val ≤ Usize.max; omega))
  have leftEq : left.val = 2 * position.val := leftValue
  obtain ⟨right, incremented, rightValue⟩ := spec_success
    (Usize.add_spec (x := left) (y := 1#usize) (by change left.val + 1 ≤ Usize.max; omega))
  refine ⟨left, right, multiplied, incremented, leftEq, ?_⟩
  change right.val = left.val + 1 at rightValue
  omega

theorem next_level (level : Usize) (supported : level.val ≤ 30) :
    ∃ next, level + 1#usize = ok next ∧ next.val = level.val + 1 := by
  have room : 31 ≤ Usize.max := by scalar_tac
  have fits : level.val + (1#usize).val ≤ Usize.max := by
    change level.val + 1 ≤ Usize.max
    omega
  exact spec_success (Usize.add_spec (x := level) (y := 1#usize) fits)

end SlotVerify.FrontierParentsRead

#print axioms SlotVerify.FrontierParentsRead.node_read_refines
#print axioms SlotVerify.FrontierParentsRead.child_coordinates
#print axioms SlotVerify.FrontierParentsRead.next_level
