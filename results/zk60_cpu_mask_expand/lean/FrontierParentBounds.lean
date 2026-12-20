import FrontierParents

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositions

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (sortedUnique_exact)

theorem usize_child_room (value : Usize) : 2 * (value.val / 2) + 1 ≤ Usize.max := by
  have valueBound : value.val ≤ Usize.max := by scalar_tac
  have maximum : Usize.max = 2 * (Usize.max / 2) + 1 := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [Usize.max, Usize.numBits, UScalarTy.numBits, h]
  have halves := Nat.div_le_div_right valueBound (c := 2)
  omega

theorem parents_child_room (selected : Slice Usize) (parents : alloc.vec.Vec Usize)
    (ran : frontier_positions.parents selected = ok parents) :
    ∀ p ∈ parents.val, 2 * p.val + 1 ≤ Usize.max := by
  obtain ⟨actual, actualRun, view, _⟩ := parents_refines selected
  have same : actual = parents := Result.ok_injective (actualRun.symm.trans ran)
  rw [same] at view
  intro p member
  have mapped : p.val ∈ parents.val.map UScalar.val := List.mem_map.mpr ⟨p, member, rfl⟩
  rw [view] at mapped
  have sourceMember := (sortedUnique_exact ((selected.val.map UScalar.val).map (fun n => n / 2))).2 p.val
  change p.val ∈ modelSelected ((selected.val.map UScalar.val).map (fun n => n / 2)) ↔ _ at sourceMember
  obtain ⟨n, inNumbers, halfEq⟩ := List.mem_map.mp (sourceMember.mp mapped)
  obtain ⟨value, _, valueEq⟩ := List.mem_map.mp inNumbers
  have parentEq : p.val = value.val / 2 := by rw [valueEq]; exact halfEq.symm
  rw [parentEq]
  exact usize_child_room value

end SlotVerify.FrontierPositions

#print axioms SlotVerify.FrontierPositions.usize_child_room
#print axioms SlotVerify.FrontierPositions.parents_child_room
