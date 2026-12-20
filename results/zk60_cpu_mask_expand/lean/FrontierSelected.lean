import FrontierInsert

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositions

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (indexed_loop slice_read next_index)

theorem position_deref (v : alloc.vec.Vec Usize) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem sorted_unique_refines (positions : Slice Usize) :
    ∃ out, frontier_positions.sorted_unique positions = ok out ∧
      out.val.map UScalar.val = modelSelected (positions.val.map UScalar.val) ∧
      out.val.length ≤ positions.val.length := by
  let body := fun s : alloc.vec.Vec Usize × Usize =>
    frontier_positions.sorted_unique_loop.body positions s.1 s.2
  let inv := fun j (out : alloc.vec.Vec Usize) (m : List Nat) =>
    out.val.length ≤ j ∧ out.val.map UScalar.val = m
  have atEnd (out : alloc.vec.Vec Usize) (i : Usize) (ending : i.val = positions.val.length) :
      body (out, i) = ok (done out) := by
    have stop : ¬ i < positions.len := by change ¬ i.val < positions.val.length; omega
    simp only [body, frontier_positions.sorted_unique_loop.body, stop, ↓reduceIte]
  have advance (out : alloc.vec.Vec Usize) (i : Usize) (m : List Nat)
      (within : i.val < positions.val.length) (valid : inv i.val out m) :
      ∃ next j, body (out, i) = ok (cont (next, j)) ∧ j.val = i.val + 1 ∧
        inv j.val next (modelInsert positions.val[i.val].val m) := by
    have oldBound : out.val.length ≤ i.val := valid.1
    have fullBound : positions.val.length ≤ Usize.max := positions.length_ineq
    have room : out.deref.val.length + 1 ≤ Usize.max := by rw [position_deref]; omega
    obtain ⟨next, inserted, view, bounded⟩ := insert_position_refines positions.val[i.val] out.deref room
    simp only [position_deref] at view bounded
    obtain ⟨j, inc, moved⟩ := next_index i positions.val.length within fullBound
    have more : i < positions.len := within
    refine ⟨next, j, ?_, moved, ?_, ?_⟩
    · simp only [body, frontier_positions.sorted_unique_loop.body, more, ↓reduceIte,
        slice_read positions i within, bind_ok, inserted, inc]
    · omega
    · rw [view, valid.2]
  have initial : inv 0 (alloc.vec.Vec.new Usize) [] := by
    simp [inv, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
  obtain ⟨out, ran, bounded, view⟩ := indexed_loop positions.val
    (fun m x => modelInsert x.val m) body inv atEnd advance positions.val.length
    (alloc.vec.Vec.new Usize) 0#usize [] (by simp) initial
  refine ⟨out, ?_, ?_, bounded⟩
  · simpa only [frontier_positions.sorted_unique, frontier_positions.sorted_unique_loop, body] using ran
  · rw [selected_fold]
    simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, List.foldl_map] using view

end SlotVerify.FrontierPositions

#print axioms SlotVerify.FrontierPositions.position_deref
#print axioms SlotVerify.FrontierPositions.sorted_unique_refines
