import FrontierPositionModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositions

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (spec_success slice_read next_index)

def stateBound (out : alloc.vec.Vec Usize) (inserted : Bool) (index : Nat) : Prop :=
  out.val.length ≤ index + 1 ∧ (inserted = false → out.val.length = index)

theorem push_value (out : alloc.vec.Vec Usize) (key : Usize) (fits : out.val.length < Usize.max) :
    ∃ next, alloc.vec.Vec.push out key = ok next ∧ next.val = out.val ++ [key] :=
  spec_success (alloc.vec.Vec.push_spec out key fits)

theorem insert_body_refines (key : Usize) (positions : Slice Usize)
    (room : positions.val.length + 1 ≤ Usize.max)
    (out : alloc.vec.Vec Usize) (inserted : Bool) (i : Usize)
    (inside : i.val < positions.val.length) (valid : stateBound out inserted i.val) :
    ∃ next flag j, frontier_positions.insert_position_loop.body key positions out inserted i =
        ok (cont (next, flag, j)) ∧ j.val = i.val + 1 ∧ stateBound next flag j.val ∧
      (next.val.map UScalar.val, flag) =
        insertStep key.val (out.val.map UScalar.val, inserted) positions.val[i.val].val := by
  let current := positions.val[i.val]
  have more : i < positions.len := inside
  have readCurrent : Slice.index_usize positions i = ok current := slice_read positions i inside
  obtain ⟨j, inc, moved⟩ := next_index i positions.val.length inside (by omega)
  cases inserted with
  | true =>
    have oldBound : out.val.length ≤ i.val + 1 := valid.1
    obtain ⟨next, pushed, values⟩ := push_value out current (by omega)
    refine ⟨next, true, j, ?_, moved, ?_, ?_⟩
    · simp only [frontier_positions.insert_position_loop.body, more, ↓reduceIte,
        readCurrent, bind_ok, Bool.false_eq_true, uncurry_apply_pair, pushed, inc]
    · simp only [stateBound, values, List.length_append, List.length_singleton, moved,
        Bool.true_eq_false, false_implies, and_true]
      omega
    · simp [insertStep, values, current]
  | false =>
    have oldLength : out.val.length = i.val := valid.2 rfl
    by_cases smaller : key < current
    · obtain ⟨middle, firstPush, middleValues⟩ := push_value out key (by omega)
      have middleLength : middle.val.length = i.val + 1 := by simp [middleValues, oldLength]
      obtain ⟨next, secondPush, values⟩ := push_value middle current (by omega)
      have atMost : key ≤ current := le_of_lt smaller
      have smallValue : key.val < current.val := smaller
      refine ⟨next, true, j, ?_, moved, ?_, ?_⟩
      · simp only [frontier_positions.insert_position_loop.body, more, ↓reduceIte,
          readCurrent, bind_ok, Bool.false_eq_true, atMost, smaller, firstPush,
          uncurry_apply_pair, secondPush, inc]
      · simp only [stateBound, values, List.length_append, List.length_singleton, moved,
          Bool.true_eq_false, false_implies, and_true]
        omega
      · simp [insertStep, values, middleValues, smallValue, current, List.append_assoc]
    · by_cases same : key = current
      · obtain ⟨next, pushed, values⟩ := push_value out current (by omega)
        have atMost : key ≤ current := le_of_eq same
        have sameValue : key.val = current.val := congrArg UScalar.val same
        have notSmall : ¬ key.val < current.val := smaller
        refine ⟨next, true, j, ?_, moved, ?_, ?_⟩
        · simp only [frontier_positions.insert_position_loop.body, more, ↓reduceIte,
            readCurrent, bind_ok, Bool.false_eq_true, atMost, smaller, uncurry_apply_pair, pushed, inc]
        · simp [stateBound, values, oldLength, moved]
        · simp [insertStep, values, sameValue, notSmall, current]
      · obtain ⟨next, pushed, values⟩ := push_value out current (by omega)
        have notSameValue : key.val ≠ current.val := by
          intro h
          exact same (UScalar.eq_of_val_eq h)
        have notSmall : ¬ key.val < current.val := smaller
        have notAtMost : ¬ key ≤ current := by
          change ¬ key.val ≤ current.val
          omega
        refine ⟨next, false, j, ?_, moved, ?_, ?_⟩
        · simp only [frontier_positions.insert_position_loop.body, more, ↓reduceIte,
            readCurrent, bind_ok, Bool.false_eq_true, notAtMost, uncurry_apply_pair, pushed, inc]
        · simp [stateBound, values, oldLength, moved]
        · simp [insertStep, values, notSameValue, notSmall, current]

end SlotVerify.FrontierPositions

#print axioms SlotVerify.FrontierPositions.push_value
#print axioms SlotVerify.FrontierPositions.insert_body_refines
