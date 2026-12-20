import FrontierInsertStep
import MaskWeightFold

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositions

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (indexed_result_loop)

theorem insert_position_refines (key : Usize) (positions : Slice Usize)
    (room : positions.val.length + 1 ≤ Usize.max) :
    ∃ out, frontier_positions.insert_position key positions = ok out ∧
      out.val.map UScalar.val = modelInsert key.val (positions.val.map UScalar.val) ∧
      out.val.length ≤ positions.val.length + 1 := by
  let stateIndex := fun s : alloc.vec.Vec Usize × Bool × Usize => s.2.2.val
  let stateView := fun s : alloc.vec.Vec Usize × Bool × Usize => (s.1.val.map UScalar.val, s.2.1)
  let finish := fun s : alloc.vec.Vec Usize × Bool × Usize => (s.1, s.2.1)
  let body := fun s : alloc.vec.Vec Usize × Bool × Usize =>
    frontier_positions.insert_position_loop.body key positions s.1 s.2.1 s.2.2
  let inv := fun j (s : alloc.vec.Vec Usize × Bool × Usize) (m : List Nat × Bool) =>
    stateBound s.1 s.2.1 j ∧ stateView s = m
  have atEnd (s : alloc.vec.Vec Usize × Bool × Usize) (ending : stateIndex s = positions.val.length) :
      body s = ok (done (finish s)) := by
    have stop : ¬ s.2.2 < positions.len := by
      change ¬ s.2.2.val < positions.val.length
      exact Nat.not_lt.mpr ending.ge
    simp only [body, finish, frontier_positions.insert_position_loop.body, stop, ↓reduceIte]
  have advance (s : alloc.vec.Vec Usize × Bool × Usize) (m : List Nat × Bool)
      (within : stateIndex s < positions.val.length) (valid : inv (stateIndex s) s m) :
      ∃ next, body s = ok (cont next) ∧ stateIndex next = stateIndex s + 1 ∧
        inv (stateIndex next) next (insertStep key.val m positions.val[stateIndex s].val) := by
    obtain ⟨next, flag, j, ran, moved, bounded, view⟩ := insert_body_refines key positions room
      s.1 s.2.1 s.2.2 within valid.1
    refine ⟨(next, flag, j), ran, moved, bounded, ?_⟩
    simpa only [stateView, ← valid.2] using view
  let initial : alloc.vec.Vec Usize × Bool × Usize := (alloc.vec.Vec.new Usize, false, 0#usize)
  have initialValid : inv 0 initial ([], false) := by
    simp [inv, stateBound, stateView, initial, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
  obtain ⟨final, loopRun, finalBound, finalView⟩ := indexed_result_loop positions.val
    (fun m x => insertStep key.val m x.val) body stateIndex finish inv atEnd advance
    positions.val.length initial ([], false) (by simp [stateIndex, initial]) initialValid
  have actualLoop : frontier_positions.insert_position_loop key positions (alloc.vec.Vec.new Usize)
      false 0#usize = ok (final.1, final.2.1) := by
    simpa only [frontier_positions.insert_position_loop, body, initial, finish] using loopRun
  have modeled : stateView final =
      (positions.val.map UScalar.val).foldl (insertStep key.val) ([], false) := by
    simpa only [stateIndex, initial, show (0#usize).val = 0 from rfl, List.drop_zero,
      List.foldl_map] using finalView
  have finishView : finishInsert key.val (stateView final) =
      modelInsert key.val (positions.val.map UScalar.val) := by
    rw [modeled]
    simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append] using
      insert_fold key.val (positions.val.map UScalar.val) [] false
  cases flag : final.2.1 with
  | true =>
    refine ⟨final.1, ?_, ?_, ?_⟩
    · rw [frontier_positions.insert_position, actualLoop, bind_ok, uncurry_apply_pair, flag]
      rfl
    · simpa only [finishInsert, stateView, flag, ↓reduceIte] using finishView
    · exact finalBound.1
  | false =>
    have full : final.1.val.length = positions.val.length := finalBound.2 flag
    obtain ⟨out, pushed, values⟩ := push_value final.1 key (by omega)
    refine ⟨out, ?_, ?_, ?_⟩
    · rw [frontier_positions.insert_position, actualLoop, bind_ok, uncurry_apply_pair, flag]
      exact pushed
    · simpa only [finishInsert, stateView, flag, Bool.false_eq_true, ↓reduceIte,
        values, List.map_append, List.map_singleton] using finishView
    · simp only [values, List.length_append, List.length_singleton, full]
      omega

end SlotVerify.FrontierPositions

#print axioms SlotVerify.FrontierPositions.insert_position_refines
