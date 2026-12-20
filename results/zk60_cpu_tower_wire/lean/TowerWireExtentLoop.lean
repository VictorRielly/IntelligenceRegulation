import TowerWireExtentModel
import FrontierMissing
import FrontierParents

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (spec_success next_index)
open FrontierPositions (missing_siblings_refines parents_refines modelMissing modelSelected)

theorem extent_levels_refines (depth : Usize) (remaining : Nat)
    (selected : alloc.vec.Vec Usize) (size level : Usize)
    (distance : level.val + remaining = depth.val)
    (room : size.val + 32 * remaining * selected.val.length ≤ Usize.max) :
    ∃ result, tower_first.extent_loop0_loop0 depth selected size level = ok result ∧
      result.val = size.val + 32 * missingCount remaining (selected.val.map UScalar.val) := by
  let body := fun state : alloc.vec.Vec Usize × Usize × Usize =>
    tower_first.extent_loop0_loop0.body depth state.1 state.2.1 state.2.2
  induction remaining generalizing selected size level with
  | zero =>
    have stop : ¬ level < depth := by change ¬ level.val < depth.val; omega
    refine ⟨size, ?_, by simp only [missingCount, Nat.mul_zero, Nat.add_zero]⟩
    change loop body (selected, size, level) = _
    have step : body (selected, size, level) = ok (done size) := by
      simp only [body, tower_first.extent_loop0_loop0.body, stop, ↓reduceIte]
    rw [loop, step, bind_ok]
  | succ remaining ih =>
    have more : level < depth := by change level.val < depth.val; omega
    obtain ⟨missing, missingRun, missingView, missingBound⟩ := missing_siblings_refines selected.deref
    obtain ⟨parents, parentsRun, parentsView, parentsBound⟩ := parents_refines selected.deref
    simp only [alloc.vec.Vec.deref, Slice.from_val] at missingView missingBound parentsView parentsBound
    have missingLength : missing.val.length = (modelMissing (selected.val.map UScalar.val)).length := by
      have same := congrArg List.length missingView
      simpa only [List.length_map] using same
    have productBound : 32 * missing.val.length ≤ Usize.max := by nlinarith
    obtain ⟨delta, deltaRun, deltaValue⟩ := spec_success
      (Usize.mul_spec (x := 32#usize) (y := missing.len) (by simpa using productBound))
    change delta.val = 32 * missing.val.length at deltaValue
    have additionBound : size.val + delta.val ≤ Usize.max := by rw [deltaValue]; nlinarith
    obtain ⟨nextSize, added, sizeValue⟩ := spec_success
      (Usize.add_spec (x := size) (y := delta) additionBound)
    have sizeExact : nextSize.val = size.val + 32 * missing.val.length := by
      rw [sizeValue, deltaValue]
    obtain ⟨nextLevel, incremented, levelValue⟩ := next_index level depth.val more (by scalar_tac)
    have remainingBound : nextSize.val + 32 * remaining * parents.val.length ≤ Usize.max := by
      rw [sizeExact]
      have p := Nat.mul_le_mul_left (32 * remaining) parentsBound
      have m := Nat.mul_le_mul_left 32 missingBound
      nlinarith
    obtain ⟨result, ran, resultValue⟩ := ih parents nextSize nextLevel (by omega) remainingBound
    refine ⟨result, ?_, ?_⟩
    · change loop body (selected, size, level) = _
      have step : body (selected, size, level) = ok (cont (parents, nextSize, nextLevel)) := by
        simp only [body, tower_first.extent_loop0_loop0.body, more, ↓reduceIte,
          missingRun, deltaRun, added, parentsRun, incremented, bind_ok]
      rw [loop, step, bind_ok]
      exact ran
    · rw [resultValue, sizeExact, parentsView, missingCount, missingLength, Nat.mul_add]
      omega

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.extent_levels_refines
