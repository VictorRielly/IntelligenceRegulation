import SlotWeightFold.Funs
import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result ControlFlow slot_weight_fold
open SlotIrEval (next_index slice_read spec_success)

private theorem scan_admitted
    (length : Nat) (body : Usize × Bool → Result (ControlFlow (Usize × Bool) Bool))
    (atEnd : ∀ index : Usize, index.val = length → body (index, true) = ok (done true))
    (advance : ∀ index : Usize, index.val < length →
      ∃ next : Usize, body (index, true) = ok (cont (next, true)) ∧ next.val = index.val + 1)
    (index : Usize) (remaining : Nat) (size : index.val + remaining = length) :
    loop body (index, true) = ok true := by
  induction remaining generalizing index with
  | zero =>
    rw [loop]
    simp only [atEnd index (by omega), bind_ok]
  | succ remaining ih =>
    obtain ⟨next, stepped, nextVal⟩ := advance index (by omega)
    rw [loop]
    simp only [stepped, bind_ok]
    exact ih next (by omega)

theorem weight_check_admitted (matrix : Slice I8) (valid : ∀ value ∈ matrix.val, -127 ≤ value.val) :
    weight_fold.fold_weight_rows_loop0 matrix 0#usize true = ok true := by
  let body := fun (state : Usize × Bool) => weight_fold.fold_weight_rows_loop0.body matrix state.1 state.2
  have atEnd (index : Usize) (endAt : index.val = matrix.val.length) : body (index, true) = ok (done true) := by
    have stopped : ¬ index < Slice.len matrix := by
      change ¬ index.val < (Slice.len matrix).val
      simp [endAt]
    simp only [body, weight_fold.fold_weight_rows_loop0.body, stopped, ite_false]
  have advance (index : Usize) (inside : index.val < matrix.val.length) :
      ∃ next : Usize, body (index, true) = ok (cont (next, true)) ∧ next.val = index.val + 1 := by
    obtain ⟨next, moved, nextVal⟩ := next_index index matrix.val.length inside matrix.length_ineq
    have more : index < Slice.len matrix := by change index.val < (Slice.len matrix).val; simpa using inside
    have notMin : matrix.val[index.val] ≠ core.num.I8.MIN := by
      intro eq
      have bound := valid matrix.val[index.val] (List.getElem_mem inside)
      have minimum : core.num.I8.MIN.val = -128 := by decide +kernel
      rw [eq, minimum] at bound
      omega
    refine ⟨next, ?_, nextVal⟩
    have allowed : (matrix.val[index.val] != core.num.I8.MIN) = true := bne_iff_ne.mpr notMin
    simp only [body, weight_fold.fold_weight_rows_loop0.body, more, ↓reduceIte,
      slice_read matrix index inside, moved, bind_ok]
    exact congrArg (fun valid => ok (cont (next, valid))) allowed
  exact scan_admitted matrix.val.length body atEnd advance 0#usize matrix.val.length (by simp)

theorem coefficient_check_admitted (coefficients : Slice U64)
    (valid : ∀ coefficient ∈ coefficients.val, coefficient.val ≤ 2 ^ 14) :
    weight_fold.fold_weight_rows_loop1 coefficients 0#usize true = ok true := by
  let body := fun (state : Usize × Bool) => weight_fold.fold_weight_rows_loop1.body coefficients state.1 state.2
  have atEnd (index : Usize) (endAt : index.val = coefficients.val.length) : body (index, true) = ok (done true) := by
    have stopped : ¬ index < Slice.len coefficients := by
      change ¬ index.val < (Slice.len coefficients).val
      simp [endAt]
    simp only [body, weight_fold.fold_weight_rows_loop1.body, stopped, ite_false]
  have advance (index : Usize) (inside : index.val < coefficients.val.length) :
      ∃ next : Usize, body (index, true) = ok (cont (next, true)) ∧ next.val = index.val + 1 := by
    obtain ⟨next, moved, nextVal⟩ := next_index index coefficients.val.length inside coefficients.length_ineq
    have more : index < Slice.len coefficients := by
      change index.val < (Slice.len coefficients).val
      simpa using inside
    have bound : coefficients.val[index.val].val ≤ weight_fold.MAX_MULTIPLIER.val := by
      rw [weight_fold.MAX_MULTIPLIER]
      change coefficients.val[index.val].val ≤ 2 ^ 14
      exact valid _ (List.getElem_mem inside)
    refine ⟨next, ?_, nextVal⟩
    have allowed : decide (coefficients.val[index.val] ≤ weight_fold.MAX_MULTIPLIER) = true :=
      decide_eq_true bound
    simp only [body, weight_fold.fold_weight_rows_loop1.body, more, ↓reduceIte,
      slice_read coefficients index inside, moved, bind_ok]
    exact congrArg (fun valid => ok (cont (next, valid))) allowed
  exact scan_admitted coefficients.val.length body atEnd advance 0#usize coefficients.val.length (by simp)

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.weight_check_admitted
#print axioms SlotVerify.WeightFold.Native.coefficient_check_admitted
