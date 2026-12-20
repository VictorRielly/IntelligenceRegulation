import ColumnSlice

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result ControlFlow slot_weight_fold
open ZK60.Exec (Fp2 wfBound wfRowsCol wfColsRow wfDeferredOut wfFoldCols)
open SlotIrEval (indexed_loop next_index spec_success)
open alloc.vec (Vec)

private theorem collect_columns_model {α β : Type} (items : List α) (value : α → β) (out : List β) :
    items.foldl (fun state item => state ++ [value item]) out = out ++ items.map value := by
  induction items generalizing out with
  | nil => simp
  | cons item rest ih => simp [ih, List.append_assoc]

private theorem fold_contiguous_row
    (matrix window : Slice I8) (cols row : Usize) (weights : Vec field.Fp2)
    (weightCount : weights.val.length = cols.val) (windowLen : window.val.length = cols.val)
    (windowView : window.val = (matrix.val.drop (row.val * cols.val)).take cols.val)
    (bounded : cols.val ≤ wfBound) :
    weight_fold.fold_column window 1#usize weights.deref 0#usize =
      ok (fromWord (wfDeferredOut (wfColsRow (matrix.val.map IScalar.val) cols.val row.val
        (weights.val.map toWord)))) := by
  have weightsView : weights.deref.val = weights.val := by simp [Vec.deref]
  have one : (1#usize).val = 1 := by scalar_tac
  have zero : (0#usize).val = 0 := by scalar_tac
  have shape : window.val.length = weights.deref.val.length * (1#usize).val := by
    rw [one, Nat.mul_one, weightsView, weightCount, windowLen]
  have terms : wfRowsCol (window.val.map IScalar.val) (1#usize).val weights.deref.val.length
      (weights.deref.val.map toWord) (0#usize).val =
      wfColsRow (matrix.val.map IScalar.val) cols.val row.val (weights.val.map toWord) := by
    have zipped := contiguous_terms (window.val.map IScalar.val) (weights.deref.val.map toWord)
      (by simp only [List.length_map, weightsView, weightCount, windowLen])
    simp only [List.length_map] at zipped
    rw [one, zero, zipped]
    unfold wfColsRow
    rw [windowView, List.map_take, List.map_drop, weightsView]
  rw [fold_column_runs window 1#usize weights.deref 0#usize (by scalar_tac) shape
    (by simpa only [weightsView, weightCount] using bounded), terms]

theorem fold_column_outputs_runs (matrix : Slice I8) (rows cols : Usize) (weights : Vec field.Fp2)
    (area : matrix.val.length = rows.val * cols.val) (weightCount : weights.val.length = cols.val)
    (bounded : cols.val ≤ wfBound) :
    ∃ result, weight_fold.column_tables.fold_weight_columns_loop3 matrix rows cols weights
      (Vec.with_capacity field.Fp2 rows) 0#usize = ok result ∧
      result.val.map toWord =
        wfFoldCols true (matrix.val.map IScalar.val) rows.val cols.val (weights.val.map toWord) := by
  let indices := List.range rows.val
  let modeled := fun row => wfDeferredOut (wfColsRow (matrix.val.map IScalar.val) cols.val row (weights.val.map toWord))
  let body := fun (state : Vec field.Fp2 × Usize) =>
    weight_fold.column_tables.fold_weight_columns_loop3.body matrix rows cols weights state.1 state.2
  let inv := fun (index : Nat) (out : Vec field.Fp2) (model : List Fp2) =>
    out.val.map toWord = model ∧ out.val.length = index
  have count : indices.length = rows.val := by simp [indices]
  have atEnd (out : Vec field.Fp2) (row : Usize) (atLast : row.val = indices.length) :
      body (out, row) = ok (done out) := by
    have stopped : ¬ row < rows := by
      change ¬ row.val < rows.val
      simp [atLast, count]
    simp only [body, weight_fold.column_tables.fold_weight_columns_loop3.body, stopped, ite_false]
  have advance (out : Vec field.Fp2) (row : Usize) (expected : List Fp2)
      (inside : row.val < indices.length) (before : inv row.val out expected) :
      ∃ updated next, body (out, row) = ok (cont (updated, next)) ∧ next.val = row.val + 1 ∧
        inv next.val updated (expected ++ [modeled indices[row.val]]) := by
    have within : row.val < rows.val := by simpa only [count] using inside
    have limit : rows.val ≤ Usize.max := by scalar_tac
    obtain ⟨next, moved, nextVal⟩ := next_index row rows.val within limit
    obtain ⟨start, stop, window, multiplied, added, borrowed, windowLen, view⟩ :=
      slice_matrix_row matrix rows cols row area within
    let value := fromWord (modeled row.val)
    have computed : weight_fold.fold_column window 1#usize weights.deref 0#usize = ok value :=
      fold_contiguous_row matrix window cols row weights weightCount windowLen view bounded
    have room : out.val.length < Usize.max := by have len := before.2; omega
    obtain ⟨updated, pushed, updatedView⟩ := spec_success (Vec.push_spec out value room)
    have active : row < rows := within
    refine ⟨updated, next, ?_, nextVal, ?_⟩
    · simp only [body, weight_fold.column_tables.fold_weight_columns_loop3.body, active, ↓reduceIte,
        multiplied, added, borrowed, computed, pushed, moved, bind_ok]
    · exact ⟨by simp [updatedView, before.1, value, indices], by simp [updatedView, before.2, nextVal]⟩
  obtain ⟨result, ran, values, _⟩ := indexed_loop indices (fun acc row => acc ++ [modeled row]) body inv
    atEnd advance indices.length (Vec.with_capacity field.Fp2 rows) 0#usize []
    (by simp) (by simp [inv, Vec.with_capacity, Vec.new])
  refine ⟨result, ran, ?_⟩
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, collect_columns_model, List.nil_append] at values
  simpa [wfFoldCols, bounded, indices, modeled] using values

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.fold_column_outputs_runs
