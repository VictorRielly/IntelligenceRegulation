import WeightFoldColumn
import WeightFoldEq

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result ControlFlow slot_weight_fold
open ZK60.Exec (Fp Fp2 wfBound wfDeferredOut wfRowsCol wfFoldRows wtWeighted)
open SlotIrEval (indexed_loop next_index slice_read spec_success)
open SlotVerify.Accumulate (vec_read)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open alloc.vec (Vec)

private theorem append_each {α β : Type} (items : List α) (value : α → β) (out : List β) :
    items.foldl (fun state term => state ++ [value term]) out = out ++ items.map value := by
  induction items generalizing out with
  | nil => simp
  | cons item rest ih => simp [ih, List.append_assoc]

private def weightedWord : field.Fp2 × U64 → Fp2 :=
  fun (word, coefficient) => (toWord word).mulBase (Fp.fromI64 (coefficient.val : Int))

private theorem scale_word (word : field.Fp2) (coefficient : U64) :
    (do
      let scalar ← field.Fp.new coefficient
      field.Fp2.mul_base word scalar) =
      ok (fromWord (weightedWord (word, coefficient))) := by
  have coefficientValue : Fp.new (UInt64.ofBitVec coefficient.bv) = Fp.fromI64 (coefficient.val : Int) := by
    unfold Fp.fromI64
    rw [ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast, word_as_uint64]
  change Aeneas.Std.bind (field.Fp.new coefficient) (field.Fp2.mul_base word) = _
  rw [fp_new_run, bind_ok, mul_base_run, toExecFp_ofExecFp, coefficientValue]
  rfl

theorem scale_rows_runs (rows : Usize) (coefficients : Slice U64) (table : Vec field.Fp2)
    (coefSize : coefficients.val.length = rows.val) (tableSize : table.val.length = rows.val) :
    ∃ result, weight_fold.fold_weight_rows_loop2 rows coefficients table
      (alloc.vec.Vec.with_capacity field.Fp2 rows) 0#usize = ok result ∧
      result.val.map toWord = wtWeighted (table.val.map toWord) (coefficients.val.map UScalar.val) := by
  let pairs := table.val.zip coefficients.val
  let body := fun (state : Vec field.Fp2 × Usize) =>
    weight_fold.fold_weight_rows_loop2.body rows coefficients table state.1 state.2
  let inv := fun (i : Nat) (out : Vec field.Fp2) (model : List Fp2) =>
    out.val.map toWord = model ∧ out.val.length = i
  have count : pairs.length = rows.val := by simp [pairs, coefSize, tableSize]
  have atEnd (state : Vec field.Fp2) (index : Usize) (endAt : index.val = pairs.length) : body (state, index) = ok (done state) := by
    have stopped : ¬ index < rows := by
      change ¬ index.val < rows.val
      simp [endAt, count]
    simp only [body, weight_fold.fold_weight_rows_loop2.body, stopped, ite_false]
  have advance (out : Vec field.Fp2) (index : Usize) (expected : List Fp2) (inside : index.val < pairs.length) (before : inv index.val out expected) :
      ∃ out' next, body (out, index) = ok (cont (out', next)) ∧ next.val = index.val + 1 ∧
        inv next.val out' (expected ++ [weightedWord pairs[index.val]]) := by
    have within : index.val < rows.val := by simpa only [count] using inside
    have fitCo : index.val < coefficients.val.length := by simpa only [coefSize] using within
    have fitTable : index.val < table.val.length := by simpa only [tableSize] using within
    have limit := table.property
    obtain ⟨next, moved, nextVal⟩ := next_index index rows.val within (by simpa [tableSize] using limit)
    let weighted := fromWord (weightedWord pairs[index.val])
    have room : out.val.length < Usize.max := by
      have len : out.val.length = index.val := before.2
      rw [tableSize] at limit
      omega
    obtain ⟨out', pushed, view⟩ := spec_success (alloc.vec.Vec.push_spec out weighted room)
    have computes : (do
      let scalar ← field.Fp.new coefficients.val[index.val]
      field.Fp2.mul_base table.val[index.val] scalar) = ok weighted := by
      simpa [weighted, pairs, List.getElem_zip] using scale_word table.val[index.val] coefficients.val[index.val]
    have active : index < rows := within
    refine ⟨out', next, ?_, nextVal, ?_⟩
    · simp only [body, weight_fold.fold_weight_rows_loop2.body, active, ↓reduceIte,
        slice_read coefficients index fitCo, vec_read table index fitTable, bind_ok]
      rw [← Aeneas.Std.bind_assoc, computes, bind_ok, pushed, bind_ok, moved, bind_ok]
    · exact ⟨by simp [view, weighted, before.1], by simp [view, nextVal, before.2]⟩
  obtain ⟨result, ran, values, _⟩ := indexed_loop pairs (fun out term => out ++ [weightedWord term]) body inv
    atEnd advance pairs.length (alloc.vec.Vec.with_capacity field.Fp2 rows) 0#usize []
    (by simp) (by simp [inv, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  refine ⟨result, ran, ?_⟩
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, append_each, List.nil_append] at values
  rw [values]
  simp only [wtWeighted, pairs, List.zip_map, List.map_map]
  rfl

theorem fold_outputs_runs (matrix : Slice I8) (cols : Usize) (weights : Vec field.Fp2)
    (shape : matrix.val.length = weights.val.length * cols.val)
    (bounded : weights.val.length ≤ wfBound) :
    ∃ result, weight_fold.fold_weight_rows_loop3 matrix cols weights
      (alloc.vec.Vec.with_capacity field.Fp2 cols) 0#usize = ok result ∧
      result.val.map toWord =
        wfFoldRows true (matrix.val.map IScalar.val) weights.val.length cols.val (weights.val.map toWord) := by
  let columns := List.range cols.val
  let modeled := fun column => wfDeferredOut (wfRowsCol (matrix.val.map IScalar.val) cols.val weights.val.length
    (weights.val.map toWord) column)
  let body := fun (state : Vec field.Fp2 × Usize) =>
    weight_fold.fold_weight_rows_loop3.body matrix cols weights state.1 state.2
  let inv := fun (i : Nat) (out : Vec field.Fp2) (model : List Fp2) =>
    out.val.map toWord = model ∧ out.val.length = i
  have count : columns.length = cols.val := by simp [columns]
  have atEnd (out : Vec field.Fp2) (index : Usize) (endAt : index.val = columns.length) : body (out, index) = ok (done out) := by
    have stopped : ¬ index < cols := by
      change ¬ index.val < cols.val
      simp [endAt, count]
    simp only [body, weight_fold.fold_weight_rows_loop3.body, stopped, ite_false]
  have advance (out : Vec field.Fp2) (index : Usize) (expected : List Fp2) (inside : index.val < columns.length) (before : inv index.val out expected) :
      ∃ out' next, body (out, index) = ok (cont (out', next)) ∧ next.val = index.val + 1 ∧
        inv next.val out' (expected ++ [modeled columns[index.val]]) := by
    have within : index.val < cols.val := by simpa only [count] using inside
    have belowMax : cols.val ≤ Usize.max := by scalar_tac
    obtain ⟨next, moved, nextVal⟩ := next_index index cols.val within belowMax
    let result := fromWord (modeled index.val)
    have room : out.val.length < Usize.max := by have len := before.2; omega
    obtain ⟨out', pushed, view⟩ := spec_success (alloc.vec.Vec.push_spec out result room)
    have weightView : weights.deref.val = weights.val := by simp [alloc.vec.Vec.deref]
    have computed : weight_fold.fold_column matrix cols weights.deref index = ok result := by
      simpa only [weightView, result, modeled] using
        fold_column_runs matrix cols weights.deref index within (by simpa only [weightView] using shape)
          (by simpa only [weightView] using bounded)
    have active : index < cols := within
    refine ⟨out', next, ?_, nextVal, ?_⟩
    · simp only [body, weight_fold.fold_weight_rows_loop3.body, active, ↓reduceIte, computed, pushed, moved, bind_ok]
    · exact ⟨by simp [view, result, before.1, columns], by simp [view, nextVal, before.2]⟩
  obtain ⟨result, ran, values, _⟩ := indexed_loop columns (fun out column => out ++ [modeled column]) body inv
    atEnd advance columns.length (alloc.vec.Vec.with_capacity field.Fp2 cols) 0#usize []
    (by simp) (by simp [inv, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  refine ⟨result, ran, ?_⟩
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, append_each, List.nil_append] at values
  simpa [wfFoldRows, List.length_map, bounded, columns, modeled] using values

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.scale_rows_runs
#print axioms SlotVerify.WeightFold.Native.fold_outputs_runs
