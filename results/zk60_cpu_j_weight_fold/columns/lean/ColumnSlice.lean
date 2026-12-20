import WeightFoldColumn
import RowDrawSegment

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open Aeneas.Std.core.ops.range (Range)
open ZK60.Exec (Fp2 wfRowsCol)
open ZK60.Exec.Block.Join.W16 (drSeg drSeg_length)
open SlotIrEval (spec_success)

theorem contiguous_terms (matrix : List Int) (weights : List Fp2)
    (sameSize : matrix.length = weights.length) :
    wfRowsCol matrix 1 weights.length weights 0 = matrix.zip weights := by
  apply List.ext_getElem
  · simp [wfRowsCol, sameSize]
  · intro column inFold inZip
    have inWeights : column < weights.length := by simpa [wfRowsCol] using inFold
    have inMatrix : column < matrix.length := by rw [sameSize]; exact inWeights
    simp [wfRowsCol, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inMatrix,
      List.getElem?_eq_getElem inWeights, List.getElem_zip]

theorem slice_matrix_row (matrix : Slice I8) (rows cols row : Usize)
    (area : matrix.val.length = rows.val * cols.val) (inside : row.val < rows.val) :
    ∃ start stop window,
      row * cols = ok start ∧ start + cols = ok stop ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I8)
        matrix (⟨start, stop⟩ : Range Usize) = ok window ∧
      window.val.length = cols.val ∧
      window.val = (matrix.val.drop (row.val * cols.val)).take cols.val := by
  have rowEnd : row.val * cols.val + cols.val ≤ matrix.val.length := by
    have bound := Nat.mul_le_mul_right cols.val (show row.val + 1 ≤ rows.val by omega)
    rwa [Nat.succ_mul, ← area] at bound
  have limit := matrix.length_ineq
  obtain ⟨start, multiplied, startVal⟩ := spec_success (UScalar.mul_spec (x := row) (y := cols) (by
    rw [UScalar.max_USize_eq]
    omega))
  obtain ⟨stop, added, stopVal⟩ := spec_success (UScalar.add_spec (x := start) (y := cols) (by
    rw [startVal, UScalar.max_USize_eq]
    omega))
  have ordered : start ≤ stop := by change start.val ≤ stop.val; rw [stopVal]; omega
  have within : stop.val ≤ matrix.length := by rw [stopVal, startVal]; exact rowEnd
  obtain ⟨window, acquired, view, windowLen⟩ := spec_success
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (⟨start, stop⟩ : Range Usize) matrix ordered within)
  have borrow : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I8)
      matrix (⟨start, stop⟩ : Range Usize) = ok window := by
    rw [Slice.index_SliceIndexRangeUsizeSliceInst]
    exact acquired
  have length : window.val.length = cols.val := by
    change window.val.length = stop.val - start.val at windowLen
    rw [windowLen, stopVal, Nat.add_sub_cancel_left]
  have words : window.val = (matrix.val.drop (row.val * cols.val)).take cols.val := by
    change window.val = matrix.val.slice start.val stop.val at view
    rw [view, List.slice, stopVal, Nat.add_sub_cancel_left, startVal]
  exact ⟨start, stop, window, multiplied, added, borrow, length, words⟩

theorem column_draw_window (draws : Slice field.Fp2) (start stop : Usize) (count : Nat)
    (endpoint : stop.val = start.val + count) (fits : stop.val ≤ draws.val.length) :
    ∃ segment,
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice field.Fp2)
        draws (⟨start, stop⟩ : Range Usize) = ok (some segment) ∧
      segment.val.length = count ∧
      segment.val.map toWord = drSeg (draws.val.map toWord) start.val count := by
  obtain ⟨segment, ran, nativeWords⟩ := native_draw_slice draws start stop (by omega) fits
  have view : segment.val.map toWord = (draws.val.map toWord).slice start.val (start.val + count) := by
    rw [nativeWords, endpoint]
    simp only [List.slice, List.map_take, List.map_drop]
  have dr : segment.val.map toWord = drSeg (draws.val.map toWord) start.val count :=
    view.trans (model_draw_segment _ _ _ (by rw [List.length_map, ← endpoint]; exact fits))
  have length := congrArg List.length dr
  exact ⟨segment, ran, by simpa only [List.length_map, drSeg_length] using length, dr⟩

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.slice_matrix_row
#print axioms SlotVerify.WeightFold.Native.column_draw_window
