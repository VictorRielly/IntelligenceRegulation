import WeightFoldRun
import ColumnOutput

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas Aeneas.Std Result slot_weight_fold
open ZK60.Exec (wfBound wfFoldCols wtWeighted eqTableMsb wt_eqTableMsb_length)
open SlotIrEval (spec_success)

private theorem column_area (matrix : Slice I8) (rows cols : Usize)
    (area : matrix.val.length = rows.val * cols.val) :
    Usize.checked_mul rows cols = some (Slice.len matrix) := by
  have room := matrix.length_ineq
  have check := Usize.checked_mul_bv_spec rows cols
  cases found : Usize.checked_mul rows cols with
  | none =>
    rw [found] at check
    omega
  | some value =>
    rw [found] at check
    apply congrArg some
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    change value.val = matrix.val.length
    exact check.2.1.trans area.symm

private theorem column_draw_width (size : Usize) (width : size.val < System.Platform.numBits) :
    ¬ UScalar.cast .Usize core.num.Usize.BITS ≤ size := by
  have maxFits : 4294967295 ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    exact Usize.cMax_bound_concrete.1
  have fits : core.num.Usize.BITS.val ≤ UScalar.max .Usize := (U32.le_max _).trans maxFits
  obtain ⟨bits, ran, equal⟩ := spec_success (UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS fits)
  rw [Result.ok_injective ran]
  change ¬ bits.val ≤ size.val
  rw [equal]
  exact Nat.not_le.mpr (by simpa [core.num.Usize.BITS] using width)

private theorem column_count (cols size : Usize) (width : size.val < System.Platform.numBits)
    (power : cols.val = 2 ^ size.val) :
    1#usize <<< size = ok cols := by
  have small : 2 ^ size.val < Usize.size := by
    rw [Usize.size, Usize.numBits_eq]
    exact Nat.pow_lt_pow_right (by decide) width
  obtain ⟨count, ran, value, _⟩ := spec_success (Usize.ShiftLeft_spec 1#usize size width)
  have countVal : count.val = 2 ^ size.val := by
    simpa [Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, Nat.mod_eq_of_lt small] using value
  have exactCols : count = cols := UScalar.eq_of_val_eq (countVal.trans power.symm)
  exact exactCols ▸ ran

private theorem column_accumulator_room (cols : Usize) (bounded : cols.val ≤ wfBound) :
    ¬ weight_fold.MAX_DEFERRED_ROWS < UScalar.cast .U128 cols := by
  have maxValue : weight_fold.MAX_DEFERRED_ROWS.val = wfBound := by
    rw [weight_fold.MAX_DEFERRED_ROWS]
    rfl
  have fits : cols.val ≤ UScalar.max .U128 := by scalar_tac
  obtain ⟨count, ran, value⟩ := spec_success (UScalar.cast_inBounds_spec .U128 cols fits)
  rw [Result.ok_injective ran]
  change ¬ weight_fold.MAX_DEFERRED_ROWS.val < count.val
  rw [maxValue, value]
  exact Nat.not_lt.mpr bounded

theorem native_fold_columns (matrix : Slice I8) (rows cols : Usize)
    (coefficients : Slice U64) (point : Slice field.Fp2)
    (area : matrix.val.length = rows.val * cols.val) (coefCount : coefficients.val.length = cols.val)
    (width : point.val.length < System.Platform.numBits) (colsPower : cols.val = 2 ^ point.val.length)
    (rowsPower : rows.val.isPowerOfTwo) (bounded : cols.val ≤ wfBound)
    (weightsValid : ∀ value ∈ matrix.val, -127 ≤ value.val)
    (coefficientsValid : ∀ value ∈ coefficients.val, value.val ≤ 2 ^ 14) :
    ∃ result, weight_fold.column_tables.fold_weight_columns matrix rows cols coefficients point = ok (.Ok result) ∧
      result.val.map toWord =
        wfFoldCols true (matrix.val.map IScalar.val) rows.val cols.val
          (wtWeighted (eqTableMsb (point.val.map toWord)) (coefficients.val.map UScalar.val)) := by
  have drawWidth : (Slice.len point).val < System.Platform.numBits := by simpa only [Slice.len_val] using width
  have powCols : cols.val = 2 ^ (Slice.len point).val := by simpa only [Slice.len_val] using colsPower
  have room : 2 ^ point.val.length ≤ Usize.max := by rw [← colsPower]; scalar_tac
  have coefLen : Slice.len coefficients = cols := UScalar.eq_of_val_eq (by simpa only [Slice.len_val] using coefCount)
  have rowsOk : core.num.Usize.is_power_of_two rows = ok true := by
    unfold core.num.Usize.is_power_of_two UScalar.is_power_of_two
    rw [show decide rows.val.isPowerOfTwo = true from decide_eq_true rowsPower]
  have checkedWeights : weight_fold.column_tables.fold_weight_columns_loop0 matrix 0#usize true = ok true := by
    change weight_fold.fold_weight_rows_loop0 matrix 0#usize true = _
    exact weight_check_admitted matrix weightsValid
  have checkedMultipliers :
      weight_fold.column_tables.fold_weight_columns_loop1 coefficients 0#usize true = ok true := by
    change weight_fold.fold_weight_rows_loop1 coefficients 0#usize true = _
    exact coefficient_check_admitted coefficients coefficientsValid
  obtain ⟨eqTable, madeEq, eqValues⟩ := eq_weights_msb_runs point room
  have eqLength : eqTable.val.length = cols.val := by
    have length := congrArg List.length eqValues
    simpa only [wt_eqTableMsb_length, List.length_map, ← colsPower] using length
  obtain ⟨scaled, scaledRun, weighted⟩ := scale_rows_runs cols coefficients eqTable coefCount eqLength
  have scaledCols : weight_fold.column_tables.fold_weight_columns_loop2 cols coefficients eqTable
        (alloc.vec.Vec.with_capacity field.Fp2 cols) 0#usize = ok scaled := by
    change weight_fold.fold_weight_rows_loop2 cols coefficients eqTable _ _ = _
    exact scaledRun
  have expected : scaled.val.map toWord =
      wtWeighted (eqTableMsb (point.val.map toWord)) (coefficients.val.map UScalar.val) := by
    simpa only [eqValues] using weighted
  have scaledLength : scaled.val.length = cols.val := by
    have length := congrArg List.length expected
    simpa [wtWeighted, wt_eqTableMsb_length, ← colsPower, coefCount] using length
  obtain ⟨result, outputsRun, outputs⟩ := fold_column_outputs_runs matrix rows cols scaled area scaledLength bounded
  refine ⟨result, ?_, by simpa only [expected] using outputs⟩
  simp only [weight_fold.column_tables.fold_weight_columns, column_area matrix rows cols area, lift, bind_ok,
    column_draw_width _ drawWidth, column_count cols _ drawWidth powCols, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, rowsOk, coefLen, column_accumulator_room cols bounded, checkedWeights, checkedMultipliers,
    madeEq, scaledCols, outputsRun]

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_fold_columns
