import WeightFoldRows
import WeightFoldChecks

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas Aeneas.Std Result slot_weight_fold
open ZK60.Exec (wfBound wfFoldRows wtWeighted eqTableMsb wt_eqTableMsb_length)
open SlotIrEval (spec_success)

private theorem checked_area (matrix : Slice I8) (rows cols : Usize)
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

private theorem draw_width (size : Usize) (width : size.val < System.Platform.numBits) :
    ¬ UScalar.cast .Usize core.num.Usize.BITS ≤ size := by
  have maxFits : 4294967295 ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    exact Usize.cMax_bound_concrete.1
  have fits : core.num.Usize.BITS.val ≤ UScalar.max .Usize := (U32.le_max _).trans maxFits
  obtain ⟨bits, ran, equal⟩ := spec_success (UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS fits)
  have correct : UScalar.cast .Usize core.num.Usize.BITS = bits := Result.ok_injective ran
  rw [correct]
  change ¬ bits.val ≤ size.val
  rw [equal]
  exact Nat.not_le.mpr (by simpa [core.num.Usize.BITS] using width)

private theorem row_count (rows size : Usize) (width : size.val < System.Platform.numBits)
    (power : rows.val = 2 ^ size.val) :
    1#usize <<< size = ok rows := by
  have small : 2 ^ size.val < Usize.size := by
    rw [Usize.size, Usize.numBits_eq]
    exact Nat.pow_lt_pow_right (by decide) width
  obtain ⟨count, ran, value, _⟩ := spec_success (Usize.ShiftLeft_spec 1#usize size width)
  have countVal : count.val = 2 ^ size.val := by
    simpa [Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, Nat.mod_eq_of_lt small] using value
  have exactRows : count = rows := UScalar.eq_of_val_eq (countVal.trans power.symm)
  exact exactRows ▸ ran

private theorem accumulator_room (rows : Usize) (bounded : rows.val ≤ wfBound) :
    ¬ weight_fold.MAX_DEFERRED_ROWS < UScalar.cast .U128 rows := by
  have maxValue : weight_fold.MAX_DEFERRED_ROWS.val = wfBound := by
    rw [weight_fold.MAX_DEFERRED_ROWS]
    rfl
  have fits : rows.val ≤ UScalar.max .U128 := by scalar_tac
  obtain ⟨count, ran, value⟩ := spec_success (UScalar.cast_inBounds_spec .U128 rows fits)
  rw [Result.ok_injective ran]
  change ¬ weight_fold.MAX_DEFERRED_ROWS.val < count.val
  rw [maxValue, value]
  exact Nat.not_lt.mpr bounded

/-- The same extracted row fold works for every admitted matrix geometry. -/
theorem native_fold_rows (matrix : Slice I8) (rows cols : Usize)
    (coefficients : Slice U64) (point : Slice field.Fp2)
    (area : matrix.val.length = rows.val * cols.val) (coefCount : coefficients.val.length = rows.val)
    (width : point.val.length < System.Platform.numBits) (rowsPower : rows.val = 2 ^ point.val.length)
    (colsPower : cols.val.isPowerOfTwo) (bounded : rows.val ≤ wfBound)
    (weightsValid : ∀ value ∈ matrix.val, -127 ≤ value.val)
    (coefficientsValid : ∀ value ∈ coefficients.val, value.val ≤ 2 ^ 14) :
    ∃ result, weight_fold.fold_weight_rows matrix rows cols coefficients point = ok (.Ok result) ∧
      result.val.map toWord =
        wfFoldRows true (matrix.val.map IScalar.val) rows.val cols.val
          (wtWeighted (eqTableMsb (point.val.map toWord)) (coefficients.val.map UScalar.val)) := by
  have drawWidth : (Slice.len point).val < System.Platform.numBits := by simpa only [Slice.len_val] using width
  have powRows : rows.val = 2 ^ (Slice.len point).val := by simpa only [Slice.len_val] using rowsPower
  have room : 2 ^ point.val.length ≤ Usize.max := by
    rw [← rowsPower]
    scalar_tac
  have coefLen : Slice.len coefficients = rows := UScalar.eq_of_val_eq (by simpa only [Slice.len_val] using coefCount)
  have colsOk : core.num.Usize.is_power_of_two cols = ok true := by
    unfold core.num.Usize.is_power_of_two UScalar.is_power_of_two
    rw [show decide cols.val.isPowerOfTwo = true from decide_eq_true colsPower]
  obtain ⟨eqTable, madeEq, eqValues⟩ := eq_weights_msb_runs point room
  have eqLength : eqTable.val.length = rows.val := by
    have length := congrArg List.length eqValues
    simpa only [wt_eqTableMsb_length, List.length_map, ← rowsPower] using length
  obtain ⟨scaled, scaledRun, weighted⟩ := scale_rows_runs rows coefficients eqTable coefCount eqLength
  have expected : scaled.val.map toWord =
      wtWeighted (eqTableMsb (point.val.map toWord)) (coefficients.val.map UScalar.val) := by
    simpa only [eqValues] using weighted
  have scaledLength : scaled.val.length = rows.val := by
    have length := congrArg List.length expected
    simpa [wtWeighted, wt_eqTableMsb_length, ← rowsPower, coefCount] using length
  obtain ⟨result, outputsRun, outputs⟩ := fold_outputs_runs matrix cols scaled
    (by simpa only [scaledLength] using area) (by simpa only [scaledLength] using bounded)
  refine ⟨result, ?_, by simpa only [scaledLength, expected] using outputs⟩
  simp only [weight_fold.fold_weight_rows, checked_area matrix rows cols area, lift, bind_ok,
    draw_width _ drawWidth, row_count rows _ drawWidth powRows, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    colsOk, coefLen, accumulator_room rows bounded, weight_check_admitted matrix weightsValid,
    coefficient_check_admitted coefficients coefficientsValid, madeEq, scaledRun, outputsRun]

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_fold_rows
