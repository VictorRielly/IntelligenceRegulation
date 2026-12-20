import WeightFoldRun
import WeightFoldPlacement

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open ZK60.Exec (wfBound wfFoldRows wtWeighted eqTableMsb)

theorem native_slot6_rows (matrix : Slice I8) (coefficients : Slice U64) (draws : Slice field.Fp2)
    (area : matrix.val.length = 1024 * 4096) (coefCount : coefficients.val.length = 1024)
    (drawCount : draws.val.length = 10) (weightsValid : ∀ value ∈ matrix.val, -127 ≤ value.val)
    (coefficientsValid : ∀ value ∈ coefficients.val, value.val ≤ 2 ^ 14) :
    ∃ result, weight_fold.slot6_table matrix coefficients draws = ok (.Ok result) ∧
      result.val.map toWord =
        wfFoldRows true (matrix.val.map IScalar.val) 1024 4096
          (wtWeighted (eqTableMsb (draws.val.map toWord)) (coefficients.val.map UScalar.val)) := by
  have rowsVal : (1024#usize).val = 1024 := by scalar_tac
  have colsVal : (4096#usize).val = 4096 := by scalar_tac
  have width : draws.val.length < System.Platform.numBits := by
    rw [drawCount]
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
  have rowsPower : (1024#usize).val = 2 ^ draws.val.length := by rw [rowsVal, drawCount]; rfl
  have colsPower : (4096#usize).val.isPowerOfTwo := by rw [colsVal]; decide +kernel
  have bounded : (1024#usize).val ≤ wfBound := by rw [rowsVal]; decide +kernel
  simpa only [weight_fold.slot6_table, rowsVal, colsVal] using
    native_fold_rows matrix 1024#usize 4096#usize coefficients draws
      (by simpa only [rowsVal, colsVal] using area) (by simpa only [rowsVal] using coefCount)
      width rowsPower colsPower bounded weightsValid coefficientsValid

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_slot6_rows
