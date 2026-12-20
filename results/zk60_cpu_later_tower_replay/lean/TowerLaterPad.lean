import TowerBatchAssemble
import TowerLaterPositions

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (Role Shp padded)
open SlotIrEval (toWord)
open SlotVerify (spec_success)
open alloc.vec (Vec)
open private TowerBatch.concatenate from TowerBatchAssemble

def paddedView (r : core.result.Result (Vec field.Fp2) later_rung.Refusal) : Option (List Fp2) :=
  match r with
  | .Err _ => none
  | .Ok words => some (words.val.map toWord)

private theorem product_fits (a b : Usize) (fits : a.val * b.val ≤ Usize.max) :
    ∃ cells, Usize.checked_mul a b = some cells ∧ cells.val = a.val * b.val := by
  have spec := Usize.checked_mul_bv_spec a b
  cases ran : Usize.checked_mul a b with
  | none => rw [ran] at spec; omega
  | some cells =>
    rw [ran] at spec
    exact ⟨cells, rfl, spec.2.1⟩

/-- Pad an incoming weight list with zeros through the row-fold rectangle. -/
theorem pad_coefficients_refines (weights : Vec field.Fp2) (source : first_fold.Shape)
    (role : Role) (rowVars : Usize)
    (rows : source.rows.val ≤ 2 ^ rowVars.val) (bits : rowVars.val < Usize.numBits)
    (cap : 2 ^ rowVars.val * source.width.val ≤ Usize.max)
    (shape : (TowerFold.modelShape role source).rowVars = rowVars.val) :
    ∃ r, later_rung.pad_coefficients weights source rowVars = ok r ∧
      paddedView r = (do
        guard (weights.length = source.rows.val * source.width.val)
        some (padded (TowerFold.modelShape role source) (weights.val.map toWord))) := by
  have originalFits : source.rows.val * source.width.val ≤ Usize.max :=
    (Nat.mul_le_mul_right _ rows).trans cap
  obtain ⟨cells, cellRun, cellValue⟩ := product_fits source.rows source.width originalFits
  have platform : rowVars.val < System.Platform.numBits := by
    simpa only [Usize.numBits, UScalarTy.Usize_numBits_eq] using bits
  obtain ⟨fullRows, shiftRun, shiftValue, _⟩ := spec_success (Usize.ShiftLeft_spec 1#usize rowVars platform)
  have allRows : fullRows.val = 2 ^ rowVars.val := by
    rw [shiftValue, Nat.shiftLeft_eq]
    have one : (1#usize).val = 1 := by scalar_tac
    rw [one, Nat.one_mul, Nat.mod_eq_of_lt]
    rw [Usize.size_scalarTac_eq.2, ← Usize.numBits_eq]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) bits
  obtain ⟨full, fullRun, fullValue⟩ := product_fits fullRows source.width (by rwa [allRows])
  have fullValue' := fullValue.trans (congrArg (· * source.width.val) allRows)
  have fits : cells.val ≤ full.val := by
    rw [cellValue, fullValue']
    exact Nat.mul_le_mul_right _ rows
  have nativeFits : ¬ full < cells := Nat.not_lt.mpr fits
  by_cases length : weights.length = source.rows.val * source.width.val
  · have same : weights.len = cells := UScalar.eq_of_val_eq (length.trans cellValue.symm)
    obtain ⟨gap, subRun, gapValue, _⟩ := spec_success (Usize.sub_spec (x := full) (y := cells) fits)
    obtain ⟨zeros, init, zerosVal, zerosLen⟩ :=
      spec_success (alloc.vec.from_elem_global_spec field.Fp2.Insts.CoreCloneClone field.Fp2.ZERO gap rfl)
    have appendFits : weights.length + zeros.length ≤ Usize.max := by
      rw [← cellValue] at length
      rw [zerosLen, gapValue]
      have limit : full.val ≤ Usize.max := by scalar_tac
      omega
    obtain ⟨out, appendRun, _, outValue⟩ := TowerBatch.concatenate weights zeros appendFits
    refine ⟨.Ok out, ?_, ?_⟩
    · simp (config := { zetaHave := true }) only [later_rung.pad_coefficients, cellRun, shiftRun, fullRun, lift, bind_ok, bind_tc_ok,
        core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch, same, nativeFits,
        bne_self_eq_false, Bool.false_eq_true, ite_false,
        subRun, init, appendRun]
      rfl
    · have rowsModel : (TowerFold.modelShape role source).rows = source.rows.val := rfl
      have widthModel : (TowerFold.modelShape role source).width = source.width.val := rfl
      simp [paddedView, outValue, zerosVal, gapValue, cellValue, fullValue', shape, padded, rowsModel,
        widthModel, SlotIrEval.toWord_zero, guard, length]
  · have different : ¬ weights.len = cells := by
      intro same
      apply length
      exact (congrArg UScalar.val same).trans cellValue
    refine ⟨.Err .Geometry, ?_, by simp [paddedView, guard, length]⟩
    simp (config := { zetaHave := true }) only [later_rung.pad_coefficients, cellRun, shiftRun, fullRun, lift, bind_ok, bind_tc_ok,
      core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch, different,
      bne_iff_ne, if_pos, different]
    exact if_pos different

#print axioms pad_coefficients_refines

end TowerLater
