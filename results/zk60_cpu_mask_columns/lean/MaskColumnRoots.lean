import MaskDirectPrepared

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (spec_success)

private theorem modulus_minus_one : field.P - 1#u64 = ok 18446744069414584320#u64 := by
  obtain ⟨out, run, value, _⟩ := spec_success
    (U64.sub_spec (x := field.P) (y := 1#u64) (by rw [field.P]; scalar_tac))
  have eq : out = 18446744069414584320#u64 := by
    apply UScalar.eq_of_val_eq
    rw [value, field.P]
    rfl
  simpa only [eq] using run

private theorem divide_constant (numerator denominator quotient : U64)
    (nonzero : denominator.val ≠ 0) (value : quotient.val = numerator.val / denominator.val) :
    numerator / denominator = ok quotient := by
  obtain ⟨out, run, outValue⟩ := UScalar.div_spec numerator nonzero
  have eq : out = quotient := UScalar.eq_of_val_eq (outValue.trans value.symm)
  simpa only [eq] using run

theorem root512_refines : mask_columns.root512 = ok (ofExecFp (ZK60.Exec.rootFp 9)) := by
  have divided := divide_constant 18446744069414584320#u64 512#u64
    36028797010575360#u64 (by decide) (by decide)
  rw [mask_columns.root512, mask_columns.ROOT512_EXP, modulus_minus_one, bind_ok,
    divided, bind_ok, MaskDirect.fp_pow]
  rfl

theorem root4096_refines : mask_columns.root4096 = ok (ofExecFp (ZK60.Exec.rootFp 12)) := by
  have divided := divide_constant 18446744069414584320#u64 4096#u64
    4503599626321920#u64 (by decide) (by decide)
  rw [mask_columns.root4096, mask_columns.ROOT4096_EXP, modulus_minus_one, bind_ok,
    divided, bind_ok, MaskDirect.fp_pow]
  rfl

theorem point_refines (omega : field.Fp) (position : Usize) :
    mask_columns.point omega position = ok (ofExecFp (ZK60.Exec.cosetPt (toExecFp omega) position.val)) := by
  have castWord : UInt64.ofBitVec (UScalar.cast .U64 position).bv = UInt64.ofNat position.val := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
    change (UScalar.cast .U64 position).val = _
    rw [UScalar.cast_val_eq]
    rfl
  simp only [mask_columns.point, lift, bind_ok, MaskDirect.fp_pow, SlotVerify.fp_mul,
    toExecFp_ofExecFp, castWord]
  rfl

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.root512_refines
#print axioms SlotVerify.MaskColumns.root4096_refines
#print axioms SlotVerify.MaskColumns.point_refines
