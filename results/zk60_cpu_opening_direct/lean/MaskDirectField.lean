import SlotVerifyField
import ZK60Formal.ExecOpeningM

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp ofExecFp)
open private samePow sameSub from SlotVerifyField

theorem fp_pow (x e : field.Fp) : field.Fp.pow x e =
    ok (ofExecFp ((toExecFp x).pow (UInt64.ofBitVec e.bv))) := by
  rw [samePow, D102.FieldBridge.Fp.pow_eq]

theorem fp_sub (x y : field.Fp) : field.Fp.sub x y =
    ok (ofExecFp ((toExecFp x).sub (toExecFp y))) := by
  rw [sameSub, D102.FieldBridge.Fp.sub_eq]

theorem inv_total_refines (x : field.Fp) : mask_direct.inv_total x =
    ok (ofExecFp (toExecFp x).inv) := by
  have room : (2#u64).val ≤ field.P.val := by rw [field.P]; scalar_tac
  obtain ⟨exponent, run, value, _⟩ := SlotIrEval.spec_success (U64.sub_spec room)
  have exactExponent : exponent = 18446744069414584319#u64 := by
    apply UScalar.eq_of_val_eq
    rw [value, field.P]
    rfl
  rw [exactExponent] at run
  rw [mask_direct.inv_total, run, bind_ok, fp_pow]
  rfl

@[simp] theorem word_one : toExecFp field.Fp.ONE = ZK60.Exec.Fp.one := by
  rw [field.Fp.ONE]
  rfl

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.fp_pow
#print axioms SlotVerify.MaskDirect.fp_sub
#print axioms SlotVerify.MaskDirect.inv_total_refines
