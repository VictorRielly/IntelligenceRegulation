import TowerBaseHorner

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (spec_success)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open ZK60.B6b.TowerExec
open private cast_usize from SlotVerifyBytes

private theorem u64_view (value : U64) : UInt64.ofBitVec value.bv = UInt64.ofNat value.val := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt value.bv.isLt).symm

theorem two_adic_root_refines (codeLog : U32) (supported : codeLog.val ≤ 32) :
    field.Fp.two_adic_root codeLog = ok (ofExecFp (twoAdicRoot codeLog.val)) := by
  have guard : codeLog ≤ field.TWO_ADICITY := by
    rw [field.TWO_ADICITY]
    exact supported
  have baseSub : field.P - 1#u64 = ok (18446744069414584320#u64) := by
    rw [field.P]
    rfl
  have baseShift : (18446744069414584320#u64 >>> field.TWO_ADICITY) = ok (4294967295#u64) := by
    rw [field.TWO_ADICITY]
    rfl
  have room : codeLog.val ≤ field.TWO_ADICITY.val := guard
  obtain ⟨difference, sub, diffVal, _⟩ := spec_success (U32.sub_spec room)
  have diffEq : difference.val = 32 - codeLog.val := by
    rw [diffVal, field.TWO_ADICITY]
    rfl
  obtain ⟨exponent, shift, expVal, _⟩ := spec_success
    (U64.ShiftLeft_spec 1#u64 difference (by rw [diffEq]; omega))
  have expEq : exponent.val = 2^(32-codeLog.val) := by
    have below : 2^difference.val < 2^64 := Nat.pow_lt_pow_right (by decide) (by rw [diffEq]; omega)
    rw [U64.size, U64.numBits] at expVal
    have normalized : exponent.val = 2^difference.val := by
      simpa only [UScalarTy.numBits, show (1#u64).val = 1 from rfl, Nat.shiftLeft_eq,
        one_mul, Nat.mod_eq_of_lt below] using expVal
    exact normalized.trans (congrArg (fun k => 2^k) diffEq)
  have expView : UInt64.ofBitVec exponent.bv = UInt64.ofNat (2^(32-codeLog.val)) :=
    (u64_view exponent).trans (congrArg UInt64.ofNat expEq)
  rw [field.Fp.two_adic_root]
  simp only [guard, massert, ↓reduceIte, bind_ok, baseSub, baseShift,
    sub, shift, MaskDirect.fp_pow, toExecFp_ofExecFp]
  rw [expView, field.GENERATOR]
  rfl

theorem point_refines (codeLog : U32) (index : Usize) (supported : codeLog.val ≤ 32) :
    base_arith.point codeLog index = ok (ofExecFp (evalPt codeLog.val index.val)) := by
  rw [base_arith.point, SlotVerify.fp_new, bind_ok,
    two_adic_root_refines codeLog supported, bind_ok]
  simp only [lift, bind_ok, MaskDirect.fp_pow, SlotVerify.fp_mul, toExecFp_ofExecFp]
  rw [cast_usize, field.GENERATOR]
  rfl

theorem domain_refines (codeLog : U32) (bits : System.Platform.numBits = 64)
    (within : codeLog.val < 64) : ∃ domain : Usize,
      base_arith.domain codeLog = ok (some domain) ∧ domain.val = 2^codeLog.val := by
  have width : core.num.Usize.BITS.val = 64 := by
    simp only [core.num.Usize.BITS, UScalarTy.numBits, bits]
    rfl
  have guard : ¬ codeLog >= core.num.Usize.BITS := by
    change ¬ core.num.Usize.BITS.val ≤ codeLog.val
    omega
  obtain ⟨domain, run, value, _⟩ := spec_success
    (Usize.ShiftLeft_spec 1#usize codeLog (by simpa only [UScalarTy.numBits, bits] using within))
  have below : 2^codeLog.val < 2^64 := Nat.pow_lt_pow_right (by decide) within
  have exactValue : domain.val = 2^codeLog.val := by
    rw [Usize.size, Usize.numBits] at value
    simpa only [UScalarTy.numBits, bits, show (1#usize).val = 1 from rfl,
      Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt below] using value
  refine ⟨domain, ?_, exactValue⟩
  simp only [base_arith.domain, guard, ↓reduceIte, run, bind_ok]

theorem domain_refused (codeLog : U32) (bits : System.Platform.numBits = 64)
    (outside : 64 ≤ codeLog.val) : base_arith.domain codeLog = ok none := by
  have width : core.num.Usize.BITS.val = 64 := by
    simp only [core.num.Usize.BITS, UScalarTy.numBits, bits]
    rfl
  have guard : codeLog >= core.num.Usize.BITS := by
    change core.num.Usize.BITS.val ≤ codeLog.val
    omega
  simp only [base_arith.domain, guard, ↓reduceIte]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.two_adic_root_refines
#print axioms SlotVerify.TowerBase.point_refines
#print axioms SlotVerify.TowerBase.domain_refines
#print axioms SlotVerify.TowerBase.domain_refused
