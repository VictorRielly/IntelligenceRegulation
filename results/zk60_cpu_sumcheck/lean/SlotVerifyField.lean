import SlotVerifyWords
import ZK60Formal.ExecMle

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open SlotIrEval (toWord fromWord toWord_fromWord)
open D102.FieldBridge (toExecFp ofExecFp)

private theorem sameP : field.P = field_spike.field.P := by rw [field.P, field_spike.field.P]
private theorem sameEps : field.EPSILON = field_spike.field.EPSILON := by
  rw [field.EPSILON, field_spike.field.EPSILON]
private theorem sameOne : field.Fp.ONE = field_spike.field.Fp.ONE := by
  rw [field.Fp.ONE, field_spike.field.Fp.ONE]
private theorem sameNew (x : Std.U64) : field.Fp.new x = field_spike.field.Fp.new x := by
  simp only [field.Fp.new, field_spike.field.Fp.new, sameP]
private theorem sameReduce (x : Std.U128) : field.reduce128 x = field_spike.field.reduce128 x := by
  simp only [field.reduce128, field_spike.field.reduce128, sameEps, sameNew]
private theorem sameMul (x y : Std.U64) : field.Fp.mul x y = field_spike.field.Fp.mul x y := by
  simp only [field.Fp.mul, field_spike.field.Fp.mul, sameReduce]
private theorem sameSquare (x : Std.U64) : field.Fp.square x = field_spike.field.Fp.square x := by
  simp only [field.Fp.square, field_spike.field.Fp.square, sameMul]
private theorem sameSub (x y : Std.U64) : field.Fp.sub x y = field_spike.field.Fp.sub x y := by
  simp only [field.Fp.sub, field_spike.field.Fp.sub, sameEps]
private theorem samePow (x e : Std.U64) : field.Fp.pow x e = field_spike.field.Fp.pow x e := by
  simp only [field.Fp.pow, field_spike.field.Fp.pow, field.Fp.pow_loop, field_spike.field.Fp.pow_loop,
    field.Fp.pow_loop.body, field_spike.field.Fp.pow_loop.body, sameOne, sameMul, sameSquare]
private theorem sameInv (x : Std.U64) : field.Fp.inv x = field_spike.field.Fp.inv x := by
  simp only [field.Fp.inv, field_spike.field.Fp.inv, sameP, samePow]

@[simp] theorem word_one : toWord field.Fp2.ONE = Fp2.one := by rw [field.Fp2.ONE, field.Fp.ONE, field.Fp.ZERO]; rfl
@[simp] theorem from_to (x : field.Fp2) : fromWord (toWord x) = x := by cases x; rfl

theorem fp_new (x : Std.U64) : field.Fp.new x = ok (ofExecFp (Fp.new (UInt64.ofBitVec x.bv))) := by
  rw [sameNew, D102.FieldBridge.Fp.new_eq]

theorem fp_mul (x y : field.Fp) : field.Fp.mul x y = ok (ofExecFp ((toExecFp x).mul (toExecFp y))) := by
  rw [sameMul, D102.FieldBridge.Fp.mul_eq]

theorem fp_inv (x : field.Fp) (nonzero : toExecFp x ≠ Fp.zero) :
    field.Fp.inv x = ok (ofExecFp (toExecFp x).inv) := by
  rw [sameInv, D102.FieldBridge.Fp.inv_eq]
  intro hz
  apply nonzero
  rw [hz]
  rfl

theorem sub_base_run (x : field.Fp2) (y : field.Fp) :
    field.Fp2.sub_base x y = ok (fromWord ((toWord x).subBase (toExecFp y))) := by
  rcases x with ⟨a, b⟩
  unfold field.Fp2.sub_base Fp2.subBase
  rw [sameSub, D102.FieldBridge.Fp.sub_eq, bind_ok]
  rfl

theorem mul_base_run (x : field.Fp2) (y : field.Fp) :
    field.Fp2.mul_base x y = ok (fromWord ((toWord x).mulBase (toExecFp y))) := by
  unfold field.Fp2.mul_base Fp2.mulBase
  rw [fp_mul, bind_ok, fp_mul, bind_ok]
  rfl

theorem eq_run (x y : field.Fp2) :
    field.Fp2.Insts.CoreCmpPartialEqFp2.eq x y = ok (decide (toWord x = toWord y)) := by
  have same : toWord x = toWord y ↔ x = y := by
    constructor
    · intro h
      simpa using congrArg fromWord h
    · exact congrArg toWord
  rcases x with ⟨x0, x1⟩
  rcases y with ⟨y0, y1⟩
  have lanes : toWord ⟨x0, x1⟩ = toWord ⟨y0, y1⟩ ↔ x0 = y0 ∧ x1 = y1 := by
    simpa only [field.Fp2.mk.injEq] using same
  have compare : decide (toWord ⟨x0, x1⟩ = toWord ⟨y0, y1⟩) = decide (x0 = y0 ∧ x1 = y1) := by
    by_cases h : x0 = y0 ∧ x1 = y1 <;> simp [lanes, h]
  rw [compare]
  by_cases h0 : x0 = y0 <;> by_cases h1 : x1 = y1 <;>
    simp [field.Fp2.Insts.CoreCmpPartialEqFp2.eq, field.Fp.Insts.CoreCmpPartialEqFp.eq, h0, h1]

end SlotVerify

#print axioms SlotVerify.eq_run
