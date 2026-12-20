import FieldBridge
import ZK60Formal.ExecMle
import SlotWeightFold.Funs

set_option autoImplicit false

namespace SlotVerify.WeightFold.Native

open Aeneas Aeneas.Std Result slot_weight_fold
open ZK60.Exec (Fp Fp2)
open D102.FieldBridge (toExecFp ofExecFp)

private def fieldCast (x : field.Fp2) : field_spike.field.Fp2 := ⟨x.c0, x.c1⟩

def toWord (x : field.Fp2) : Fp2 := D102.FieldBridge.toExecFp2 (fieldCast x)

def fromWord (x : Fp2) : field.Fp2 := ⟨ofExecFp x.c0, ofExecFp x.c1⟩

@[simp] theorem toWord_fromWord (x : Fp2) : toWord (fromWord x) = x := by
  cases x
  simp [toWord, fromWord, fieldCast, D102.FieldBridge.toExecFp2]

@[simp] theorem fromWord_toWord (x : field.Fp2) : fromWord (toWord x) = x := by cases x; rfl

@[simp] theorem word_one : toWord field.Fp2.ONE = Fp2.one := by
  rw [field.Fp2.ONE, field.Fp.ONE, field.Fp.ZERO]
  rfl

private theorem sameP : field.P = field_spike.field.P := by rw [field.P, field_spike.field.P]
private theorem sameEps : field.EPSILON = field_spike.field.EPSILON := by
  rw [field.EPSILON, field_spike.field.EPSILON]
private theorem sameNonresidue : field.NONRESIDUE = field_spike.field.NONRESIDUE := by
  rw [field.NONRESIDUE, field_spike.field.NONRESIDUE]
private theorem sameNew (x : U64) : field.Fp.new x = field_spike.field.Fp.new x := by
  simp only [field.Fp.new, field_spike.field.Fp.new, sameP]
private theorem sameAdd (x y : U64) : field.Fp.add x y = field_spike.field.Fp.add x y := by
  simp only [field.Fp.add, field_spike.field.Fp.add, sameEps, sameNew]
private theorem sameSub (x y : U64) : field.Fp.sub x y = field_spike.field.Fp.sub x y := by
  simp only [field.Fp.sub, field_spike.field.Fp.sub, sameEps]
private theorem sameReduce (x : U128) : field.reduce128 x = field_spike.field.reduce128 x := by
  simp only [field.reduce128, field_spike.field.reduce128, sameEps, sameNew]
private theorem sameMul (x y : U64) : field.Fp.mul x y = field_spike.field.Fp.mul x y := by
  simp only [field.Fp.mul, field_spike.field.Fp.mul, sameReduce]

theorem sub_run (x y : field.Fp2) : field.Fp2.sub x y = ok (fromWord ((toWord x).sub (toWord y))) := by
  simp only [field.Fp2.sub, sameSub, D102.FieldBridge.Fp.sub_eq, bind_ok, toWord, fieldCast,
    D102.FieldBridge.toExecFp2, fromWord, Fp2.sub]

theorem mul_run (x y : field.Fp2) : field.Fp2.mul x y = ok (fromWord ((toWord x).mul (toWord y))) := by
  simp only [field.Fp2.mul, sameAdd, sameMul, sameNonresidue, D102.FieldBridge.Fp.mul_eq,
    D102.FieldBridge.Fp.add_eq, D102.FieldBridge.toExecFp_ofExecFp, D102.FieldBridge.NONRESIDUE_eq,
    bind_ok, toWord, fieldCast, D102.FieldBridge.toExecFp2, fromWord, Fp2.mul]

theorem mul_base_run (x : field.Fp2) (y : U64) :
    field.Fp2.mul_base x y = ok (fromWord ((toWord x).mulBase (toExecFp y))) := by
  simp only [field.Fp2.mul_base, sameMul, D102.FieldBridge.Fp.mul_eq, bind_ok, toWord, fieldCast,
    D102.FieldBridge.toExecFp2, fromWord, Fp2.mulBase]

theorem fp_new_run (word : U64) :
    field.Fp.new word = ok (ofExecFp (Fp.new (UInt64.ofBitVec word.bv))) := by
  rw [sameNew, D102.FieldBridge.Fp.new_eq]

theorem word_as_uint64 (word : U64) : UInt64.ofBitVec word.bv = UInt64.ofNat word.val := by
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (U64.lt_succ_max word)]
  rfl


theorem fp_sub_run (x y : field.Fp) :
    field.Fp.sub x y = ok (ofExecFp ((toExecFp x).sub (toExecFp y))) := by
  rw [sameSub, D102.FieldBridge.Fp.sub_eq]

theorem fp_reduce_run (word : U128) :
    field.Fp.from_u128 word = ok (ofExecFp (Fp.fromU128 word.val)) := by
  simpa only [field.Fp.from_u128, field_spike.field.Fp.from_u128, sameReduce] using
    D102.FieldBridge.Fp.from_u128_eq word

@[simp] theorem fp_zero_word : toExecFp field.Fp.ZERO = Fp.zero := by
  rw [field.Fp.ZERO]
  rfl

theorem raw_word (x : field.Fp) : (toExecFp x).v.toNat = x.val := by
  simp only [toExecFp, UInt64.toNat_ofBitVec]
  rfl

@[simp] theorem word_c0 (x : field.Fp2) : (toWord x).c0.v.toNat = x.c0.val := raw_word x.c0

@[simp] theorem word_c1 (x : field.Fp2) : (toWord x).c1.v.toNat = x.c1.val := raw_word x.c1

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.fp_reduce_run
