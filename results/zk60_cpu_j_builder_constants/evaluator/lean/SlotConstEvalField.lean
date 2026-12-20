import FieldBridge
import ZK60Formal.ExecMle
import SlotTableEval.Funs

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result slot_table_eval
open ZK60.Exec (Fp Fp2)
open D102.FieldBridge (toExecFp ofExecFp)

private def fieldCast (x : field.Fp2) : field_spike.field.Fp2 := ⟨x.c0, x.c1⟩

def toWord (x : field.Fp2) : Fp2 := D102.FieldBridge.toExecFp2 (fieldCast x)

def fromWord (x : Fp2) : field.Fp2 := ⟨ofExecFp x.c0, ofExecFp x.c1⟩

@[simp] theorem toWord_fromWord (x : Fp2) : toWord (fromWord x) = x := by
  cases x
  simp [toWord, fromWord, fieldCast, D102.FieldBridge.toExecFp2]

@[simp] theorem fromWord_toWord (x : field.Fp2) : fromWord (toWord x) = x := by cases x; rfl

@[simp] theorem word_zero : toWord field.Fp2.ZERO = Fp2.zero := by
  rw [field.Fp2.ZERO, field.Fp.ZERO]
  rfl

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
private theorem sameNeg (x : U64) : field.Fp.neg x = field_spike.field.Fp.neg x := by
  simp only [field.Fp.neg, field_spike.field.Fp.neg, sameP]
private theorem sameReduce (x : U128) : field.reduce128 x = field_spike.field.reduce128 x := by
  simp only [field.reduce128, field_spike.field.reduce128, sameEps, sameNew]
private theorem sameMul (x y : U64) : field.Fp.mul x y = field_spike.field.Fp.mul x y := by
  simp only [field.Fp.mul, field_spike.field.Fp.mul, sameReduce]

theorem add_run (x y : field.Fp2) : field.Fp2.add x y = ok (fromWord ((toWord x).add (toWord y))) := by
  simp only [field.Fp2.add, sameAdd, D102.FieldBridge.Fp.add_eq, bind_ok, toWord, fieldCast,
    D102.FieldBridge.toExecFp2, fromWord, Fp2.add]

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

theorem neg_run (x : field.Fp2) (canon : (toWord x).Canon) :
    field.Fp2.neg x = ok (fromWord (toWord x).neg) := by
  have ca : (toExecFp x.c0).Canon := canon.1
  have cb : (toExecFp x.c1).Canon := canon.2
  simp only [field.Fp2.neg, sameNeg, D102.FieldBridge.Fp.neg_eq _ ca,
    D102.FieldBridge.Fp.neg_eq _ cb, bind_ok, toWord, fieldCast,
    D102.FieldBridge.toExecFp2, fromWord, Fp2.neg]

theorem from_u64_run (word : U64) :
    field.Fp2.from_u64 word = ok (fromWord (Fp2.fromU64 (UInt64.ofBitVec word.bv))) := by
  simp only [field.Fp2.from_u64, field.Fp2.from_base, sameNew, D102.FieldBridge.Fp.new_eq, bind_ok]
  rw [field.Fp.ZERO]
  rfl

theorem fp_new_run (word : U64) :
    field.Fp.new word = ok (ofExecFp (Fp.new (UInt64.ofBitVec word.bv))) := by
  rw [sameNew, D102.FieldBridge.Fp.new_eq]

theorem word_as_uint64 (word : U64) : UInt64.ofBitVec word.bv = UInt64.ofNat word.val := by
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (U64.lt_succ_max word)]
  rfl


end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.add_run
#print axioms SlotVerify.TableBuilder.Native.sub_run
#print axioms SlotVerify.TableBuilder.Native.mul_run
#print axioms SlotVerify.TableBuilder.Native.mul_base_run
#print axioms SlotVerify.TableBuilder.Native.neg_run
#print axioms SlotVerify.TableBuilder.Native.from_u64_run
