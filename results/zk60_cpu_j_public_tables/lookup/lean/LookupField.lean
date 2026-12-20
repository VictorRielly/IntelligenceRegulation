import HostIndex
import ZK60Formal.BlockW16U1TabBase

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open ZK60.Exec (Fp Fp2)
open ZK60.Exec.Block.Join.W16 (wordGF)
open ZK60.Exec.Block.Join.W16.Tab (foldWd)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open ZK60.Circuit (GF)

theorem native_from_u64 (value : U64) :
    field.Fp2.from_u64 value = ok (fromWord (wordGF (value.val : GF))) := by
  have word : Fp.new (UInt64.ofBitVec value.bv) = Fp.ofGF (value.val : GF) := by
    apply Fp.toGF_injective (Fp.new_canon _) (Fp.ofGF_canon _)
    rw [Fp.toGF_new, Fp.toGF_ofGF]
    rfl
  simp only [field.Fp2.from_u64, fp_new_run, bind_ok, native_from_base, toExecFp_ofExecFp, word, wordGF]

private theorem base_add_exact (x y : field.Fp) :
    field.Fp.add x y = ok (ofExecFp ((toExecFp x).add (toExecFp y))) := by
  have sameP : field.P = field_spike.field.P := by rw [field.P, field_spike.field.P]
  have sameEps : field.EPSILON = field_spike.field.EPSILON := by rw [field.EPSILON, field_spike.field.EPSILON]
  have sameNew (a : U64) : field.Fp.new a = field_spike.field.Fp.new a := by
    simp only [field.Fp.new, field_spike.field.Fp.new, sameP]
  simpa only [field.Fp.add, field_spike.field.Fp.add, sameEps, sameNew] using D102.FieldBridge.Fp.add_eq x y

theorem native_public_add (x y : field.Fp2) :
    field.Fp2.add x y = ok (fromWord ((toWord x).add (toWord y))) := by
  have rawView (value : field.Fp2) :
      toWord value = ⟨toExecFp value.c0, toExecFp value.c1⟩ := rfl
  simp only [field.Fp2.add, base_add_exact, bind_ok, rawView, fromWord, Fp2.add]

theorem native_lookup_compressed (x tag : U64) (y : field.Fp) (group : U64)
    (beta beta2 gamma : field.Fp2) (yField : GF) (embed : toExecFp y = Fp.ofGF yField)
    (square : toWord beta2 = (toWord beta).mul (toWord beta)) :
    lookup_tables.compressed x tag y group beta beta2 gamma =
      ok (fromWord (foldWd (toWord beta) (toWord gamma) ⟨(x.val : GF), (tag.val : GF), yField, (group.val : GF)⟩)) := by
  simp only [lookup_tables.compressed, native_from_u64, native_from_base, mul_run, native_public_add, bind_ok,
    toWord_fromWord, square, embed, foldWd, wordGF]

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_lookup_compressed
