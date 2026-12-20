import SlotIrEval.Loop
import ZK60Formal.ExecMle

set_option autoImplicit false

namespace SlotIrEval

abbrev values (s : Aeneas.Std.Slice slot_ir_eval.field.Fp2) : List Word := s.val.map toWord

end SlotIrEval

namespace SlotVerify

export SlotIrEval (spec_success)

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open SlotIrEval (toWord fromWord toWord_fromWord)
open D102.FieldBridge (toExecFp ofExecFp)

private theorem sameEps : field.EPSILON = field_spike.field.EPSILON := by
  rw [field.EPSILON, field_spike.field.EPSILON]
private theorem sameSub (x y : Std.U64) : field.Fp.sub x y = field_spike.field.Fp.sub x y := by
  simp only [field.Fp.sub, field_spike.field.Fp.sub, sameEps]
@[simp] theorem word_one : toWord field.Fp2.ONE = Fp2.one := by rw [field.Fp2.ONE, field.Fp.ONE, field.Fp.ZERO]; rfl
@[simp] theorem from_to (x : field.Fp2) : fromWord (toWord x) = x := by cases x; rfl

theorem sub_run (x y : field.Fp2) : field.Fp2.sub x y = ok (fromWord ((toWord x).sub (toWord y))) := by
  unfold field.Fp2.sub Fp2.sub
  rw [sameSub, D102.FieldBridge.Fp.sub_eq, bind_ok, sameSub, D102.FieldBridge.Fp.sub_eq, bind_ok]
  rfl

end SlotVerify
