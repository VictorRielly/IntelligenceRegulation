import SlotVerifyField
import ZK60Formal.ExecOpeningM

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord fromWord)
open ZK60.Exec (Fp Fp2 mMsg)

theorem ne_refines (x y : field.Fp2) :
    core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 x y =
      ok (decide (toWord x ≠ toWord y)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, eq_run, bind_ok]
  by_cases h : toWord x = toWord y <;> simp [h]

def sumMismatch (q : Slice field.Fp2) (value : field.Fp2) : Result Bool := do
  let f ← Slice.index_usize q 0#usize
  let f1 ← Slice.index_usize q 512#usize
  let f2 ← field.Fp2.add f f1
  let f3 ← field.Fp.new 512#u64
  let got ← field.Fp2.mul_base f2 f3
  core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 got value

theorem sum_mismatch_refines (q : Slice field.Fp2) (value : field.Fp2)
    (size : q.val.length = 1024) :
    sumMismatch q value = ok (decide
      ((((q.val.map toWord).getD 0 Fp2.zero).add ((q.val.map toWord).getD mMsg Fp2.zero)).mulBase
        (Fp.new (UInt64.ofNat mMsg)) ≠ toWord value)) := by
  have atZero : (0#usize).val < q.length := by change 0 < q.val.length; omega
  have atMiddle : (512#usize).val < q.length := by change 512 < q.val.length; omega
  have readZero := SlotIrEval.slice_read q 0#usize atZero
  have readMiddle := SlotIrEval.slice_read q 512#usize atMiddle
  have zeroNat : 0 < q.val.length := atZero
  have middleNat : 512 < q.val.length := atMiddle
  have zeroWord : (q.val.map toWord).getD 0 Fp2.zero = toWord q.val[0] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem zeroNat, Option.map_some, Option.getD_some]
  have middleWord : (q.val.map toWord).getD mMsg Fp2.zero = toWord q.val[512] := by
    simp only [mMsg, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem middleNat, Option.map_some, Option.getD_some]
  unfold sumMismatch
  rw [readZero, bind_ok, readMiddle, bind_ok, SlotIrEval.add_run, bind_ok, fp_new, bind_ok,
    mul_base_run, bind_ok, ne_refines]
  simp only [SlotIrEval.toWord_fromWord, D102.FieldBridge.toExecFp_ofExecFp, zeroWord, middleWord]
  rfl

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.ne_refines
#print axioms SlotVerify.MaskPrefix.sum_mismatch_refines
