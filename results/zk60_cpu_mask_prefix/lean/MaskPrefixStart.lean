import MaskPrefixTail
import MaskPrefixSum

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr MaskFunctional MaskOpening Fp2 combinedWeights mMsg)

def nativeStart {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (t : Transcript) (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (q prox : Slice field.Fp2) (columnCount : Usize) :
    Result (core.result.Result mask_prefix.Prefix mask_prefix.Refusal × Transcript) := do
  let (theta, t1) ← Transcript.challenge_fp2 step t hash
  let (weights, value) ← mask_weights.combined specs fs theta
  if q.len != 1024#usize then .ok (.Err .QLength, t1)
  else
    let mismatch ← sumMismatch q value
    if mismatch then .ok (.Err .Sum, t1)
    else nativeAfterQ step hash t1 weights q prox columnCount

theorem verify_start {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (t : Transcript) (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (q prox : Slice field.Fp2) (columnCount : Usize) (count : specs.val.length = 23) :
    mask_prefix.verify step t hash specs fs q prox columnCount =
      nativeStart step hash t specs fs q prox columnCount := by
  have specLen : specs.len = 23#usize := UScalar.eq_of_val_eq count
  have twice : 2#usize * 23#usize = ok 46#usize := by
    obtain ⟨out, ran, val⟩ := SlotIrEval.spec_success (Usize.mul_spec (x := 2#usize) (y := 23#usize) (by scalar_tac))
    have eq : out = 46#usize := UScalar.eq_of_val_eq val
    simpa only [eq] using ran
  have plusFour : 46#usize + 4#usize = ok 50#usize := by
    obtain ⟨out, ran, val⟩ := SlotIrEval.spec_success (Usize.add_spec (x := 46#usize) (y := 4#usize) (by scalar_tac))
    have eq : out = 50#usize := UScalar.eq_of_val_eq val
    simpa only [eq] using ran
  have plusTwo : 46#usize + 2#usize = ok 48#usize := by
    obtain ⟨out, ran, val⟩ := SlotIrEval.spec_success (Usize.add_spec (x := 46#usize) (y := 2#usize) (by scalar_tac))
    have eq : out = 48#usize := UScalar.eq_of_val_eq val
    simpa only [eq] using ran
  simp only [mask_prefix.verify, nativeStart, nativeAfterQ, nativeAfterDraws, nativeColumns,
    sumMismatch, qLabel, proxLabel, specLen, twice, plusFour, plusTwo, lift, bind_ok, Std.bind_assoc]

theorem trace_start (H : HIn → Dig) (fs : List MaskFunctional) (op : MaskOpening) (t : Tr) :
    tracePrefix H 23 fs op t =
      let first := t.challengeFp2 H
      let cw := combinedWeights 23 fs first.1
      if op.q.length ≠ 1024 then .error (.qLen, first.2)
      else if ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase
          (ZK60.Exec.Fp.new (UInt64.ofNat mMsg)) ≠ cw.2 then .error (.sum, first.2)
      else modelAfterQ H first.2 cw.1 op.q op.prox op.columns.length := by
  rfl

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.verify_start
#print axioms SlotVerify.MaskPrefix.trace_start
