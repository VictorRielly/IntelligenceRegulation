import TowerBaseDot

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord fromWord slice_read spec_success)
open D102.FieldBridge (toExecFp)

private theorem horner_loop_refines (words : Slice field.Fp2) (point : field.Fp)
    (remaining : Nat) : ∀ (i : Usize) (acc : field.Fp2), i.val = remaining →
      i.val ≤ words.length → base_arith.horner_loop words point acc i =
      ok (fromWord ((words.val.take i.val).foldr
        (fun c x => (x.mulBase (toExecFp point)).add (toWord c)) (toWord acc))) := by
  induction remaining with
  | zero =>
    intro i acc zero _
    have stop : ¬ i > 0#usize := by change ¬ 0 < i.val; omega
    rw [base_arith.horner_loop, loop]
    simp [base_arith.horner_loop.body, stop, zero, SlotVerify.from_to]
  | succ remaining ih =>
    intro i acc value bound
    have more : i > 0#usize := by change 0 < i.val; omega
    have room : (1#usize).val ≤ i.val := by change 1 ≤ i.val; omega
    obtain ⟨prev, sub, prevVal, _⟩ := spec_success (Usize.sub_spec room)
    have prior : prev.val = remaining := by change prev.val = i.val - 1 at prevVal; omega
    have within : prev.val < words.length := by omega
    have rest := ih prev
      (fromWord (((toWord acc).mulBase (toExecFp point)).add (toWord words.val[prev.val])))
      prior (by omega)
    have step : base_arith.horner_loop.body words point acc i =
        ok (cont (fromWord (((toWord acc).mulBase (toExecFp point)).add
          (toWord words.val[prev.val])), prev)) := by
      simp only [base_arith.horner_loop.body, more, ↓reduceIte, sub, bind_ok,
        SlotVerify.mul_base_run, slice_read words prev within, SlotIrEval.add_run,
        SlotIrEval.toWord_fromWord]
    rw [base_arith.horner_loop, loop]
    simp only [step, bind_ok]
    change base_arith.horner_loop words point _ prev = _
    rw [rest]
    have split : words.val.take i.val = words.val.take prev.val ++ [words.val[prev.val]] := by
      rw [show i.val = prev.val + 1 by omega]
      exact List.take_succ_eq_append_getElem within
    simp only [split, List.foldr_append, List.foldr_cons, List.foldr_nil,
      SlotIrEval.toWord_fromWord]

theorem horner_refines (words : Slice field.Fp2) (point : field.Fp) :
    base_arith.horner words point = ok (fromWord ((words.val.map toWord).foldr
      (fun c x => (x.mulBase (toExecFp point)).add c) ZK60.Exec.Fp2.zero)) := by
  have run := horner_loop_refines words point words.length words.len field.Fp2.ZERO rfl (by rfl)
  have size : words.len.val = words.val.length := rfl
  simpa only [base_arith.horner, size, List.take_length, List.foldr_map,
    SlotIrEval.toWord_zero] using run

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.horner_refines
