import SlotVerifyTerminalParts

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open SlotIrEval (toWord values next_index slice_read)

private theorem degenerate_loop_refines (challenges : Slice field.Fp2) (remaining : Nat) :
    ∀ i : Std.Usize, i.val + remaining = challenges.length →
      slot_ir_eval.degenerate_loop challenges i = ok (ZK60.Exec.Slot.degenerate ((values challenges).drop i.val)) := by
  induction remaining with
  | zero =>
    intro i size
    have stop : ¬ i < challenges.len := by change ¬ i.val < challenges.length; omega
    have empty : challenges.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    unfold slot_ir_eval.degenerate_loop
    rw [loop]
    simp [slot_ir_eval.degenerate_loop.body, stop, values, ← List.map_drop, empty, ZK60.Exec.Slot.degenerate]
  | succ remaining ih =>
    intro i size
    have more : i < challenges.len := by change i.val < challenges.length; omega
    have h : i.val < challenges.length := more
    let x := challenges.val[i.val]
    have row : challenges.val.drop i.val = x :: challenges.val.drop (i.val + 1) := List.drop_eq_getElem_cons h
    have found : Slice.index_usize challenges i = ok x := slice_read challenges i h
    by_cases zero : (toWord x).isZero = true
    · have run : slot_ir_eval.degenerate_loop.body challenges i = ok (done true) := by
        simp [slot_ir_eval.degenerate_loop.body, more, found, is_zero_run, zero]
      unfold slot_ir_eval.degenerate_loop
      rw [loop, run, bind_ok]
      simp [ZK60.Exec.Slot.degenerate, values, ← List.map_drop, row, zero]
    · by_cases one : toWord x = Fp2.one
      · have run : slot_ir_eval.degenerate_loop.body challenges i = ok (done true) := by
          simp [slot_ir_eval.degenerate_loop.body, more, found, is_zero_run, zero, eq_run, one]
        unfold slot_ir_eval.degenerate_loop
        rw [loop, run, bind_ok]
        simp [ZK60.Exec.Slot.degenerate, values, ← List.map_drop, row, one]
      · obtain ⟨next, inc, nextVal⟩ := next_index i challenges.length h challenges.length_ineq
        have step := ih next (by omega)
        have run : slot_ir_eval.degenerate_loop.body challenges i = ok (cont next) := by
          simp [slot_ir_eval.degenerate_loop.body, more, found, is_zero_run, zero, eq_run, one, inc]
        unfold slot_ir_eval.degenerate_loop
        rw [loop, run, bind_ok]
        change slot_ir_eval.degenerate_loop challenges next = _
        rw [step]
        simp [values, ← List.map_drop, row, nextVal, ZK60.Exec.Slot.degenerate, zero, one]

theorem degenerate_refines (challenges : Slice field.Fp2) (main : Std.Usize) (hm : main.val ≤ challenges.length) :
    slot_ir_eval.degenerate challenges main = ok (ZK60.Exec.Slot.degenerate ((values challenges).drop main.val)) := by
  exact degenerate_loop_refines challenges (challenges.length - main.val) main (by omega)

end SlotVerify

#print axioms SlotVerify.degenerate_refines
