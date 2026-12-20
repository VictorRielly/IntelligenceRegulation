import MaskDirectField

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord fromWord next_index slice_read indexed_loop)
open private word_loop from SlotIrEvalBridge

theorem dot_b_refines (values : Slice field.Fp2) (weights : Slice field.Fp) :
    mask_direct.dot_b values weights =
      ok (fromWord (ZK60.Exec.dotB (values.val.map toWord) (weights.val.map toExecFp))) := by
  let xs := values.val.zip weights.val
  let step := fun (acc : ZK60.Exec.Fp2) (p : field.Fp2 × field.Fp) =>
    acc.add ((toWord p.1).mulBase (toExecFp p.2))
  let body := fun state : field.Fp2 × Usize => mask_direct.dot_b_loop.body values weights state.1 state.2
  have limit : xs.length ≤ Usize.max := by
    have bound := values.length_ineq
    change values.val.length ≤ Usize.max at bound
    simp only [xs, List.length_zip]
    omega
  have doneAt (acc : field.Fp2) (j : Usize) (ending : j.val = xs.length) :
      body (acc, j) = ok (done acc) := by
    have atMin : j.val = min values.val.length weights.val.length := by
      simpa only [xs, List.length_zip] using ending
    by_cases more : j < values.len
    · have stop : ¬ j < weights.len := by
        change j.val < values.val.length at more
        change ¬ j.val < weights.val.length
        omega
      simp only [body, mask_direct.dot_b_loop.body, more, stop, ↓reduceIte]
    · simp only [body, mask_direct.dot_b_loop.body, more, ↓reduceIte]
  have stepAt (acc : field.Fp2) (j : Usize) (within : j.val < xs.length) (next : Usize)
      (inc : j + 1#usize = ok next) : body (acc, j) =
      ok (cont (fromWord (step (toWord acc) xs[j.val]), next)) := by
    have inside : j.val < values.val.length ∧ j.val < weights.val.length := by
      simpa only [xs, List.length_zip, Nat.lt_min] using within
    have vl : j < values.len := inside.1
    have wl : j < weights.len := inside.2
    simp only [body, mask_direct.dot_b_loop.body, vl, wl, ↓reduceIte,
      slice_read values j inside.1, slice_read weights j inside.2,
      SlotVerify.mul_base_run, SlotIrEval.add_run, SlotIrEval.toWord_fromWord, bind_ok, inc]
    simp only [step, xs, List.getElem_zip]
  obtain ⟨out, ran, view⟩ := word_loop xs limit step body doneAt stepAt field.Fp2.ZERO
  have model : xs.foldl step (toWord field.Fp2.ZERO) =
      ZK60.Exec.dotB (values.val.map toWord) (weights.val.map toExecFp) := by
    simp only [ZK60.Exec.dotB, List.zip_map, List.foldl_map, xs, step, SlotIrEval.toWord_zero, Prod.map]
  have result : out = fromWord (ZK60.Exec.dotB (values.val.map toWord) (weights.val.map toExecFp)) := by
    rw [← model, ← view, SlotVerify.from_to]
  rw [result] at ran
  exact ran

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.dot_b_refines
