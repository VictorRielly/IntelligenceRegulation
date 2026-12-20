import TowerBaseCanon

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord fromWord slice_read)
open private word_loop from SlotIrEvalBridge

theorem dot_refines (coefficients values : Slice field.Fp2) :
    base_arith.dot coefficients values = ok (fromWord
      (ZK60.B6b.TowerExec.dot (coefficients.val.map toWord) (values.val.map toWord))) := by
  let xs := coefficients.val.zip values.val
  let step := fun (acc : ZK60.Exec.Fp2) (p : field.Fp2 × field.Fp2) =>
    acc.add ((toWord p.1).mul (toWord p.2))
  let body := fun state : field.Fp2 × Usize =>
    base_arith.dot_loop.body coefficients values state.1 state.2
  have limit : xs.length ≤ Usize.max := by
    have bound := coefficients.length_ineq
    change coefficients.val.length ≤ Usize.max at bound
    simp only [xs, List.length_zip]
    omega
  have doneAt (acc : field.Fp2) (j : Usize) (ending : j.val = xs.length) :
      body (acc, j) = ok (done acc) := by
    have atMin : j.val = min coefficients.val.length values.val.length := by
      simpa only [xs, List.length_zip] using ending
    by_cases more : j < coefficients.len
    · have stop : ¬ j < values.len := by
        change j.val < coefficients.val.length at more
        change ¬ j.val < values.val.length
        omega
      simp only [body, base_arith.dot_loop.body, more, stop, ↓reduceIte]
    · simp only [body, base_arith.dot_loop.body, more, ↓reduceIte]
  have stepAt (acc : field.Fp2) (j : Usize) (within : j.val < xs.length) (next : Usize)
      (inc : j + 1#usize = ok next) : body (acc, j) =
      ok (cont (fromWord (step (toWord acc) xs[j.val]), next)) := by
    have inside : j.val < coefficients.val.length ∧ j.val < values.val.length := by
      simpa only [xs, List.length_zip, Nat.lt_min] using within
    have cl : j < coefficients.len := inside.1
    have vl : j < values.len := inside.2
    simp only [body, base_arith.dot_loop.body, cl, vl, ↓reduceIte,
      slice_read coefficients j inside.1, slice_read values j inside.2,
      SlotIrEval.mul_run, SlotIrEval.add_run, SlotIrEval.toWord_fromWord, bind_ok, inc]
    simp only [step, xs, List.getElem_zip]
  obtain ⟨out, ran, view⟩ := word_loop xs limit step body doneAt stepAt field.Fp2.ZERO
  have model : xs.foldl step (toWord field.Fp2.ZERO) =
      ZK60.B6b.TowerExec.dot (coefficients.val.map toWord) (values.val.map toWord) := by
    simp only [ZK60.B6b.TowerExec.dot, List.zip_map, List.foldl_map, xs, step,
      SlotIrEval.toWord_zero, Prod.map]
  have result : out = fromWord
      (ZK60.B6b.TowerExec.dot (coefficients.val.map toWord) (values.val.map toWord)) := by
    rw [← model, ← view, SlotVerify.from_to]
  rw [result] at ran
  exact ran

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.dot_refines
