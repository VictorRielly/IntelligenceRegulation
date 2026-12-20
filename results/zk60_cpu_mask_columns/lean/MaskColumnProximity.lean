import MaskColumnWords

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord fromWord next_index slice_read)
open private word_loop from SlotIrEvalBridge

theorem dot_from_refines (values : Slice field.Fp2) (weights : Slice field.Fp) (initial : field.Fp2) :
    mask_direct.dot_b_loop values weights initial 0#usize = ok (fromWord
      (((values.val.map toWord).zip (weights.val.map toExecFp)).foldl
        (fun acc p => acc.add (p.1.mulBase p.2)) (toWord initial))) := by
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
  obtain ⟨out, ran, view⟩ := word_loop xs limit step body doneAt stepAt initial
  have result : out = fromWord (xs.foldl step (toWord initial)) := by
    rw [← view, SlotVerify.from_to]
  rw [result] at ran
  change mask_direct.dot_b_loop values weights initial 0#usize = _ at ran
  simpa only [List.zip_map, List.foldl_map, Prod.map, xs, step] using ran

theorem proximity_loop_same (column : Slice field.Fp) (scalars : Slice field.Fp2)
    (acc : field.Fp2) (i : Usize) :
    mask_columns.proximity_acc23_loop column scalars acc i = mask_direct.dot_b_loop scalars column acc i := by
  simp only [mask_columns.proximity_acc23_loop, mask_direct.dot_b_loop,
    mask_columns.proximity_acc23_loop.body, mask_direct.dot_b_loop.body]

theorem proximity_acc23_refines (column : Slice field.Fp) (scalars : Slice field.Fp2)
    (size : column.val.length = 50) :
    mask_columns.proximity_acc23 column scalars = ok (fromWord
      (ZK60.Exec.mProxAcc 23 (column.val.map toExecFp) (scalars.val.map toWord))) := by
  have h48 : (48#usize).val < column.val.length := by rw [size]; decide
  have h49 : (49#usize).val < column.val.length := by rw [size]; decide
  rw [mask_columns.proximity_acc23, slice_read column 48#usize h48, bind_ok,
    slice_read column 49#usize h49, bind_ok, proximity_loop_same, dot_from_refines,
    pair_view column (48#usize).val (49#usize).val h48 h49]
  rfl

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.dot_from_refines
#print axioms SlotVerify.MaskColumns.proximity_loop_same
#print axioms SlotVerify.MaskColumns.proximity_acc23_refines
