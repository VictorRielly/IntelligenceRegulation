import MaskColumnWords

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord fromWord spec_success slice_read)
open private word_loop from SlotIrEvalBridge

theorem product_acc23_refines (column : Slice field.Fp) (weights : Slice field.Fp2)
    (size : column.val.length = 50) (enough : 23 ≤ weights.val.length) :
    mask_columns.product_acc23 column weights = ok (fromWord
      (ZK60.Exec.mProdAcc 23 (column.val.map toExecFp) (weights.val.map toWord))) := by
  let xs := List.range 23
  let step := fun (acc : ZK60.Exec.Fp2) (j : Nat) =>
    acc.add ((ZK60.Exec.fp2Of (column.val.map toExecFp) (2*j) (2*j+1)).mul
      ((weights.val.map toWord).getD j ZK60.Exec.Fp2.zero))
  let body := fun state : field.Fp2 × Usize => mask_columns.product_acc23_loop.body column weights state.1 state.2
  have limit : xs.length ≤ Usize.max := by simp only [xs, List.length_range]; scalar_tac
  have doneAt (acc : field.Fp2) (j : Usize) (ending : j.val = xs.length) :
      body (acc, j) = ok (done acc) := by
    have stop : ¬ j < 23#usize := by
      change ¬ j.val < 23
      have h : j.val = 23 := by simpa only [xs, List.length_range] using ending
      omega
    simp only [body, mask_columns.product_acc23_loop.body, stop, ↓reduceIte]
  have stepAt (acc : field.Fp2) (j : Usize) (within : j.val < xs.length) (next : Usize)
      (inc : j + 1#usize = ok next) : body (acc, j) =
      ok (cont (fromWord (step (toWord acc) xs[j.val]), next)) := by
    have index : j.val < 23 := by simpa only [xs, List.length_range] using within
    have more : j < 23#usize := index
    obtain ⟨lo, mulRun, loVal⟩ := spec_success
      (Usize.mul_spec (x := 2#usize) (y := j) (by change 2*j.val ≤ Usize.max; scalar_tac))
    change lo.val = 2*j.val at loVal
    obtain ⟨hi, addRun, hiVal⟩ := spec_success
      (Usize.add_spec (x := lo) (y := 1#usize) (by change lo.val + 1 ≤ Usize.max; scalar_tac))
    change hi.val = lo.val + 1 at hiVal
    have loInside : lo.val < column.val.length := by omega
    have hiInside : hi.val < column.val.length := by omega
    have weightInside : j.val < weights.val.length := by omega
    simp only [body, mask_columns.product_acc23_loop.body, more, ↓reduceIte,
      mulRun, bind_ok, slice_read column lo loInside, addRun,
      slice_read column hi hiInside, slice_read weights j weightInside,
      SlotIrEval.mul_run, SlotIrEval.add_run, SlotIrEval.toWord_fromWord, inc]
    rw [pair_view column lo.val hi.val loInside hiInside]
    simp only [step, xs, List.getElem_range, hiVal, loVal,
      map_getD_at toWord weights.val ZK60.Exec.Fp2.zero j.val weightInside]
  have h46 : (46#usize).val < column.val.length := by rw [size]; decide
  have h47 : (47#usize).val < column.val.length := by rw [size]; decide
  let initial : field.Fp2 := ⟨column.val[(46#usize).val], column.val[(47#usize).val]⟩
  have initialView : toWord initial = ZK60.Exec.fp2Of (column.val.map toExecFp) 46 47 :=
    pair_view column (46#usize).val (47#usize).val h46 h47
  obtain ⟨out, ran, view⟩ := word_loop xs limit step body doneAt stepAt initial
  have model : xs.foldl step (toWord initial) =
      ZK60.Exec.mProdAcc 23 (column.val.map toExecFp) (weights.val.map toWord) := by
    rw [initialView]
    rfl
  have result : out = fromWord (ZK60.Exec.mProdAcc 23 (column.val.map toExecFp) (weights.val.map toWord)) := by
    rw [← model, ← view, SlotVerify.from_to]
  rw [result] at ran
  rw [mask_columns.product_acc23, slice_read column 46#usize h46, bind_ok,
    slice_read column 47#usize h47, bind_ok]
  exact ran

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.product_acc23_refines
