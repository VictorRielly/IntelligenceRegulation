import WeightFoldSigned
import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result ControlFlow slot_weight_fold
open ZK60.Exec (Fp2 wfRowsCol wfBound wf_partial_bound wf_term_bound wfDefStep wfDeferredOut wfDefSums)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (next_index slice_read spec_success)

private theorem term_and_sum (total value : I128) (raw : U64)
    (valueBound : -128 ≤ value.val ∧ value.val ≤ 128)
    (sumBound : IScalar.min .I128 ≤ total.val + (raw.val : Int) * value.val ∧
      total.val + (raw.val : Int) * value.val ≤ IScalar.max .I128) :
    ∃ widened product sum,
      lift (UScalar.hcast .I128 raw) = ok widened ∧ widened * value = ok product ∧
      total + product = ok sum ∧ sum.val = total.val + (raw.val : Int) * value.val := by
  obtain ⟨widened, widenedRun, wide⟩ :=
    spec_success (UScalar.hcast_inBounds_spec .I128 raw (by scalar_tac))
  have wordRange := wf_term_bound (toExecFp raw).v value.val valueBound
  rw [raw_word] at wordRange
  have productRange : IScalar.min .I128 ≤ widened.val * value.val ∧
      widened.val * value.val ≤ IScalar.max .I128 := by
    rw [wide, IScalar.min, IScalar.max]
    change -2 ^ 127 ≤ (raw.val : Int) * value.val ∧
      (raw.val : Int) * value.val ≤ 2 ^ 127 - 1
    omega
  obtain ⟨product, multiplied, productView⟩ :=
    spec_success (IScalar.mul_spec productRange.1 productRange.2)
  have exactProduct : product.val = (raw.val : Int) * value.val := productView.trans (by rw [wide])
  obtain ⟨sum, added, sumView⟩ := spec_success (IScalar.add_spec
    (x := total) (y := product) (by simpa only [exactProduct] using sumBound.1)
    (by simpa only [exactProduct] using sumBound.2))
  exact ⟨widened, product, sum, widenedRun, multiplied, added, sumView.trans (by rw [exactProduct])⟩

private theorem def_step_int (state : Int × Int) (item : Int × Fp2) :
    wfDefStep state item = (state.1 + (item.2.c0.v.toNat : Int) * item.1,
      state.2 + (item.2.c1.v.toNat : Int) * item.1) := by
  by_cases zero : item.1 = 0 <;> simp [wfDefStep, zero]

private theorem column_loop_runs (matrix : Slice I8) (cols : Usize) (weights : Slice field.Fp2)
    (column : Usize) (within : column.val < cols.val)
    (shape : matrix.val.length = weights.val.length * cols.val) (bounded : weights.val.length ≤ wfBound) :
    ∃ totals, weight_fold.fold_column_loop matrix cols weights column 0#i128 0#i128 0#usize =
      ok totals ∧
      (totals.1.val, totals.2.val) =
        wfDefSums (wfRowsCol (matrix.val.map IScalar.val) cols.val weights.val.length
          (weights.val.map toWord) column.val) := by
  let items := wfRowsCol (matrix.val.map IScalar.val) cols.val weights.val.length
    (weights.val.map toWord) column.val
  have length : items.length = weights.val.length := by simp [items, wfRowsCol]
  have addrFits (row : Nat) (old : row < weights.val.length) :
      row * cols.val + column.val < matrix.val.length := by
    have area := Nat.mul_le_mul_right cols.val (show row + 1 ≤ weights.val.length by omega)
    rw [Nat.succ_mul] at area
    rw [shape]
    omega
  have readItem (row : Nat) (old : row < weights.val.length) (inItems : row < items.length) :
      items[row] = ((matrix.val[row * cols.val + column.val]'(addrFits row old)).val,
        toWord weights.val[row]) := by
    simp [items, wfRowsCol, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (addrFits row old), List.getElem?_eq_getElem old]
  have values (item : Int × Fp2) (member : item ∈ items) : -128 ≤ item.1 ∧ item.1 ≤ 128 := by
    obtain ⟨row, present, rfl⟩ := List.getElem_of_mem member
    rw [readItem row (by simpa only [length] using present) present]
    scalar_tac
  have go (remaining : Nat) (row : Usize) (first second : I128)
      (measure : row.val + remaining = weights.val.length)
      (inv : (first.val, second.val) = wfDefSums (items.take row.val)) :
      ∃ totals, weight_fold.fold_column_loop matrix cols weights column first second row = ok totals ∧
        (totals.1.val, totals.2.val) = wfDefSums items := by
    induction remaining generalizing row first second with
    | zero =>
      have atEnd : row.val = weights.val.length := by omega
      have stopped : ¬ row < Slice.len weights := by
        change ¬ row.val < (Slice.len weights).val
        simp [atEnd]
      refine ⟨(first, second), ?_, ?_⟩
      · rw [weight_fold.fold_column_loop, loop]
        simp only [weight_fold.fold_column_loop.body, stopped, ite_false, bind_ok]
      · have finished : row.val = items.length := by omega
        simpa only [finished, List.take_length] using inv
    | succ remaining ih =>
      have old : row.val < weights.val.length := by omega
      have active : row < Slice.len weights := by
        change row.val < (Slice.len weights).val
        simpa only [Slice.len_val] using old
      have inItems : row.val < items.length := by omega
      have atMatrix := addrFits row.val old
      have limit := matrix.length_ineq
      obtain ⟨prod, product, prodVal⟩ := spec_success (UScalar.mul_spec
        (x := row) (y := cols) (by rw [UScalar.max_USize_eq]; omega))
      obtain ⟨address, added, addressVal⟩ := spec_success (UScalar.add_spec
        (x := prod) (y := column) (by rw [prodVal, UScalar.max_USize_eq]; omega))
      have addr : address.val = row.val * cols.val + column.val := addressVal.trans (by rw [prodVal])
      let entry := matrix.val[row.val * cols.val + column.val]
      let weight := weights.val[row.val]
      have takeValue : Slice.index_usize matrix address = ok entry := by
        simpa only [addr, entry] using slice_read matrix address (by simpa only [addr] using atMatrix)
      have takeWeight : Slice.index_usize weights row = ok weight := slice_read weights row old
      obtain ⟨value, valueRun, valueView⟩ := spec_success (IScalar.cast_inBounds_spec .I128 entry (by scalar_tac))
      have item : items[row.val] = (value.val, toWord weight) := by
        rw [readItem row.val old inItems, valueView]
        rfl
      have nextView : wfDefSums (items.take (row.val + 1)) =
          (first.val + (weight.c0.val : Int) * value.val, second.val + (weight.c1.val : Int) * value.val) := by
        rw [List.take_succ_eq_append_getElem inItems, wfDefSums, List.foldl_append, List.foldl_cons, List.foldl_nil,
          item, def_step_int]
        have model := inv
        rw [wfDefSums] at model
        rw [← model]
        simp
      have pairBound := wf_partial_bound items values (by simpa only [length] using bounded) (row.val + 1)
      change (-2 ^ 127 ≤ (wfDefSums (items.take (row.val + 1))).1 ∧
          (wfDefSums (items.take (row.val + 1))).1 < 2 ^ 127) ∧
        (-2 ^ 127 ≤ (wfDefSums (items.take (row.val + 1))).2 ∧
          (wfDefSums (items.take (row.val + 1))).2 < 2 ^ 127) at pairBound
      rw [nextView] at pairBound
      have valueRange : -128 ≤ value.val ∧ value.val ≤ 128 := by rw [valueView]; scalar_tac
      obtain ⟨wideFirst, firstTerm, first', firstCast, firstMul, firstAdd, firstView⟩ :=
        term_and_sum first value weight.c0 valueRange
          ⟨by rw [IScalar.min]; exact pairBound.1.1, by rw [IScalar.max]; change _ ≤ 2 ^ 127 - 1; omega⟩
      obtain ⟨wideSecond, secondTerm, second', secondCast, secondMul, secondAdd, secondView⟩ :=
        term_and_sum second value weight.c1 valueRange
          ⟨by rw [IScalar.min]; exact pairBound.2.1, by rw [IScalar.max]; change _ ≤ 2 ^ 127 - 1; omega⟩
      obtain ⟨next, increment, moved⟩ := next_index row weights.val.length old weights.length_ineq
      have nextInv : (first'.val, second'.val) = wfDefSums (items.take next.val) := by
        rw [moved, nextView, firstView, secondView]
      obtain ⟨out, ran, view⟩ := ih next first' second' (by omega) nextInv
      have step : weight_fold.fold_column_loop.body matrix cols weights column first second row =
          ok (cont (first', second', next)) := by
        simp only [weight_fold.fold_column_loop.body, active, ↓reduceIte, product, added, takeValue, valueRun,
          takeWeight, firstCast, firstMul, firstAdd, secondCast, secondMul, secondAdd, increment, bind_ok]
      refine ⟨out, ?_, view⟩
      rw [weight_fold.fold_column_loop, loop]
      simpa only [step, bind_ok, weight_fold.fold_column_loop] using ran
  exact go weights.val.length 0#usize 0#i128 0#i128 (by simp) (by simp [wfDefSums])

theorem fold_column_runs (matrix : Slice I8) (cols : Usize) (weights : Slice field.Fp2)
    (column : Usize) (within : column.val < cols.val)
    (shape : matrix.val.length = weights.val.length * cols.val) (bounded : weights.val.length ≤ wfBound) :
    weight_fold.fold_column matrix cols weights column =
      ok (fromWord (wfDeferredOut (wfRowsCol (matrix.val.map IScalar.val) cols.val weights.val.length
        (weights.val.map toWord) column.val))) := by
  obtain ⟨⟨first, second⟩, ran, totals⟩ := column_loop_runs matrix cols weights column within shape bounded
  have firstView : first.val = _ := congrArg Prod.fst totals
  have secondView : second.val = _ := congrArg Prod.snd totals
  simp [weight_fold.fold_column, ran, bind_ok, reduce_signed_runs, field.Fp2.new,
    fromWord, wfDeferredOut, firstView, secondView]

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.fold_column_runs
