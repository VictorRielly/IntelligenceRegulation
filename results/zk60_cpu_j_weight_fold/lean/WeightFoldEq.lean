import WeightFoldModel
import WeightFoldField
import SlotAccModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result ControlFlow slot_weight_fold
open ZK60.Exec (Fp2 eqTableMsb)
open SlotIrEval (next_index slice_read spec_success)
open SlotVerify.Accumulate (vec_read)
open alloc.vec (Vec)

private theorem split_eq_runs (table : Vec field.Fp2) (r complement : field.Fp2)
    (low high : Vec field.Fp2) (index : Usize) (remaining : Nat)
    (left : index.val + remaining = table.val.length)
    (lowSize : low.val.length = index.val) (highSize : high.val.length = index.val) :
    ∃ lower upper, weight_fold.eq_weights_msb_loop0_loop0 table r complement low high index = ok (lower, upper) ∧
      lower.val.map toWord = low.val.map toWord ++
        (table.val.drop index.val).map (fun value => (toWord value).mul (toWord complement)) ∧
      upper.val.map toWord = high.val.map toWord ++
        (table.val.drop index.val).map (fun value => (toWord value).mul (toWord r)) := by
  induction remaining generalizing low high index with
  | zero =>
    have stopped : ¬ index < alloc.vec.Vec.len table := by
      change ¬ index.val < (alloc.vec.Vec.len table).val
      simp at left ⊢
      omega
    have atEnd : index.val = table.val.length := by omega
    refine ⟨low, high, ?_, by simp [atEnd], by simp [atEnd]⟩
    rw [weight_fold.eq_weights_msb_loop0_loop0, loop]
    simp [weight_fold.eq_weights_msb_loop0_loop0.body, stopped]
  | succ remaining ih =>
    have inside : index.val < table.val.length := by omega
    have more : index < alloc.vec.Vec.len table := by
      change index.val < (alloc.vec.Vec.len table).val
      simpa using inside
    have limit := table.property
    obtain ⟨next, moved, nextVal⟩ := next_index index table.val.length inside limit
    let value := table.val[index.val]
    have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp2) table index = ok value :=
      vec_read table index inside
    let lowWord := fromWord ((toWord value).mul (toWord complement))
    let highWord := fromWord ((toWord value).mul (toWord r))
    obtain ⟨low', pushLow, lowValues⟩ := spec_success (alloc.vec.Vec.push_spec low lowWord (by omega))
    obtain ⟨high', pushHigh, highValues⟩ := spec_success (alloc.vec.Vec.push_spec high highWord (by omega))
    have lSize : low'.val.length = next.val := by simp [lowValues, lowSize, nextVal]
    have hSize : high'.val.length = next.val := by simp [highValues, highSize, nextVal]
    obtain ⟨lower, upper, ran, lowerView, upperView⟩ := ih low' high' next (by omega) lSize hSize
    have tails : table.val.drop index.val = value :: table.val.drop next.val := by
      rw [nextVal, List.drop_eq_getElem_cons inside]
      rfl
    have step : weight_fold.eq_weights_msb_loop0_loop0.body table r complement low high index =
        ok (cont (low', high', next)) := by
      have lowProduct : field.Fp2.mul value complement = ok lowWord := mul_run _ _
      have highProduct : field.Fp2.mul value r = ok highWord := mul_run _ _
      simp only [weight_fold.eq_weights_msb_loop0_loop0.body, more, ↓reduceIte, get, bind_ok,
        lowProduct, highProduct, pushLow, pushHigh, moved]
    refine ⟨lower, upper, ?_, ?_, ?_⟩
    · rw [weight_fold.eq_weights_msb_loop0_loop0, loop]
      simpa only [step, bind_ok, weight_fold.eq_weights_msb_loop0_loop0] using ran
    · simp [lowerView, lowValues, lowWord, tails, List.append_assoc]
    · simp [upperView, highValues, highWord, tails, List.append_assoc]

private theorem append_eq_runs (low high : Vec field.Fp2)
    (room : low.val.length + high.val.length ≤ Usize.max) :
    ∃ combined, alloc.vec.Vec.extend_from_slice field.Fp2.Insts.CoreCloneClone low high.deref =
      ok combined ∧ combined.val = low.val ++ high.val := by
  have derefVal : high.deref.val = high.val := by simp [alloc.vec.Vec.deref]
  have clones : ∀ word ∈ high.deref.val, field.Fp2.Insts.CoreCloneClone.clone word = ok word := by
    intro word _
    rfl
  obtain ⟨copy, ran, copied, _⟩ := spec_success (List.clone_spec clones)
  let combined := alloc.vec.Vec.from (low.val ++ high.val) (by simpa only [List.length_append] using room)
  have fits : low.length + high.deref.length ≤ Usize.max := by
    simpa only [alloc.vec.Vec.length, Slice.length, derefVal] using room
  refine ⟨combined, ?_, by simp [combined]⟩
  simp only [alloc.vec.Vec.extend_from_slice, fits, ↓reduceDIte, ran, bind_tc_ok]
  apply congrArg ok
  apply alloc.vec.Vec.ext
  simp [combined, copied, derefVal]

private theorem eq_outer_runs (point : Slice field.Fp2) (table : Vec field.Fp2)
    (left : Usize) (remaining : Nat) (count : left.val = remaining)
    (inPoint : remaining ≤ point.val.length) (room : table.val.length * 2 ^ remaining ≤ Usize.max) :
    ∃ final, weight_fold.eq_weights_msb_loop0 point table left = ok final ∧
      final.val.map toWord = (((point.val.take remaining).map toWord).reverse).foldl growEq
        (table.val.map toWord) := by
  induction remaining generalizing table left with
  | zero =>
    have empty : left = 0#usize := by
      apply UScalar.eq_of_val_eq
      simpa using count
    subst left
    refine ⟨table, ?_, by simp⟩
    rw [weight_fold.eq_weights_msb_loop0, loop]
    simp [weight_fold.eq_weights_msb_loop0.body]
  | succ remaining ih =>
    have one : ↑(1#usize) ≤ left.val := by change 1 ≤ left.val; omega
    obtain ⟨next, decremented, nextVal⟩ := spec_success
      (UScalar.sub_spec (x := left) (y := 1#usize) one)
    have reduced : next.val = remaining := by simp at nextVal; omega
    have nextFits : next.val < point.val.length := by omega
    let r := point.val[next.val]
    have read := slice_read point next nextFits
    let complement := fromWord ((toWord field.Fp2.ONE).sub (toWord r))
    have subtracted : field.Fp2.sub field.Fp2.ONE r = ok complement := sub_run _ _
    have capacity : 2 * table.val.length ≤ Usize.max := by
      have growth : 2 ≤ 2 ^ (remaining + 1) := by
        rw [Nat.pow_succ]
        have positive : 0 < (2 : Nat) ^ remaining := by positivity
        omega
      have bound := Nat.mul_le_mul_left table.val.length growth
      rw [Nat.mul_comm 2]
      exact bound.trans room
    obtain ⟨double, doubled, doubleVal⟩ := spec_success (UScalar.mul_spec
      (x := 2#usize) (y := alloc.vec.Vec.len table) (by
        have two : (2#usize).val = 2 := by scalar_tac
        rw [alloc.vec.Vec.len_val, two, UScalar.max_USize_eq]
        simpa only [alloc.vec.Vec.length] using capacity))
    let low := alloc.vec.Vec.with_capacity field.Fp2 double
    let high := alloc.vec.Vec.with_capacity field.Fp2 (alloc.vec.Vec.len table)
    obtain ⟨lower, upper, splitRun, lowerView, upperView⟩ := split_eq_runs table r complement low high 0#usize
      table.val.length (by simp) (by simp [low, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      (by simp [high, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    have lSize : lower.val.length = table.val.length := by
      simpa [low, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using congrArg List.length lowerView
    have hSize : upper.val.length = table.val.length := by
      simpa [high, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using congrArg List.length upperView
    have totalFits : lower.val.length + upper.val.length ≤ Usize.max := by omega
    obtain ⟨grown, appended, words⟩ := append_eq_runs lower upper totalFits
    have doubleSize : grown.val.length = 2 * table.val.length := by
      rw [words, List.length_append, lSize, hSize, Nat.two_mul]
    have fits : grown.val.length * 2 ^ remaining ≤ Usize.max := by
      calc
        grown.val.length * 2 ^ remaining = table.val.length * 2 ^ (remaining + 1) := by
          rw [doubleSize, Nat.pow_succ]
          ring
        _ ≤ Usize.max := room
    obtain ⟨out, ran, modeled⟩ := ih grown next reduced (by omega) fits
    have more : left ≠ 0#usize := by
      intro equal
      simp [equal] at count
    have step : weight_fold.eq_weights_msb_loop0.body point table left = ok (cont (grown, next)) := by
      have nonzero : (left != 0#usize) = true := bne_iff_ne.mpr more
      simp only [weight_fold.eq_weights_msb_loop0.body, nonzero, ↓reduceIte, decremented, read,
        subtracted, doubled, splitRun, bind_ok, r, low, high]
      change (do
        let combined ← alloc.vec.Vec.extend_from_slice field.Fp2.Insts.CoreCloneClone lower upper.deref
        ok (cont (combined, next))) = _
      simp only [appended, bind_tc_ok]
    have exactGrown : grown.val.map toWord = growEq (table.val.map toWord) (toWord r) := by
      simp [words, growEq, lowerView, upperView, low, high, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new,
        complement, List.map_map, Function.comp_def]
    have prefixViews : ((List.take (remaining + 1) point.val).map toWord).reverse =
        toWord r :: ((List.take remaining point.val).map toWord).reverse := by
      rw [List.take_succ_eq_append_getElem (l := point.val) (i := remaining) (by omega)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, r, reduced]
    refine ⟨out, ?_, ?_⟩
    · rw [weight_fold.eq_weights_msb_loop0, loop]
      simpa only [step, bind_ok, weight_fold.eq_weights_msb_loop0] using ran
    · rw [modeled, exactGrown, prefixViews, List.foldl_cons]

theorem eq_weights_msb_runs (point : Slice field.Fp2) (room : 2 ^ point.val.length ≤ Usize.max) :
    ∃ table, weight_fold.eq_weights_msb point = ok table ∧ table.val.map toWord =
      eqTableMsb (point.val.map toWord) := by
  let empty := alloc.vec.Vec.new field.Fp2
  have pushRoom : empty.val.length < Usize.max := by simp [empty, alloc.vec.Vec.new]; scalar_tac
  obtain ⟨initial, pushed, view⟩ := spec_success (alloc.vec.Vec.push_spec empty field.Fp2.ONE pushRoom)
  have initialVal : initial.val = [field.Fp2.ONE] := by simp [view, empty, alloc.vec.Vec.new]
  obtain ⟨table, ran, modeled⟩ := eq_outer_runs point initial (Slice.len point) point.val.length
    (Slice.len_val point) (Nat.le_refl _) (by simpa [initialVal] using room)
  refine ⟨table, ?_, ?_⟩
  · simp only [weight_fold.eq_weights_msb, pushed, bind_ok, ran, empty]
  · rw [modeled]
    simpa [initialVal] using grow_reverse_eqTableMsb (point.val.map toWord)

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.eq_weights_msb_runs
