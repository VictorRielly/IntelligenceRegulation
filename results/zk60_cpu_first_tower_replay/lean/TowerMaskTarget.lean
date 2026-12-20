import TowerTermEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 890000

namespace TowerTerm

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (maskTargetAdd vadd)
open SlotIrEval (toWord fromWord toWord_fromWord slice_read next_index spec_success)

private def maskPair (scalar x : Fp2) : List Fp2 :=
  [scalar.mul x, scalar.mul (x.mul x)]

private theorem replace_word (s : Slice field.Fp2) (i : Usize) (v : field.Fp2) (inside : i.val < s.length) :
    Slice.update s i v = ok (s.set i v) ∧ (s.set i v).length = s.length := by
  obtain ⟨out, ran, replacement⟩ := spec_success (Slice.update_spec s i v inside)
  exact ⟨ran.trans (congrArg Result.ok replacement), by
    simp only [Slice.length, Slice.set_val_eq, List.length_set]⟩

private theorem set_adjacent_prefix {α : Type} (xs : List α) (i : Nat) (left right : α)
    (inside : i + 1 < xs.length) :
    (((xs.set i left).set (i + 1) right).take (i + 2)) = xs.take i ++ [left, right] := by
  let leftSet := xs.set i left
  let both := leftSet.set (i + 1) right
  have x : i < leftSet.length := by simpa [leftSet] using (Nat.lt_of_succ_lt inside)
  have y : i + 1 < both.length := by simpa [both, leftSet] using inside
  have prefixView : both.take (i + 1) = leftSet.take (i + 1) := List.take_set_of_le (Nat.le_refl _)
  have untouched : leftSet.take i = xs.take i := List.take_set_of_le (Nat.le_refl _)
  have atX : leftSet[i] = left := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem x]
    exact List.getElem?_set_self (Nat.lt_of_succ_lt inside)
  have atY : both[i + 1] = right := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem y]
    exact List.getElem?_set_self (by simpa [leftSet] using inside)
  change both.take (i + 1 + 1) = _
  rw [List.take_succ_eq_append_getElem y, prefixView, List.take_succ_eq_append_getElem x,
    untouched, atX, atY, List.append_assoc]
  rfl

/-- The two per-round mask increments are applied at (1+2i) and (2+2i). -/
private theorem add_mask_loop_refines (weights point : Slice field.Fp2) (scalar : field.Fp2)
    (size : weights.length = 1 + 2 * point.length) :
    ∀ rem i, i.val + rem = point.length →
      ∃ out, outgoing_weights.add_mask_target_loop weights point scalar i = ok out ∧
        out.length = weights.length ∧
        out.val.map toWord = (weights.val.take (1 + 2 * i.val)).map toWord ++
          vadd ((weights.val.drop (1 + 2 * i.val)).map toWord)
            (((point.val.drop i.val).map toWord).flatMap (maskPair (toWord scalar))) := by
  intro remaining
  induction remaining generalizing weights with
  | zero =>
    intro i count
    have stop : ¬ i < point.len := by change ¬ i.val < point.length; omega
    have all : weights.val.length ≤ 1 + 2 * i.val := by change weights.length ≤ _; omega
    have noneLeft : point.val.drop i.val = [] :=
      List.drop_eq_nil_of_le (by change point.length ≤ i.val; omega)
    refine ⟨weights, ?_, rfl, ?_⟩
    · unfold outgoing_weights.add_mask_target_loop
      rw [loop]
      simp [outgoing_weights.add_mask_target_loop.body, stop]
    · simp only [List.take_of_length_le all, List.drop_eq_nil_of_le all, List.map_nil, noneLeft,
        List.flatMap_nil, vadd, List.zipWith_nil_right, List.append_nil]
  | succ remaining ih =>
    intro i count
    have active : i.val < point.length := by omega
    have live : i < point.len := active
    have limit : weights.length ≤ Usize.max := weights.length_ineq
    let x := point.val[i.val]
    have readPoint : Slice.index_usize point i = ok x := slice_read point i active
    obtain ⟨twice, ranDouble, doubleValue⟩ := spec_success
      (Usize.mul_spec (x := 2#usize) (y := i) (by change 2 * i.val ≤ Usize.max; omega))
    change twice.val = 2 * i.val at doubleValue
    obtain ⟨linear, ranLinear, linValue⟩ := spec_success
      (Usize.add_spec (x := 1#usize) (y := twice) (by change 1 + twice.val ≤ Usize.max; omega))
    obtain ⟨quadratic, ranQuad, quadValue⟩ := spec_success
      (Usize.add_spec (x := 2#usize) (y := twice) (by change 2 + twice.val ≤ Usize.max; omega))
    change linear.val = 1 + twice.val at linValue
    change quadratic.val = 2 + twice.val at quadValue
    have nextLane : quadratic.val = linear.val + 1 := by omega
    have atLin : linear.val < weights.length := by omega
    have atQuad : quadratic.val < weights.length := by omega
    let low := weights.val[linear.val]
    let high := weights.val[quadratic.val]
    let lowNew := fromWord ((toWord low).add ((toWord scalar).mul (toWord x)))
    let highNew := fromWord ((toWord high).add ((toWord scalar).mul ((toWord x).mul (toWord x))))
    let lowSet := weights.set linear lowNew
    let both := lowSet.set quadratic highNew
    have getLow : Slice.index_usize weights linear = ok low := slice_read weights linear atLin
    obtain ⟨setLow, lowSize⟩ := replace_word weights linear lowNew atLin
    have atHigh : quadratic.val < lowSet.length := by
      change quadratic.val < (weights.set linear lowNew).length
      rwa [lowSize]
    have highSame : lowSet.val[quadratic.val] = high := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem atHigh, Slice.set_val_eq, List.getElem?_set_ne (by omega),
        List.getElem?_eq_getElem atQuad]
    have getHigh : Slice.index_usize lowSet quadratic = ok high := by
      simpa only [highSame] using slice_read lowSet quadratic atHigh
    obtain ⟨setHigh, highSize⟩ := replace_word lowSet quadratic highNew atHigh
    have bothSize : both.length = weights.length := highSize.trans lowSize
    obtain ⟨j, inc, jVal⟩ := next_index i point.length active point.length_ineq
    obtain ⟨out, latter, sizeOut, values⟩ :=
      ih both (bothSize.trans size) j (by omega)
    refine ⟨out, ?_, sizeOut.trans bothSize, ?_⟩
    · have body : outgoing_weights.add_mask_target_loop.body point scalar weights i = ok (cont (both, j)) := by
        simp [outgoing_weights.add_mask_target_loop.body, live, readPoint, ranDouble, ranLinear, ranQuad,
          getLow, getHigh, SlotIrEval.mul_run, SlotIrEval.add_run, toWord_fromWord, setLow, setHigh,
          lowNew, highNew, lowSet, both, inc]
      unfold outgoing_weights.add_mask_target_loop
      rw [loop]
      simp only [body, bind_ok]
      exact latter
    · have cuts : 1 + 2 * j.val = linear.val + 2 := by omega
      have oldCut : 1 + 2 * i.val = linear.val := by omega
      have lowView : lowSet.val = weights.val.set linear.val lowNew := Slice.set_val_eq _ _ _
      have bothView : both.val = (weights.val.set linear.val lowNew).set (linear.val + 1) highNew := by
        rw [show both.val = lowSet.val.set quadratic.val highNew from Slice.set_val_eq _ _ _, lowView, nextLane]
      have prefixView : both.val.take (linear.val + 2) = weights.val.take linear.val ++ [lowNew, highNew] := by
        rw [bothView, set_adjacent_prefix]
        change linear.val + 1 < weights.length
        rwa [← nextLane]
      have dropView : both.val.drop (linear.val + 2) = weights.val.drop (linear.val + 2) := by
        rw [bothView, List.drop_set_of_lt (by omega : linear.val + 1 < linear.val + 2),
          List.drop_set_of_lt (by omega : linear.val < linear.val + 2)]
      have oldDrop : weights.val.drop linear.val = low :: high :: weights.val.drop (linear.val + 2) := by
        rw [List.drop_eq_getElem_cons atLin]
        have adjacent : linear.val + 1 < weights.val.length := by
          change linear.val + 1 < weights.length
          rwa [← nextLane]
        have adjacentWord : weights.val[linear.val + 1] = high := by
          simp only [high, nextLane]
        rw [List.drop_eq_getElem_cons adjacent, adjacentWord]
      have pointDrop : point.val.drop i.val = x :: point.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons active
      rw [values, cuts, oldCut, prefixView, dropView, oldDrop, jVal, pointDrop]
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_cons, maskPair, vadd, List.cons_append,
        List.nil_append, List.zipWith_cons_cons, lowNew, highNew, toWord_fromWord, List.append_assoc]

/-- The outgoing mask slice is the pointwise sum with the verifier's canonical target vector. -/
theorem add_mask_target_refines (weights point : Slice field.Fp2) (scalar : field.Fp2)
    (size : weights.length = 1 + 2 * point.length) :
    ∃ out, outgoing_weights.add_mask_target weights point scalar = ok out ∧ out.length = weights.length ∧
      out.val.map toWord = vadd (weights.val.map toWord) (maskTargetAdd (point.val.map toWord) (toWord scalar)) := by
  have first : (0#usize).val < weights.length := by change 0 < weights.length; omega
  let original := weights.val[(0#usize).val]
  let updated := fromWord ((toWord original).add (toWord scalar))
  let start := weights.set 0#usize updated
  have read := slice_read weights 0#usize first
  obtain ⟨wrote, startSize⟩ := replace_word weights 0#usize updated first
  obtain ⟨out, tail, endSize, values⟩ := add_mask_loop_refines start point scalar (startSize.trans size)
    point.length 0#usize (by simp)
  refine ⟨out, ?_, endSize.trans startSize, ?_⟩
  · simp only [outgoing_weights.add_mask_target, read, SlotIrEval.add_run, bind_ok]
    change (do
      let s ← Slice.update weights 0#usize updated
      outgoing_weights.add_mask_target_loop s point scalar 0#usize) = _
    simp only [wrote, bind_tc_ok, ← show start = weights.set 0#usize updated from rfl, tail]
  · have prefixView : start.val.take 1 = [updated] := by
      have active : (0#usize).val < start.val.length := by
        change 0 < (weights.set 0#usize updated).length
        rw [startSize]
        omega
      have atFirst : start.val[(0#usize).val] = updated := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem active, Slice.set_val_eq, List.getElem?_set_self first]
      rw [← show (0#usize).val + 1 = 1 from rfl, List.take_succ_eq_append_getElem active, atFirst]
      rfl
    have dropView : start.val.drop 1 = weights.val.drop 1 := by
      rw [show start.val = weights.val.set (0#usize).val updated from Slice.set_val_eq _ _ _,
        List.drop_set_of_lt (by decide : (0#usize).val < 1)]
    have head : weights.val = original :: weights.val.drop 1 := by
      change weights.val = weights.val[0] :: weights.val.drop 1
      simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.zero_add] using
        List.drop_eq_getElem_cons first
    have startCut : 1 + 2 * (0#usize).val = 1 := by scalar_tac
    rw [values, startCut, prefixView, dropView]
    conv_rhs => rw [head]
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, updated, toWord_fromWord, vadd, maskTargetAdd, List.zipWith_cons_cons]
    rfl

#print axioms add_mask_target_refines

end TowerTerm
