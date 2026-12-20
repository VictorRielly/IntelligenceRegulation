import SlotVerifyField

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord)

private theorem word_unequal (a b : field.Fp2) :
    core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 a b = ok (decide (toWord a ≠ toWord b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, SlotVerify.eq_run]

private theorem point_match_loop (point tail : Slice field.Fp2) (start : Usize)
    (lengthMatch : start.val + tail.val.length = point.val.length) :
    ∀ remaining (i : Usize), i.val + remaining = tail.val.length →
      source_prepare.point_has_tail_loop point start tail i =
        ok (decide ((tail.val.drop i.val).map toWord = (point.val.drop (start.val + i.val)).map toWord)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i doneAt
    have inactive : ¬ i < tail.len := by
      change ¬ i.val < tail.val.length
      omega
    have tailEnd : i.val = tail.val.length := by omega
    have pointEnd : start.val + i.val = point.val.length := by omega
    have ran : source_prepare.point_has_tail_loop.body point start tail i = ok (done true) := by
      simp [source_prepare.point_has_tail_loop.body, inactive]
    unfold source_prepare.point_has_tail_loop
    rw [loop, ran, bind_ok]
    rw [pointEnd, tailEnd]
    simp
  | succ remaining ih =>
    intro i count
    have live : i.val < tail.val.length := by omega
    have active : i < tail.len := live
    have fit : start.val + i.val < point.val.length := by omega
    have representable : start.val + i.val ≤ Usize.max := Nat.le_trans (Nat.le_of_lt fit) point.property
    obtain ⟨atPoint, addRun, value⟩ := SlotIrEval.spec_success (Usize.add_spec (x := start) (y := i) representable)
    have inPoint : atPoint.val < point.val.length := by rwa [value]
    let a := point.val[start.val + i.val]
    let b := tail.val[i.val]
    have readPoint : Slice.index_usize point atPoint = ok a := by
      simpa only [a, value] using SlotIrEval.slice_read point atPoint inPoint
    have readTail : Slice.index_usize tail i = ok b := SlotIrEval.slice_read tail i live
    have fromPoint : point.val.drop (start.val + i.val) = a :: point.val.drop (start.val + i.val + 1) :=
      List.drop_eq_getElem_cons fit
    have fromTail : tail.val.drop i.val = b :: tail.val.drop (i.val + 1) := List.drop_eq_getElem_cons live
    by_cases same : toWord a = toWord b
    · obtain ⟨next, increment, ordinal⟩ := SlotIrEval.next_index i tail.val.length live tail.property
      have step : source_prepare.point_has_tail_loop.body point start tail i = ok (cont next) := by
        simp [source_prepare.point_has_tail_loop.body, active, addRun, readPoint, readTail, word_unequal, same, increment]
      have rest := ih next (by omega)
      unfold source_prepare.point_has_tail_loop
      rw [loop, step, bind_ok, fromTail, fromPoint]
      simpa only [source_prepare.point_has_tail_loop, ordinal, Nat.add_assoc, List.map_cons, same,
        List.cons.injEq, true_and] using rest
    · have step : source_prepare.point_has_tail_loop.body point start tail i = ok (done false) := by
        simp [source_prepare.point_has_tail_loop.body, active, addRun, readPoint, readTail, word_unequal, same]
      unfold source_prepare.point_has_tail_loop
      rw [loop, step, bind_ok, fromTail, fromPoint]
      simp [Ne.symm same]

/-- The Rust tail check compares exactly the points in the model's suffix. -/
theorem native_point_has_tail (point tail : Slice field.Fp2) (start : Usize) (startFits : start.val ≤ point.val.length) :
    source_prepare.point_has_tail point start tail =
      ok (decide (tail.val.map toWord = (point.val.map toWord).drop start.val)) := by
  have under : start.val ≤ point.len.val := startFits
  obtain ⟨length, subtraction, lengthValue, _⟩ := SlotIrEval.spec_success
    (Usize.sub_spec (x := point.len) (y := start) under)
  have expected : length.val = point.val.length - start.val := lengthValue
  by_cases matching : tail.len = length
  · have lengthMatch : start.val + tail.val.length = point.val.length := by
      have eq : tail.val.length = length.val := congrArg UScalar.val matching
      omega
    have ran := point_match_loop point tail start lengthMatch tail.val.length 0#usize (by simp)
    simp only [show (0#usize).val = 0 from rfl, Nat.add_zero, List.drop_zero, List.map_drop] at ran
    simp [source_prepare.point_has_tail, subtraction, matching, ran]
  · have different : tail.val.map toWord ≠ (point.val.map toWord).drop start.val := by
      intro eq
      have lengths := congrArg List.length eq
      simp only [List.length_map, List.length_drop] at lengths
      apply matching
      apply UScalar.eq_of_val_eq
      exact lengths.trans expected.symm
    have diffLen : tail.val.length ≠ length.val := fun eq => matching (UScalar.eq_of_val_eq eq)
    simp [source_prepare.point_has_tail, subtraction, diffLen, different]

end ClaimSource

#print axioms ClaimSource.native_point_has_tail
