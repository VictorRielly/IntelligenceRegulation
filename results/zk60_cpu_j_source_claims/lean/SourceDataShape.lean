import SourcePointMatch

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord)

def modelDataShape (main part : accumulator.Part) : Bool :=
  decide (part.log_size.val = main.log_size.val ∧ part.point.val.map toWord = main.point.val.map toWord)

private theorem compare_shape (main part : accumulator.Part) :
    (if part.log_size = main.log_size then
      source_prepare.point_has_tail (alloc.vec.Vec.deref main.point) 0#usize (alloc.vec.Vec.deref part.point)
    else ok false) = ok (modelDataShape main part) := by
  by_cases sameLog : part.log_size.val = main.log_size.val
  · have same : part.log_size = main.log_size := UScalar.eq_of_val_eq sameLog
    rw [ite_eq_left same, native_point_has_tail _ _ _ (by simp)]
    simp [modelDataShape, sameLog, alloc.vec.Vec.deref]
  · have different : part.log_size ≠ main.log_size := fun h => sameLog (congrArg UScalar.val h)
    simp [different, modelDataShape, sameLog]

private theorem shape_loop (parts : alloc.vec.Vec accumulator.Part) (count : Usize) (main : accumulator.Part)
    (countFits : count.val ≤ parts.val.length) :
    ∀ remaining (i : Usize) (matched : Bool), i.val + remaining = count.val →
      source_prepare.same_data_shape_loop parts count main i matched =
        ok (matched && ((parts.val.take count.val).drop i.val).all (modelDataShape main)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i matched finished
    have index : i.val = count.val := by omega
    have inactive : ¬ i < count := by change ¬ i.val < count.val; omega
    have stops : source_prepare.same_data_shape_loop.body parts count main i matched = ok (done matched) := by
      simp [source_prepare.same_data_shape_loop.body, inactive]
    unfold source_prepare.same_data_shape_loop
    rw [loop]
    dsimp only
    rw [stops, bind_ok]
    simp [index]
  | succ remaining ih =>
    intro i matched total
    have live : i.val < count.val := by omega
    have active : i < count := live
    cases matched with
    | false =>
      have stops : source_prepare.same_data_shape_loop.body parts count main i false = ok (done false) := by
        simp [source_prepare.same_data_shape_loop.body, active]
      unfold source_prepare.same_data_shape_loop
      rw [loop]
      dsimp only
      rw [stops, bind_ok]
      rfl
    | true =>
      have inParts := Nat.lt_of_lt_of_le live countFits
      obtain ⟨part, read, picked⟩ := SlotVerify.spec_success (alloc.vec.Vec.index_usize_spec parts i inParts)
      change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice accumulator.Part) parts i = ok part at read
      have countMax : count.val ≤ Usize.max := Nat.le_trans countFits parts.property
      obtain ⟨next, increment, ordinal⟩ := SlotIrEval.next_index i count.val live countMax
      have step : source_prepare.same_data_shape_loop.body parts count main i true =
          ok (cont (next, modelDataShape main part)) := by
        simp only [source_prepare.same_data_shape_loop.body, active, ↓reduceIte, read, bind_ok,
          compare_shape, increment]
      have rest := ih next (modelDataShape main part) (by omega)
      have liveTake : i.val < (parts.val.take count.val).length := by
        simpa only [List.length_take, Nat.min_eq_left countFits] using live
      have tail : (parts.val.take count.val).drop i.val = part :: (parts.val.take count.val).drop (i.val + 1) := by
        simpa only [List.getElem_take, picked] using List.drop_eq_getElem_cons liveTake
      unfold source_prepare.same_data_shape_loop
      rw [loop]
      dsimp only
      rw [step, bind_ok, tail]
      simpa only [source_prepare.same_data_shape_loop, ordinal, List.all_cons, Bool.true_and] using rest

/-- Every data part has the same legacy point and log size as the first one. -/
theorem native_same_data_shape (claim : accumulator.Claim) (count : Usize) (main : accumulator.Part)
    (head : claim.parts.val.head? = some main) (countFits : count.val ≤ claim.parts.val.length) :
    source_prepare.same_data_shape claim count =
      ok ((claim.parts.val.take count.val).all (modelDataShape main)) := by
  have hasMain : (0#usize).val < claim.parts.val.length := by
    by_contra! none
    have zero : claim.parts.val.length = 0 := by simpa using none
    rw [List.length_eq_zero_iff.mp zero] at head
    simp at head
  obtain ⟨first, read, exactFirst⟩ :=
    SlotVerify.spec_success (alloc.vec.Vec.index_usize_spec claim.parts 0#usize hasMain)
  have zeroIndex : (0#usize).val = 0 := rfl
  have nonempty : 0 < claim.parts.val.length := by simpa only [zeroIndex] using hasMain
  have witness : claim.parts.val.head? = some first := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem nonempty]
    exact congrArg some exactFirst.symm
  have resolved : first = main := Option.some.inj (witness.symm.trans head)
  change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice accumulator.Part) claim.parts 0#usize = ok first at read
  rw [resolved] at read
  have body := shape_loop claim.parts count main countFits count.val 0#usize true (by simp)
  rw [source_prepare.same_data_shape, read, bind_ok]
  simpa only [zeroIndex, List.drop_zero, Bool.true_and] using body

end ClaimSource

#print axioms ClaimSource.native_same_data_shape
