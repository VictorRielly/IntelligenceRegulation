import WeightFoldField
import WeightFoldModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open Aeneas.Std.core.ops.range (Range)
open ZK60.Exec (Fp2)
open ZK60.Exec.Block.Join.W16 (drSeg drSeg_length)

theorem model_draw_segment (draws : List Fp2) (offset count : Nat)
    (fits : offset + count ≤ draws.length) :
    draws.slice offset (offset + count) = drSeg draws offset count := by
  symm
  apply List.ext_getElem
  · rw [drSeg_length, List.slice_length, Nat.add_sub_cancel_left]
    omega
  · intro index inModel inSlice
    have within : index < count := by simpa only [drSeg_length] using inModel
    have atDraw : offset + index < draws.length := by omega
    have sliceValue : (draws.slice offset (offset + count))[index] = draws[offset + index] :=
      List.getElem_slice offset (offset + count) index draws ⟨fits, by omega⟩
    rw [sliceValue]
    change index < (List.ofFn (fun i : Fin count => draws.getD (offset + i.val) Fp2.zero)).length at inModel
    change (List.ofFn (fun i : Fin count => draws.getD (offset + i.val) Fp2.zero))[index]'inModel = _
    rw [List.getElem_ofFn]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem atDraw, Option.getD_some]

theorem native_draw_slice (draws : Slice field.Fp2) (start stop : Usize)
    (ordered : start.val ≤ stop.val) (fits : stop.val ≤ draws.val.length) :
    ∃ segment,
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice field.Fp2)
        draws (⟨start, stop⟩ : Range Usize) = ok (some segment) ∧
      segment.val = draws.val.slice start.val stop.val := by
  let values := draws.val.slice start.val stop.val
  let segment := Slice.from values
    ((List.slice_length_le start.val stop.val draws.val).trans draws.length_ineq)
  refine ⟨segment, ?_, Slice.from_val _ _⟩
  have inside : ((⟨start, stop⟩ : Range Usize).start ≤ (⟨start, stop⟩ : Range Usize).end ∧
      (⟨start, stop⟩ : Range Usize).end.val ≤ draws.length) := ⟨ordered, fits⟩
  change core.slice.index.SliceIndexRangeUsizeSlice.get (⟨start, stop⟩ : Range Usize) draws = _
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  rw [ite_eq_left inside]

theorem wide_draws_runs (draws : Slice field.Fp2) (fits : 19 ≤ draws.val.length) :
    ∃ segment,
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice field.Fp2)
        draws (⟨7#usize, 19#usize⟩ : Range Usize) = ok (some segment) ∧
      segment.val.length = 12 ∧
      segment.val.map toWord = drSeg (draws.val.map toWord) 7 12 := by
  have startVal : (7#usize).val = 7 := by scalar_tac
  have stopVal : (19#usize).val = 19 := by scalar_tac
  obtain ⟨segment, ran, words⟩ := native_draw_slice draws 7#usize 19#usize
    (by rw [startVal, stopVal]; decide) (by simpa only [stopVal] using fits)
  rw [startVal, stopVal] at words
  have view : segment.val.map toWord = (draws.val.map toWord).slice 7 (7 + 12) := by
    rw [words]
    simp only [List.slice, List.map_take, List.map_drop]
  have dr : segment.val.map toWord = drSeg (draws.val.map toWord) 7 12 :=
    view.trans (model_draw_segment (draws.val.map toWord) 7 12 (by simpa only [List.length_map] using fits))
  have length := congrArg List.length dr
  exact ⟨segment, ran, by simpa only [List.length_map, drSeg_length] using length, dr⟩

theorem narrow_draws (draws : List Fp2) (length : draws.length = 10) :
    draws = drSeg draws 0 10 := by
  have view := model_draw_segment draws 0 10 (by omega)
  simpa only [List.slice, List.drop_zero, Nat.zero_add, Nat.sub_zero, ← length, List.take_length] using view

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.wide_draws_runs
