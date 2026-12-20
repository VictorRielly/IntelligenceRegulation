import SlotConstDefinitionMap

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec (Vec)
open SlotIrEval (spec_success next_index indexed_loop)

theorem checkedMap_relFrom {α β γ ε : Type} (source : Vec α) (translate : α → Result (core.result.Result β ε))
    (nativeModel : α → γ → Prop) (outputModel : β → γ → Prop)
    (successful : ∀ input expected, nativeModel input expected →
      ∃ value, translate input = ok (.Ok value) ∧ outputModel value expected)
    (expected : List γ) (out : Vec β) (index : Usize)
    (before : List γ) (filled : List.Forall₂ outputModel out.val before)
    (count : out.val.length = index.val)
    (suffix : List.Forall₂ nativeModel (source.val.drop index.val) expected) :
    ∃ final, loop (checkedMapBody source translate) (out, index, none) = ok (final, none) ∧
      List.Forall₂ outputModel final.val (before ++ expected) := by
  induction expected generalizing out index before with
  | nil =>
    have bottom : source.val.length ≤ index.val := by
      have size := suffix.length_eq
      rw [List.length_drop] at size
      simp only [List.length_nil] at size
      omega
    refine ⟨out, ?_, by simpa using filled⟩
    rw [loop]
    simp [checkedMapBody, Nat.not_lt.mpr bottom]
  | cons expected remaining ih =>
    have inside : index.val < source.val.length := by
      have size := suffix.length_eq
      rw [List.length_drop, List.length_cons] at size
      omega
    have nextPair := suffix
    rw [List.drop_eq_getElem_cons inside] at nextPair
    obtain ⟨head, tail⟩ := List.forall₂_cons.mp nextPair
    obtain ⟨value, converted, related⟩ := successful _ expected head
    have room : out.val.length < Usize.max := by
      have limit := source.property
      omega
    obtain ⟨added, pushed, appended⟩ := spec_success (alloc.vec.Vec.push_spec out value room)
    obtain ⟨next, increment, moved⟩ := next_index index source.val.length inside source.property
    have read : alloc.vec.Vec.index_usize source index = ok source.val[index.val] := by
      simpa only [alloc.vec.Vec.index_slice_index] using definition_vec_read source index inside
    have step : checkedMapBody source translate (out, index, none) = ok (cont (added, next, none)) := by
      simp [checkedMapBody, inside, read, converted, pushed, increment]
    have filled' : List.Forall₂ outputModel added.val (before ++ [expected]) := by
      rw [appended]
      exact List.rel_append filled (.cons related .nil)
    have count' : added.val.length = next.val := by simp [appended, moved, count]
    have suffix' : List.Forall₂ nativeModel (source.val.drop next.val) remaining := by
      rwa [moved]
    obtain ⟨final, ran, relation⟩ := ih added next (before ++ [expected]) filled' count' suffix'
    refine ⟨final, ?_, ?_⟩
    · rw [loop]
      simpa only [step, bind_ok] using ran
    · simpa [List.append_assoc] using relation

theorem checkedMap_rel {α β γ ε : Type} (source : Vec α) (translate : α → Result (core.result.Result β ε))
    (nativeModel : α → γ → Prop) (outputModel : β → γ → Prop)
    (successful : ∀ input expected, nativeModel input expected →
      ∃ value, translate input = ok (.Ok value) ∧ outputModel value expected)
    (expected : List γ) (matched : List.Forall₂ nativeModel source.val expected) :
    ∃ final, loop (checkedMapBody source translate)
        (alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source), 0#usize, none) = ok (final, none) ∧
      List.Forall₂ outputModel final.val expected := by
  obtain ⟨final, ran, related⟩ := checkedMap_relFrom source translate nativeModel outputModel successful expected
    (alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source)) 0#usize [] .nil (by rfl) (by simpa)
  exact ⟨final, ran, by simpa using related⟩

def plainMapBody {α β : Type} (source : Vec α) (convert : α → β)
    (state : Vec β × Usize) : Result (ControlFlow (Vec β × Usize) (Vec β)) := do
  let out := state.1
  let index := state.2
  if index < alloc.vec.Vec.len source then
    let value ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) source index
    let next ← alloc.vec.Vec.push out (convert value)
    let index' ← index + 1#usize
    ok (cont (next, index'))
  else ok (done out)

theorem plainMap_run {α β : Type} (source : Vec α) (convert : α → β) :
    ∃ result, loop (plainMapBody source convert)
      (alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source), 0#usize) = ok result ∧
      result.val = source.val.map convert := by
  let step := fun (already : List β) (input : α) => already ++ [convert input]
  have atEnd : ∀ out j, j.val = source.val.length → plainMapBody source convert (out, j) = ok (done out) := by
    intro out j last
    simp [plainMapBody, last]
  let inv := fun index (native : Vec β) (model : List β) => native.val = model ∧ model.length = index
  have advances : ∀ out j model (inside : j.val < source.val.length), inv j.val out model →
      ∃ next k, plainMapBody source convert (out, j) = ok (cont (next, k)) ∧
        k.val = j.val + 1 ∧ inv k.val next (step model source.val[j.val]) := by
    intro out j model inside matching
    have room : out.val.length < Usize.max := by
      rw [matching.1, matching.2]
      exact Nat.lt_of_lt_of_le inside source.property
    obtain ⟨added, pushed, appended⟩ :=
      spec_success (alloc.vec.Vec.push_spec out (convert source.val[j.val]) room)
    obtain ⟨next, increment, moved⟩ := next_index j source.val.length inside source.property
    have read : alloc.vec.Vec.index_usize source j = ok source.val[j.val] := by
      simpa only [alloc.vec.Vec.index_slice_index] using definition_vec_read source j inside
    refine ⟨added, next, by simp [plainMapBody, inside, read, pushed, increment], moved, ?_⟩
    exact ⟨by simp [appended, step, matching.1], by simp [step, matching.2, moved]⟩
  obtain ⟨result, run, value, _⟩ := indexed_loop source.val step (plainMapBody source convert) inv
    atEnd advances source.val.length (alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source)) 0#usize [] (by simp)
    (by exact ⟨rfl, rfl⟩)
  have fold (inputs : List α) (start : List β) :
      inputs.foldl step start = start ++ inputs.map convert := by
    induction inputs generalizing start with
    | nil => simp
    | cons head tail ih => simp [step, ih, List.append_assoc]
  exact ⟨result, run, by simpa [fold] using value⟩

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.checkedMap_rel
#print axioms SlotVerify.TableBuilder.Native.plainMap_run
