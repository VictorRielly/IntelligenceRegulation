import SlotConstEvalRead

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec (Vec)
open SlotIrEval (spec_success next_index)

theorem definition_vec_read {α : Type} (values : Vec α) (index : Usize)
    (inside : index.val < values.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) values index =
      ok values.val[index.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨value, run, equals⟩ := spec_success (alloc.vec.Vec.index_usize_spec values index inside)
  rwa [equals] at run

/-- Specializes the indexed-loop refinement to a vector whose elementwise
outputs have all been checked. The native loop may carry its failure state,
which stays empty on these inputs. -/
theorem definition_map_loop {α β ε : Type} (source : Vec α) (valueOf : α → β)
    (body : Vec β × Usize × Option ε → Result
      (ControlFlow (Vec β × Usize × Option ε) (Vec β × Option ε)))
    (atEnd : ∀ out j, j.val = source.val.length → body (out, j, none) = ok (done (out, none)))
    (advance : ∀ out j (inside : j.val < source.val.length), out.val.length = j.val →
      ∃ out' j', body (out, j, none) = ok (cont (out', j', none)) ∧
        out'.val = out.val ++ [valueOf source.val[j.val]] ∧ j'.val = j.val + 1)
    (remaining : Nat) (out : Vec β) (j : Usize)
    (left : j.val + remaining = source.val.length) (count : out.val.length = j.val) :
    ∃ final, loop body (out, j, none) = ok (final, none) ∧
      final.val = out.val ++ (source.val.drop j.val).map valueOf := by
  induction remaining generalizing out j with
  | zero =>
    have past : j.val = source.val.length := by omega
    refine ⟨out, ?_, ?_⟩
    · rw [loop]
      simp [atEnd out j past]
    · simp [past]
  | succ remaining ih =>
    have inside : j.val < source.val.length := by omega
    obtain ⟨out', j', run, appended, step⟩ := advance out j inside count
    have count' : out'.val.length = j'.val := by simp [appended, step, count]
    obtain ⟨final, rest, answers⟩ := ih out' j' (by omega) count'
    refine ⟨final, ?_, ?_⟩
    · rw [loop]
      simpa only [run, bind_ok] using rest
    · rw [answers, appended, List.drop_eq_getElem_cons inside, step, List.map_cons]
      simp [List.append_assoc]

def checkedMapBody {α β ε : Type} (source : Vec α)
    (evaluate : α → Result (core.result.Result β ε)) (state : Vec β × Usize × Option ε) :
    Result (ControlFlow (Vec β × Usize × Option ε) (Vec β × Option ε)) := do
  let (out, index, failure) := state
  if index < alloc.vec.Vec.len source then
    if core.option.Option.is_none failure then
      let input ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) source index
      let mapped ← evaluate input
      let (updated, error) ← match mapped with
        | .Ok value => do
          let result ← alloc.vec.Vec.push out value
          ok (result, failure)
        | .Err reason => ok (out, some reason)
      let next ← index + 1#usize
      ok (cont (updated, next, error))
    else ok (done (out, failure))
  else ok (done (out, failure))

theorem checkedMap_run {α β ε : Type} (source : Vec α)
    (evaluate : α → Result (core.result.Result β ε)) (model : α → β)
    (agrees : ∀ input ∈ source.val, evaluate input = ok (.Ok (model input))) :
    ∃ result, loop (checkedMapBody source evaluate)
        (alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source), 0#usize, none) = ok (result, none) ∧
      result.val = source.val.map model := by
  have atEnd : ∀ out j, j.val = source.val.length →
      checkedMapBody source evaluate (out, j, none) = ok (done (out, none)) := by
    intro out j h
    simp [checkedMapBody, h]
  have advance : ∀ out j (inside : j.val < source.val.length), out.val.length = j.val →
      ∃ out' j', checkedMapBody source evaluate (out, j, none) = ok (cont (out', j', none)) ∧
        out'.val = out.val ++ [model source.val[j.val]] ∧ j'.val = j.val + 1 := by
    intro out j inside count
    have room : out.val.length < Usize.max := by
      have bound := source.property
      omega
    obtain ⟨added, pushed, appended⟩ :=
      spec_success (alloc.vec.Vec.push_spec out (model source.val[j.val]) room)
    obtain ⟨next, increment, progress⟩ := next_index j source.val.length inside source.property
    have mapped := agrees source.val[j.val] (List.getElem_mem inside)
    refine ⟨added, next, ?_, appended, progress⟩
    have read : alloc.vec.Vec.index_usize source j = ok source.val[j.val] := by
      simpa only [alloc.vec.Vec.index_slice_index] using definition_vec_read source j inside
    simp [checkedMapBody, read, mapped, pushed, increment, inside]
  obtain ⟨result, run, view⟩ := definition_map_loop source model (checkedMapBody source evaluate)
    atEnd advance source.val.length (alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source))
    0#usize (by simp) (by rfl)
  exact ⟨result, run, by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using view⟩

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.definition_vec_read
#print axioms SlotVerify.TableBuilder.Native.definition_map_loop

#print axioms SlotVerify.TableBuilder.Native.checkedMap_run
