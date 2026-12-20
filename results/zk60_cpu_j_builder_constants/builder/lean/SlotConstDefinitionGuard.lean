import SlotConstDefinitionMap
import SlotConstZero

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open SlotIrEval (spec_success next_index)
open alloc.vec (Vec)

/-- Checks exactly the evaluated nonzero expressions of the runtime template. -/
theorem check_template_run (words : Slice U64) (template : definition.Template)
    (inputs : Inputs) (buffer : Slice field.Fp2) (modelValue : definition.Expression → field.Fp2)
    (evaluates : ∀ expr ∈ template.nonzero.val,
      definition.evaluate_expression words expr inputs buffer = ok (.Ok (modelValue expr))) :
    definition.check_template words template inputs buffer =
      ok (if (template.nonzero.val.map (toWord ∘ modelValue)).any Fp2.isZero
        then .Err definition.BuildError.ZeroBatchingChallenge else .Ok ()) := by
  let source := template.nonzero
  let body := fun (out, index, failure) =>
    definition.check_template_loop.body words source inputs buffer out index failure
  have atEnd : ∀ out j, j.val = source.val.length → body (out, j, none) = ok (done (out, none)) := by
    intro out j last
    simp [body, definition.check_template_loop.body, last]
  have advance : ∀ out j (inside : j.val < source.val.length), out.val.length = j.val →
      ∃ out' j', body (out, j, none) = ok (cont (out', j', none)) ∧
        out'.val = out.val ++ [modelValue source.val[j.val]] ∧ j'.val = j.val + 1 := by
    intro out j inside count
    have room : out.val.length < Usize.max := by
      have bound := source.property
      omega
    obtain ⟨added, pushed, appended⟩ :=
      spec_success (alloc.vec.Vec.push_spec out (modelValue source.val[j.val]) room)
    obtain ⟨next, increment, progress⟩ := next_index j source.val.length inside source.property
    have mapped := evaluates source.val[j.val] (List.getElem_mem inside)
    have loaded : alloc.vec.Vec.index_usize source j = ok source.val[j.val] := by
      simpa only [alloc.vec.Vec.index_slice_index] using definition_vec_read source j inside
    refine ⟨added, next, ?_, appended, progress⟩
    simp [body, definition.check_template_loop.body, inside, loaded, mapped, pushed, increment]
  obtain ⟨values, ran, suffix⟩ := definition_map_loop source modelValue body atEnd advance
    source.length (alloc.vec.Vec.with_capacity field.Fp2 (alloc.vec.Vec.len source))
    0#usize (by simp) (by rfl)
  have view : values.val = template.nonzero.val.map modelValue := by
    simpa [source, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using suffix
  have run : definition.check_template_loop words template.nonzero inputs buffer
      (alloc.vec.Vec.with_capacity field.Fp2 (alloc.vec.Vec.len template.nonzero))
      0#usize none = ok (values, none) := ran
  have contents : (alloc.vec.Vec.deref values).val.map toWord =
      template.nonzero.val.map (toWord ∘ modelValue) := by
    have same : (alloc.vec.Vec.deref values).val = values.val := by simp [alloc.vec.Vec.deref]
    rw [same, view, List.map_map]
  simp only [definition.check_template, run, bind_ok]
  change (do
    let verdict ← check_nonzero (alloc.vec.Vec.deref values)
    match verdict with
    | .Ok _ => ok (core.result.Result.Ok ())
    | .Err _ => ok (core.result.Result.Err definition.BuildError.ZeroBatchingChallenge)) = _
  rw [check_nonzero_refines, zeroVerdict, contents]
  split <;> simp [Bind.bind, bind_ok]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.check_template_run
