import MaskDirectField

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow
open SlotIrEval (spec_success next_index indexed_loop)

private theorem append_fold {α β : Type} (f : α → β) (xs : List α) (acc : List β) :
    xs.foldl (fun a x => a ++ [f x]) acc = acc ++ xs.map f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.map_cons, List.append_assoc,
      List.singleton_append]

theorem indexed_map {α β : Type} (xs : List α) (limit : xs.length ≤ Usize.max) (f : α → β)
    (body : alloc.vec.Vec β × Usize → Result (ControlFlow (alloc.vec.Vec β × Usize) (alloc.vec.Vec β)))
    (atEnd : ∀ out i, i.val = xs.length → body (out, i) = ok (done out))
    (atStep : ∀ out i (within : i.val < xs.length),
      body (out, i) = do
        let pushed ← alloc.vec.Vec.push out (f xs[i.val])
        let next ← i + 1#usize
        ok (cont (pushed, next))) :
    ∃ out, loop body (alloc.vec.Vec.new β, 0#usize) = ok out ∧ out.val = xs.map f := by
  let inv := fun j (out : alloc.vec.Vec β) (a : List β) => out.val.length = j ∧ out.val = a
  have advance (out : alloc.vec.Vec β) (i : Usize) (a : List β)
      (within : i.val < xs.length) (valid : inv i.val out a) :
      ∃ next k, body (out, i) = ok (cont (next, k)) ∧ k.val = i.val + 1 ∧
        inv k.val next (a ++ [f xs[i.val]]) := by
    obtain ⟨length, view⟩ := valid
    obtain ⟨pushed, pushRun, pushEq⟩ := spec_success
      (alloc.vec.Vec.push_spec out (f xs[i.val]) (by omega))
    obtain ⟨k, inc, moved⟩ := next_index i xs.length within limit
    refine ⟨pushed, k, ?_, moved, ?_, ?_⟩
    · rw [atStep out i within, pushRun, bind_ok, inc, bind_ok]
    · simp only [pushEq, List.length_append, List.length_singleton, length, moved]
    · rw [pushEq, view]
  obtain ⟨out, ran, _, view⟩ := indexed_loop xs (fun a x => a ++ [f x]) body inv atEnd
    advance xs.length (alloc.vec.Vec.new β) 0#usize [] (by simp)
    (by simp [inv, alloc.vec.Vec.new, alloc.vec.Vec.from_val])
  refine ⟨out, ran, ?_⟩
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, append_fold, List.nil_append] using view

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.indexed_map
