import SlotIrEval.Loop
import SlotVerifyBytes

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval

private theorem fold_append_singleton {T : Type} (xs out : List T) :
    xs.foldl (fun acc a => acc ++ [a]) out = out ++ xs := by
  induction xs generalizing out with
  | nil => simp
  | cons a xs ih => simp only [List.foldl_cons, ih, List.append_assoc, List.singleton_append]

/-- The copied suffix contains exactly the same words in the original order. -/
theorem native_suffix (source : Slice field.Fp2) (start : Usize) (fits : start.val ≤ source.val.length) :
    ∃ result, source_prepare.suffix source start = ok result ∧ result.val = source.val.drop start.val := by
  let inv (i : Nat) (out : alloc.vec.Vec field.Fp2) (model : List field.Fp2) : Prop :=
    out.val = model ∧ out.val.length + (source.val.length - i) ≤ Usize.max
  have atEnd : ∀ out i, i.val = source.val.length →
      source_prepare.suffix_loop.body source out i = ok (done out) := by
    intro out i doneAt
    have inactive : ¬ i < source.len := by
      change ¬ i.val < source.val.length
      exact Nat.not_lt.mpr (Nat.le_of_eq doneAt.symm)
    simp [source_prepare.suffix_loop.body, inactive]
  have advance : ∀ out i model (bound : i.val < source.val.length), inv i.val out model →
      ∃ updated next, source_prepare.suffix_loop.body source out i = ok (cont (updated, next)) ∧
        next.val = i.val + 1 ∧ inv next.val updated (model ++ [source.val[i.val]]) := by
    intro out i model bound relation
    obtain ⟨view, capacity⟩ := relation
    have live : i < source.len := bound
    have room : out.val.length < Usize.max := by omega
    obtain ⟨updated, wrote, values⟩ :=
      SlotVerify.spec_success (alloc.vec.Vec.push_spec out source.val[i.val] room)
    obtain ⟨next, step, ordinal⟩ := SlotIrEval.next_index i source.val.length bound source.property
    have read := SlotIrEval.slice_read source i bound
    refine ⟨updated, next, ?_, ordinal, ?_, ?_⟩
    · unfold source_prepare.suffix_loop.body
      rw [ite_eq_left live, read, bind_ok]
      change Aeneas.Std.bind (alloc.vec.Vec.push out source.val[i.val])
        (fun tail => Aeneas.Std.bind (i + 1#usize) (fun j => ok (cont (tail, j)))) = _
      rw [wrote, bind_ok, step, bind_ok]
    · rw [values, view]
      rfl
    · rw [values, List.length_append, List.length_singleton, ordinal]
      exact (by omega : out.val.length + 1 + (source.val.length - (i.val + 1)) ≤ Usize.max)
  let empty := alloc.vec.Vec.new field.Fp2
  have starting : inv start.val empty [] := by
    refine ⟨rfl, ?_⟩
    have size := source.property
    change 0 + (source.val.length - start.val) ≤ Usize.max
    omega
  obtain ⟨result, succeeded, resultView, _⟩ := SlotIrEval.indexed_loop source.val
    (fun acc a => acc ++ [a]) (fun (out, i) => source_prepare.suffix_loop.body source out i)
    inv atEnd advance (source.val.length - start.val) empty start [] (by omega) starting
  refine ⟨result, succeeded, ?_⟩
  simpa only [fold_append_singleton, List.nil_append] using resultView

end ClaimSource

#print axioms ClaimSource.native_suffix
