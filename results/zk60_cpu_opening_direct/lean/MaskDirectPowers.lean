import MaskDirectField

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (spec_success next_index)
open ZK60.Exec (powListAux powList)

theorem powers_loop_refines (x : field.Fp) (count : Usize) (remaining : Nat) :
    ∀ (values : alloc.vec.Vec field.Fp) (current : field.Fp) (i : Usize),
      i.val + remaining = count.val → values.val.length + remaining ≤ Usize.max →
      ∃ out, mask_direct.pow_list_loop x count values current i = ok out ∧
        out.val.map toExecFp = values.val.map toExecFp ++
          powListAux (toExecFp x) (toExecFp current) remaining := by
  induction remaining with
  | zero =>
    intro values current i length _
    have stop : ¬ i < count := by change ¬ i.val < count.val; omega
    refine ⟨values, ?_, ?_⟩
    · unfold mask_direct.pow_list_loop
      rw [loop]
      simp only [mask_direct.pow_list_loop.body, stop, ↓reduceIte, bind_ok]
    · simp only [powListAux, List.append_nil]
  | succ remaining ih =>
    intro values current i length fits
    have more : i < count := by change i.val < count.val; omega
    obtain ⟨appended, pushed, appendedEq⟩ := spec_success
      (alloc.vec.Vec.push_spec values current (by omega))
    have appendedLength : appended.val.length = values.val.length + 1 := by
      simp only [appendedEq, List.length_append, List.length_singleton]
    obtain ⟨next, inc, nextIndex⟩ := next_index i count.val more (by scalar_tac)
    obtain ⟨out, rest, view⟩ := ih appended
      (ofExecFp ((toExecFp current).mul (toExecFp x))) next (by omega) (by omega)
    refine ⟨out, ?_, ?_⟩
    · have step : mask_direct.pow_list_loop.body x count values current i =
          ok (cont (appended, ofExecFp ((toExecFp current).mul (toExecFp x)), next)) := by
        simp only [mask_direct.pow_list_loop.body, more, ↓reduceIte, pushed, bind_ok,
          SlotVerify.fp_mul, inc]
      unfold mask_direct.pow_list_loop
      rw [loop]
      simp only [step, bind_ok]
      exact rest
    · rw [view, appendedEq, List.map_append]
      simp only [List.map_cons, List.map_nil, toExecFp_ofExecFp, powListAux,
        List.append_assoc, List.singleton_append]

theorem pow_list_refines (x : field.Fp) (count : Usize) :
    ∃ out, mask_direct.pow_list x count = ok out ∧
      out.val.map toExecFp = powList (toExecFp x) count.val ∧
      out.val.length = count.val := by
  obtain ⟨out, ran, view⟩ := powers_loop_refines x count count.val
    (alloc.vec.Vec.with_capacity field.Fp count) field.Fp.ONE 0#usize (by simp) (by
      change 0 + count.val ≤ Usize.max
      scalar_tac)
  have mapped : out.val.map toExecFp = powList (toExecFp x) count.val := by
    simpa only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      List.map_nil, List.nil_append, word_one, powList] using view
  refine ⟨out, ran, mapped, ?_⟩
  have size := congrArg List.length mapped
  simpa only [List.length_map, ZK60.Exec.powList_length] using size

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.powers_loop_refines
#print axioms SlotVerify.MaskDirect.pow_list_refines
