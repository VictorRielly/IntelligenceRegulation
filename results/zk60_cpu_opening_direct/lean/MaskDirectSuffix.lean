import MaskDirectField

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (spec_success slice_read)
open ZK60.Exec (sufAux)

theorem suffix_loop_refines (values : Slice field.Fp) (remaining : Nat) :
    ∀ (suffix : alloc.vec.Vec field.Fp) (product : field.Fp) (i : Usize),
      i.val = remaining → i.val ≤ values.val.length →
      toExecFp product = (sufAux ((values.val.map toExecFp).drop i.val)).1 →
      (suffix.val.map toExecFp).reverse = (sufAux ((values.val.map toExecFp).drop i.val)).2 →
      ∃ productOut suffixOut,
        mask_direct.reverse_suffix_loop values suffix product i = ok (productOut, suffixOut) ∧
        toExecFp productOut = (sufAux (values.val.map toExecFp)).1 ∧
        (suffixOut.val.map toExecFp).reverse = (sufAux (values.val.map toExecFp)).2 := by
  induction remaining with
  | zero =>
    intro suffix product i ending _ productEq suffixEq
    have izero : i = 0#usize := UScalar.eq_of_val_eq ending
    subst i
    refine ⟨product, suffix, ?_, ?_, ?_⟩
    · unfold mask_direct.reverse_suffix_loop
      rw [loop]
      simp only [mask_direct.reverse_suffix_loop.body, lt_self_iff_false, ↓reduceIte, bind_ok]
    · simpa only [show (0#usize).val = 0 from rfl, List.drop_zero] using productEq
    · simpa only [show (0#usize).val = 0 from rfl, List.drop_zero] using suffixEq
  | succ remaining ih =>
    intro suffix product i size bound productEq suffixEq
    have more : i > 0#usize := by change 0 < i.val; omega
    obtain ⟨next, dec, nextVal, _⟩ := spec_success
      (Usize.sub_spec (x := i) (y := 1#usize) (by change 1 ≤ i.val; omega))
    have nextSize : next.val = remaining := by
      change next.val = i.val - 1 at nextVal
      omega
    have inside : next.val < values.val.length := by omega
    have wordsInside : next.val < (values.val.map toExecFp).length := by simpa using inside
    have dropLaw : (values.val.map toExecFp).drop next.val =
        (values.val.map toExecFp)[next.val] :: (values.val.map toExecFp).drop i.val := by
      rw [List.drop_eq_getElem_cons wordsInside]
      congr 2
      omega
    have suffixLength : suffix.val.length = values.val.length - i.val := by
      have eq := congrArg List.length suffixEq
      simpa only [List.length_reverse, List.length_map, ZK60.Exec.sufAux_snd_length,
        List.length_drop, List.length_map] using eq
    obtain ⟨pushedSuffix, pushRun, pushEq⟩ := spec_success
      (alloc.vec.Vec.push_spec suffix product (by have h := values.length_ineq; omega))
    have nextProduct : toExecFp (ofExecFp ((toExecFp values.val[next.val]).mul (toExecFp product))) =
        (sufAux ((values.val.map toExecFp).drop next.val)).1 := by
      simp only [toExecFp_ofExecFp, dropLaw, sufAux, List.getElem_map, productEq]
    have nextSuffix : (pushedSuffix.val.map toExecFp).reverse =
        (sufAux ((values.val.map toExecFp).drop next.val)).2 := by
      simp only [pushEq, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        suffixEq, dropLaw, sufAux, productEq]
    obtain ⟨productOut, suffixOut, ran, prodOut, sufOut⟩ := ih pushedSuffix
      (ofExecFp ((toExecFp values.val[next.val]).mul (toExecFp product))) next
      nextSize (by omega) nextProduct nextSuffix
    refine ⟨productOut, suffixOut, ?_, prodOut, sufOut⟩
    have step : mask_direct.reverse_suffix_loop.body values suffix product i =
        ok (cont (pushedSuffix, ofExecFp ((toExecFp values.val[next.val]).mul (toExecFp product)), next)) := by
      simp only [mask_direct.reverse_suffix_loop.body, more, ↓reduceIte, dec, bind_ok,
        pushRun, slice_read values next inside, SlotVerify.fp_mul]
    unfold mask_direct.reverse_suffix_loop
    rw [loop]
    simp only [step, bind_ok]
    exact ran

theorem reverse_suffix_refines (values : Slice field.Fp) :
    ∃ product suffix, mask_direct.reverse_suffix values = ok (product, suffix) ∧
      toExecFp product = (sufAux (values.val.map toExecFp)).1 ∧
      suffix.val.map toExecFp = (sufAux (values.val.map toExecFp)).2.reverse ∧
      suffix.val.length = values.val.length := by
  let empty := alloc.vec.Vec.with_capacity field.Fp values.len
  obtain ⟨product, suffix, ran, prod, view⟩ := suffix_loop_refines values values.val.length
    empty field.Fp.ONE values.len rfl (by rfl)
    (by simp [List.drop_of_length_le, sufAux, word_one])
    (by simp [empty, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new,
      alloc.vec.Vec.from_val, List.drop_of_length_le, sufAux])
  have rev := congrArg List.reverse view
  simp only [List.reverse_reverse] at rev
  refine ⟨product, suffix, ran, prod, rev, ?_⟩
  have size := congrArg List.length rev
  simpa only [List.length_map, List.length_reverse, ZK60.Exec.sufAux_snd_length] using size

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.suffix_loop_refines
#print axioms SlotVerify.MaskDirect.reverse_suffix_refines
