import MaskDirectSuffix

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (spec_success next_index slice_read)
open ZK60.Exec (binvGo batchInv)

theorem batch_loop_refines (values : Slice field.Fp) (suffix : alloc.vec.Vec field.Fp)
    (sameLength : suffix.val.length = values.val.length) (remaining : Nat) :
    ∀ (acc : field.Fp) (out : alloc.vec.Vec field.Fp) (i : Usize),
      i.val + remaining = values.val.length → out.val.length + remaining ≤ Usize.max →
      ∃ result, mask_direct.batch_inv_loop values suffix acc out i = ok result ∧
        result.val.map toExecFp = out.val.map toExecFp ++
          binvGo ((values.val.map toExecFp).drop i.val)
            ((suffix.val.map toExecFp).reverse.drop i.val) (toExecFp acc) := by
  induction remaining with
  | zero =>
    intro acc out i length _
    have stop : ¬ i < values.len := by change ¬ i.val < values.val.length; omega
    refine ⟨out, ?_, ?_⟩
    · unfold mask_direct.batch_inv_loop
      rw [loop]
      simp only [mask_direct.batch_inv_loop.body, stop, ↓reduceIte, bind_ok]
    · have atEnd : (values.val.map toExecFp).drop i.val = [] :=
        List.drop_eq_nil_of_le (by simp only [List.length_map]; omega)
      simp only [atEnd, binvGo, List.append_nil]
  | succ remaining ih =>
    intro acc out i length fits
    have more : i < values.len := by change i.val < values.val.length; omega
    have inside : i.val < values.val.length := more
    obtain ⟨last, dec, lastVal, _⟩ := spec_success
      (Usize.sub_spec (x := values.len) (y := 1#usize) (by change 1 ≤ values.val.length; omega))
    change last.val = values.val.length - 1 at lastVal
    obtain ⟨reverseIndex, reverseRun, reverseVal, _⟩ := spec_success
      (Usize.sub_spec (x := last) (y := i) (by omega))
    have revInside : reverseIndex.val < suffix.val.length := by omega
    obtain ⟨word, readRun, readEq⟩ := spec_success
      (alloc.vec.Vec.index_usize_spec suffix reverseIndex revInside)
    rw [readEq] at readRun
    have invInside : i.val < (suffix.val.map toExecFp).reverse.length := by
      simp only [List.length_reverse, List.length_map, sameLength]
      exact inside
    have inverseWord : (suffix.val.map toExecFp).reverse[i.val] =
        toExecFp suffix.val[reverseIndex.val] := by
      rw [List.getElem_reverse, List.getElem_map]
      have atIndex : suffix.val.length - 1 - i.val = reverseIndex.val := by omega
      simp only [List.length_map, atIndex]
    let term := ofExecFp ((toExecFp acc).mul (toExecFp suffix.val[reverseIndex.val]))
    obtain ⟨appended, pushed, appendedEq⟩ := spec_success
      (alloc.vec.Vec.push_spec out term (by omega))
    have appendedLength : appended.val.length = out.val.length + 1 := by
      simp only [appendedEq, List.length_append, List.length_singleton]
    obtain ⟨next, inc, nextVal⟩ := next_index i values.val.length inside values.length_ineq
    obtain ⟨result, rest, view⟩ := ih
      (ofExecFp ((toExecFp acc).mul (toExecFp values.val[i.val]))) appended next
      (by omega) (by omega)
    refine ⟨result, ?_, ?_⟩
    · have step : mask_direct.batch_inv_loop.body values suffix acc out i =
          ok (cont (ofExecFp ((toExecFp acc).mul (toExecFp values.val[i.val])), appended, next)) := by
        simp only [mask_direct.batch_inv_loop.body, more, ↓reduceIte, dec, bind_ok,
          reverseRun, alloc.vec.Vec.index_slice_index, readRun, SlotVerify.fp_mul,
          pushed, slice_read values i inside, inc, term]
      unfold mask_direct.batch_inv_loop
      rw [loop]
      simp only [step, bind_ok]
      exact rest
    · rw [view, appendedEq, List.map_append]
      rw [List.drop_eq_getElem_cons (show i.val < (values.val.map toExecFp).length by simpa using inside),
        List.drop_eq_getElem_cons invInside]
      simp only [binvGo, inverseWord, List.getElem_map, nextVal,
        List.map_cons, List.map_nil, term, toExecFp_ofExecFp,
        List.append_assoc, List.singleton_append]

theorem batch_inv_refines (values : Slice field.Fp) :
    ∃ result, mask_direct.batch_inv values = ok result ∧
      result.val.map toExecFp = batchInv (values.val.map toExecFp) := by
  obtain ⟨product, suffix, suffixRun, productEq, suffixEq, sameLength⟩ :=
    reverse_suffix_refines values
  obtain ⟨result, run, view⟩ := batch_loop_refines values suffix sameLength values.val.length
    (ofExecFp (toExecFp product).inv) (alloc.vec.Vec.with_capacity field.Fp values.len) 0#usize
    (by simp) (by change 0 + values.val.length ≤ Usize.max; simpa using values.length_ineq)
  refine ⟨result, ?_, ?_⟩
  · simp only [mask_direct.batch_inv, suffixRun, bind_ok, uncurry_apply_pair, inv_total_refines]
    exact run
  · simpa only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      List.map_nil, List.nil_append, show (0#usize).val = 0 from rfl, List.drop_zero, toExecFp_ofExecFp,
      suffixEq, List.reverse_reverse, productEq, batchInv] using view

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.batch_loop_refines
#print axioms SlotVerify.MaskDirect.batch_inv_refines
