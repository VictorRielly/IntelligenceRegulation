import MaskWeightRow
import MaskWeightSpecs

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord spec_success slice_read next_index)
open ZK60.Exec (addRow)

theorem term_index (specs : Slice (Usize × Usize)) (term : Usize × alloc.vec.Vec field.Fp2)
    (shape : TermShape specs term) : term.1.val < specs.val.length := by
  obtain ⟨_, _, lookup, _, _⟩ := shape
  obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp lookup
  simpa [modelSpecs] using within

theorem term_body_refines (specs : Slice (Usize × Usize))
    (terms : Slice (Usize × alloc.vec.Vec field.Fp2)) (scale : field.Fp2)
    (rows : Slice (alloc.vec.Vec field.Fp2)) (i : Usize)
    (within : i.val < terms.val.length) (shape : TermShape specs terms.val[i.val])
    (count : rows.val.length = specs.val.length)
    (width : ∀ row ∈ rows.val, row.val.length = 512) :
    ∃ next k, mask_weights.add_terms_loop.body specs terms scale rows i = ok (cont (next, k)) ∧
      k.val = i.val + 1 ∧ next.val.length = rows.val.length ∧
      modelRows next.val = addRow (toWord scale) (terms.val[i.val].2.val.map toWord)
        (modelRows rows.val) terms.val[i.val].1.val ∧
      (∀ row ∈ next.val, row.val.length = 512) := by
  let term := terms.val[i.val]
  have readTerm : Slice.index_usize terms i = ok (term.1, term.2) := slice_read terms i within
  have active : i < terms.len := within
  have rowWithin : term.1.val < rows.val.length := by
    have index := term_index specs term shape
    omega
  obtain ⟨nv, degree, readSpec, weightLength, bounded⟩ := native_spec specs term shape
  obtain ⟨product, multiply, productVal⟩ := spec_success (Usize.mul_spec (x := nv) (y := degree) (by scalar_tac))
  obtain ⟨length, addTwo, lengthVal⟩ := spec_success (Usize.add_spec (x := product) (y := 2#usize) (by scalar_tac))
  have assertion : term.2.len = length := by scalar_tac
  let oldRow := rows.val[term.1.val]
  have oldWidth : oldRow.val.length = 512 := width oldRow (List.getElem_mem rowWithin)
  have weightLen : term.2.val.length = nv.val * degree.val + 2 := by
    simpa only [alloc.vec.Vec.length] using weightLength
  have fitsRow : term.2.deref.length ≤ oldRow.slice.length := by
    have enough : term.2.val.length ≤ oldRow.val.length := by omega
    simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.length, Slice.from_val] using enough
  obtain ⟨newRow, updateRow, sameLength, rowView⟩ := add_prefix_refines oldRow.slice term.2.deref scale fitsRow
  have readRow : Slice.index_mut_usize rows term.1 = ok (oldRow, rows.set term.1) := by
    obtain ⟨⟨v, back⟩, ran, value, setter⟩ := spec_success (Slice.index_mut_usize_spec rows term.1 rowWithin)
    simpa only [value, setter, oldRow] using ran
  let next := rows.set term.1 (alloc.vec.Vec.mk newRow)
  obtain ⟨k, inc, moved⟩ := next_index i terms.length within terms.length_ineq
  have step : mask_weights.add_terms_loop.body specs terms scale rows i = ok (cont (next, k)) := by
    simp only [mask_weights.add_terms_loop.body, active, ↓reduceIte, readTerm, readSpec,
      multiply, addTwo, assertion, massert, bind_ok, uncurry_apply_pair, readRow,
      alloc.vec.Vec.deref_mut, lift, updateRow, inc]
    rfl
  have modeled : modelRows next.val = addRow (toWord scale) (term.2.val.map toWord)
      (modelRows rows.val) term.1.val := by
    have inModel : term.1.val < (modelRows rows.val).length := by simpa [modelRows] using rowWithin
    rw [addRow_set (toWord scale) _ _ _ inModel]
    have readModel : (modelRows rows.val)[term.1.val] = oldRow.val.map toWord := by
      simp [modelRows, oldRow]
    simp only [next, Slice.set_val_eq, modelRows_set, readModel]
    simpa only [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using
      congrArg (fun row => (modelRows rows.val).set term.1.val row) rowView
  refine ⟨next, k, step, moved, ?_, modeled, ?_⟩
  · simp only [next, Slice.set_val_eq, List.length_set]
  · apply (modelRows_width next.val 512).mp
    rw [modeled]
    exact addRow_width (toWord scale) _ _ _ _ ((modelRows_width rows.val 512).mpr width)

end SlotVerify.MaskWeights

#print axioms SlotVerify.MaskWeights.term_index
#print axioms SlotVerify.MaskWeights.term_body_refines
