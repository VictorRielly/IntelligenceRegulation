import SlotConstDefinitionData
import SlotConstDefinitionMap

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result ControlFlow slot_ir_eval slot_ir_eval.table_builder
open SlotIrEval (spec_success next_index slice_read)
open alloc.vec (Vec)

theorem reference_fits_true (index : Usize) (within : index.val ≤ U16.max) :
    table_adapter.reference_fits index = ok true := by
  have maxVal : core.num.U16.MAX.val = U16.max := by simp [core.num.U16.MAX, U16.rMax, U16.max, U16.numBits, UScalarTy.numBits]
  have small : core.num.U16.MAX.val ≤ UScalar.max .Usize := by
    rw [maxVal, UScalar.max_USize_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;>
      simp [U16.max, U16.numBits, UScalarTy.numBits]
  obtain ⟨limit, cast, exactLimit⟩ := spec_success (UScalar.cast_inBounds_spec .Usize core.num.U16.MAX small)
  simp [table_adapter.reference_fits, cast, exactLimit, maxVal, within]

private theorem all_indices_run {α β : Type} (source : List α)
    (body : Usize × Bool → Result (ControlFlow (Usize × Bool) β)) (doneValue : β)
    (atEnd : ∀ index, index.val = source.length → body (index, true) = ok (done doneValue))
    (advances : ∀ index, index.val < source.length →
      ∃ next, body (index, true) = ok (cont (next, true)) ∧ next.val = index.val + 1)
    (remaining : Nat) (index : Usize) (size : index.val + remaining = source.length) :
    loop body (index, true) = ok doneValue := by
  induction remaining generalizing index with
  | zero =>
    rw [loop]
    simp [atEnd index (by omega)]
  | succ remaining ih =>
    obtain ⟨next, step, moved⟩ := advances index (by omega)
    rw [loop]
    simpa only [step, bind_ok] using ih next (by omega)

private theorem index_read {α : Type} (source : Vec α) (index : Usize)
    (inside : index.val < source.val.length) :
    alloc.vec.Vec.index_usize source index = ok source.val[index.val] := by
  simpa only [alloc.vec.Vec.index_slice_index] using definition_vec_read source index inside

theorem factors_fit_true (factors : Slice definition.FactorRef)
    (valid : ∀ factor ∈ factors.val, FactorIndicesFit factor) :
    table_adapter.factors_fit factors = ok true := by
  unfold table_adapter.factors_fit table_adapter.factors_fit_loop
  refine all_indices_run factors.val _ true ?_ ?_ factors.length 0#usize (by simp [Slice.length])
  · intro index last
    simp [table_adapter.factors_fit_loop.body, last]
  · intro index inside
    obtain ⟨next, increment, progressed⟩ := next_index index factors.length inside factors.property
    have read := slice_read factors index inside
    have fits := valid factors.val[index.val] (List.getElem_mem inside)
    generalize found : factors.val[index.val] = factor at read fits
    refine ⟨next, ?_, progressed⟩
    cases factor <;>
      simp [table_adapter.factors_fit_loop.body, inside, read, increment,
        reference_fits_true _ fits]

theorem node_fits_true (node : definition.Node field.Fp2) (valid : NodeIndicesFit node) :
    table_adapter.node_fits node = ok true := by
  cases node with
  | Affine constant entries =>
    unfold table_adapter.node_fits table_adapter.node_fits_loop0
    refine all_indices_run entries.val _ true ?_ ?_ entries.length 0#usize (by simp)
    · intro index last
      simp [table_adapter.node_fits_loop0.body, last]
    · intro index inside
      obtain ⟨next, increment, progressed⟩ := next_index index entries.length inside entries.property
      have read := index_read entries index inside
      have fits := valid entries.val[index.val] (List.getElem_mem inside)
      generalize found : entries.val[index.val] = entry at read fits
      rcases entry with ⟨coefficient, table⟩
      exact ⟨next, by simp [table_adapter.node_fits_loop0.body, inside, read, increment,
        reference_fits_true _ fits], progressed⟩
  | Sum terms =>
    unfold table_adapter.node_fits table_adapter.node_fits_loop1
    refine all_indices_run terms.val _ true ?_ ?_ terms.length 0#usize (by simp)
    · intro index last
      simp [table_adapter.node_fits_loop1.body, last]
    · intro index inside
      obtain ⟨next, increment, progressed⟩ := next_index index terms.length inside terms.property
      have read := index_read terms index inside
      have checked := factors_fit_true (alloc.vec.Vec.deref terms.val[index.val].factors)
        (by simpa [alloc.vec.Vec.deref] using valid terms.val[index.val] (List.getElem_mem inside))
      exact ⟨next, by simp [table_adapter.node_fits_loop1.body, inside, read, checked, increment], progressed⟩

theorem term_fits_true (term : definition.Term field.Fp2) (valid : TermIndicesFit term) :
    table_adapter.term_fits term = ok true := by
  have factors := factors_fit_true (alloc.vec.Vec.deref term.factors)
    (by simpa [alloc.vec.Vec.deref] using valid.2)
  simp only [table_adapter.term_fits, factors, bind_ok, table_adapter.term_fits_loop]
  refine all_indices_run term.wrapper.val _ true ?_ ?_ term.wrapper.length 0#usize (by simp)
  · intro index last
    simp [table_adapter.term_fits_loop.body, last]
  · intro index inside
    obtain ⟨next, increment, progressed⟩ :=
      next_index index term.wrapper.length inside term.wrapper.property
    have read := index_read term.wrapper index inside
    have fits := reference_fits_true term.wrapper.val[index.val] (valid.1 _ (List.getElem_mem inside))
    exact ⟨next, by simp [table_adapter.term_fits_loop.body, inside, read, fits, increment], progressed⟩

theorem definition_fits_true (result : definition.Definition) (valid : DefinitionIndicesFit result) :
    table_adapter.definition_fits result = ok true := by
  have nodes : table_adapter.definition_fits_loop0 result 0#usize true =
      ok (result.terms, true) := by
    unfold table_adapter.definition_fits_loop0
    refine all_indices_run result.nodes.val _ (result.terms, true) ?_ ?_ result.nodes.length 0#usize (by simp)
    · intro index last
      simp [table_adapter.definition_fits_loop0.body, last]
    · intro index inside
      obtain ⟨next, increment, progressed⟩ :=
        next_index index result.nodes.length inside result.nodes.property
      have read := index_read result.nodes index inside
      have fits := node_fits_true result.nodes.val[index.val] (valid.nodes _ (List.getElem_mem inside))
      exact ⟨next, by simp [table_adapter.definition_fits_loop0.body, inside, read, fits, increment], progressed⟩
  simp only [table_adapter.definition_fits, nodes, bind_ok]
  change table_adapter.definition_fits_loop1 result.terms 0#usize true = _
  unfold table_adapter.definition_fits_loop1
  refine all_indices_run result.terms.val _ true ?_ ?_ result.terms.length 0#usize (by simp)
  · intro index last
    simp [table_adapter.definition_fits_loop1.body, last]
  · intro index inside
    obtain ⟨next, increment, progressed⟩ :=
      next_index index result.terms.length inside result.terms.property
    have read := index_read result.terms index inside
    have fits := term_fits_true result.terms.val[index.val] (valid.terms _ (List.getElem_mem inside))
    exact ⟨next, by simp [table_adapter.definition_fits_loop1.body, inside, read, fits, increment], progressed⟩

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.definition_fits_true
