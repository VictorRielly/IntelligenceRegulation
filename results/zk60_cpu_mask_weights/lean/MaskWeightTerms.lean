import MaskWeightTerm

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord indexed_loop)
open ZK60.Exec (Fp2 addRow)

def addTerm (scale : Fp2) (rows : List (List Fp2)) (term : Usize × alloc.vec.Vec field.Fp2) : List (List Fp2) :=
  addRow scale (term.2.val.map toWord) rows term.1.val

theorem add_terms_refines (specs : Slice (Usize × Usize))
    (terms : Slice (Usize × alloc.vec.Vec field.Fp2)) (scale : field.Fp2)
    (rows : Slice (alloc.vec.Vec field.Fp2))
    (shape : ∀ term ∈ terms.val, TermShape specs term)
    (count : rows.val.length = specs.val.length)
    (width : ∀ row ∈ rows.val, row.val.length = 512) :
    ∃ out, mask_weights.add_terms rows specs terms scale = ok out ∧
      out.val.length = specs.val.length ∧ (∀ row ∈ out.val, row.val.length = 512) ∧
      modelRows out.val = terms.val.foldl (addTerm (toWord scale)) (modelRows rows.val) := by
  let body := fun state : Slice (alloc.vec.Vec field.Fp2) × Usize =>
    mask_weights.add_terms_loop.body specs terms scale state.1 state.2
  let inv := fun (_ : Nat) (current : Slice (alloc.vec.Vec field.Fp2)) (value : List (List Fp2)) =>
    current.val.length = specs.val.length ∧ (∀ row ∈ current.val, row.val.length = 512) ∧
      modelRows current.val = value
  have atEnd (current : Slice (alloc.vec.Vec field.Fp2)) (i : Usize) (ending : i.val = terms.val.length) :
      body (current, i) = ok (done current) := by
    have stop : ¬ i < terms.len := by change ¬ i.val < terms.val.length; omega
    simp only [body, mask_weights.add_terms_loop.body, stop, ↓reduceIte]
  have advance (current : Slice (alloc.vec.Vec field.Fp2)) (i : Usize) (value : List (List Fp2))
      (within : i.val < terms.val.length) (valid : inv i.val current value) :
      ∃ next k, body (current, i) = ok (cont (next, k)) ∧ k.val = i.val + 1 ∧
        inv k.val next (addTerm (toWord scale) value terms.val[i.val]) := by
    obtain ⟨currentCount, currentWidth, view⟩ := valid
    obtain ⟨next, k, ran, moved, length, modeled, wide⟩ := term_body_refines specs terms scale current i
      within (shape _ (List.getElem_mem within)) currentCount currentWidth
    refine ⟨next, k, ran, moved, ?_, wide, ?_⟩
    · omega
    · simpa only [addTerm, view] using modeled
  obtain ⟨out, ran, finalCount, finalWidth, value⟩ := indexed_loop terms.val (addTerm (toWord scale)) body inv
    atEnd advance terms.val.length rows 0#usize (modelRows rows.val) (by simp)
      ⟨count, width, rfl⟩
  refine ⟨out, ?_, finalCount, finalWidth, ?_⟩
  · simpa only [mask_weights.add_terms, mask_weights.add_terms_loop, body] using ran
  · simpa using value

end SlotVerify.MaskWeights

#print axioms SlotVerify.MaskWeights.add_terms_refines
