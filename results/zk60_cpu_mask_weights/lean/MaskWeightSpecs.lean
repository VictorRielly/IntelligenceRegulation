import MaskWeightZero

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskWeights

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord slice_read)

def modelSpecs (specs : Slice (Usize × Usize)) : List (Nat × Nat) :=
  specs.val.map (fun spec => (spec.1.val, spec.2.val))

def TermShape (specs : Slice (Usize × Usize)) (term : Usize × alloc.vec.Vec field.Fp2) : Prop :=
  ∃ nv degree, (modelSpecs specs)[term.1.val]? = some (nv, degree) ∧
    term.2.length = nv * degree + 2 ∧ nv * degree + 2 ≤ 512

theorem native_spec (specs : Slice (Usize × Usize)) (term : Usize × alloc.vec.Vec field.Fp2)
    (shape : TermShape specs term) :
    ∃ nv degree : Usize,
      Slice.index_usize specs term.1 = ok (nv, degree) ∧
      term.2.length = nv.val * degree.val + 2 ∧ nv.val * degree.val + 2 ≤ 512 := by
  obtain ⟨n, d, lookup, length, bound⟩ := shape
  obtain ⟨within, values⟩ := List.getElem?_eq_some_iff.mp lookup
  have nativeWithin : term.1.val < specs.val.length := by simpa [modelSpecs] using within
  let nv := (specs.val[term.1.val]).1
  let degree := (specs.val[term.1.val]).2
  have pair : (nv.val, degree.val) = (n, d) := by simpa [modelSpecs, nv, degree] using values
  have first := congrArg Prod.fst pair
  have second := congrArg Prod.snd pair
  change nv.val = n at first
  change degree.val = d at second
  refine ⟨nv, degree, ?_, ?_, ?_⟩
  · simpa only [nv, degree] using slice_read specs term.1 nativeWithin
  · simpa only [first, second] using length
  · simpa only [first, second] using bound

theorem functional_terms (specs : Slice (Usize × Usize)) (f : accumulator.Functional)
    (shape : FunctionalShape (modelSpecs specs) f) :
    ∀ term ∈ f.weights.val, TermShape specs term := by
  simpa only [FunctionalShape, TermShape, ZK60.Exec.mMsg] using shape

theorem modelRows_set (rows : List (alloc.vec.Vec field.Fp2)) (index : Nat) (row : alloc.vec.Vec field.Fp2) :
    modelRows (rows.set index row) = (modelRows rows).set index (row.val.map toWord) := by
  simp only [modelRows, List.map_set]

theorem modelRows_width (rows : List (alloc.vec.Vec field.Fp2)) (width : Nat) :
    (∀ row ∈ modelRows rows, row.length = width) ↔ (∀ row ∈ rows, row.val.length = width) := by
  simp [modelRows]

end SlotVerify.MaskWeights

#print axioms SlotVerify.MaskWeights.native_spec
#print axioms SlotVerify.MaskWeights.functional_terms
#print axioms SlotVerify.MaskWeights.modelRows_set
#print axioms SlotVerify.MaskWeights.modelRows_width
