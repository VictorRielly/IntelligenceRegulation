import MaskWeightTerms
import MaskWeightFold

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord fromWord slice_read next_index)
open ZK60.Exec (Fp2 cwStep)

abbrev NativeState := alloc.vec.Vec (alloc.vec.Vec field.Fp2) × field.Fp2 × field.Fp2 × Usize

def modelState (s : NativeState) : List (List Fp2) × Fp2 × Fp2 :=
  (modelRows s.1.val, toWord s.2.1, toWord s.2.2.1)

def stateIndex (s : NativeState) : Nat := s.2.2.2.val

def stateOk (specs : Slice (Usize × Usize)) (s : NativeState) : Prop :=
  s.1.val.length = specs.val.length ∧ ∀ row ∈ s.1.val, row.val.length = 512

def nativeBody (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (theta : field.Fp2) (s : NativeState) :=
  mask_weights.combined_loop.body specs fs theta s.1 s.2.1 s.2.2.1 s.2.2.2

theorem functional_body_refines (specs : Slice (Usize × Usize))
    (fs : Slice accumulator.Functional) (theta : field.Fp2) (s : NativeState)
    (within : stateIndex s < fs.val.length)
    (shape : FunctionalShape (modelSpecs specs) fs.val[stateIndex s]) (valid : stateOk specs s) :
    ∃ next, nativeBody specs fs theta s = ok (cont next) ∧ stateIndex next = stateIndex s + 1 ∧
      stateOk specs next ∧ modelState next = cwStep (toWord theta) (modelState s)
        (modelFunctional fs.val[stateIndex s]) := by
  rcases s with ⟨rows, value, scale, i⟩
  change i.val < fs.val.length at within
  obtain ⟨count, width⟩ := valid
  let f := fs.val[i.val]
  have readF : Slice.index_usize fs i = ok f := slice_read fs i within
  have active : i < fs.len := within
  have termShape : ∀ term ∈ f.weights.deref.val, TermShape specs term := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using functional_terms specs f shape
  have rowCount : rows.slice.val.length = specs.val.length := by
    simpa only [alloc.vec.Vec.val] using count
  have rowWidth : ∀ row ∈ rows.slice.val, row.val.length = 512 := by
    simpa only [alloc.vec.Vec.val] using width
  obtain ⟨newRows, updateRows, newCount, newWidth, rowsView⟩ :=
    add_terms_refines specs f.weights.deref scale rows.slice termShape rowCount rowWidth
  let nextValue := fromWord ((toWord value).add ((toWord scale).mul (toWord f.value)))
  let nextScale := fromWord ((toWord scale).mul (toWord theta))
  obtain ⟨k, inc, moved⟩ := next_index i fs.length within fs.length_ineq
  let next : NativeState := (alloc.vec.Vec.mk newRows, nextValue, nextScale, k)
  refine ⟨next, ?_, moved, ?_, ?_⟩
  · simp only [nativeBody, mask_weights.combined_loop.body, active, ↓reduceIte,
      alloc.vec.Vec.deref_mut, lift, bind_ok, uncurry_apply_pair, readF, updateRows,
      SlotIrEval.mul_run, SlotIrEval.add_run, SlotIrEval.toWord_fromWord, inc]
    rfl
  · simpa only [stateOk, next, alloc.vec.Vec.val] using And.intro newCount newWidth
  · have rowsModel : modelRows newRows.val =
        (modelFunctional f).terms.foldl (fun ws term => ZK60.Exec.addRow (toWord scale) term.2 ws term.1)
          (modelRows rows.val) := by
      have sameStep : addTerm (toWord scale) =
          (fun ws term => ZK60.Exec.addRow (toWord scale) (term.2.val.map toWord) ws term.1.val) := by
        funext ws term
        rfl
      rw [sameStep] at rowsView
      simpa only [modelFunctional, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val,
        List.foldl_map] using rowsView
    simp only [modelState, next, nextValue, nextScale, cwStep, SlotIrEval.toWord_fromWord]
    apply Prod.ext
    · simpa only [alloc.vec.Vec.val, modelRows, f, stateIndex] using rowsModel
    · rfl

end SlotVerify.MaskWeights

#print axioms SlotVerify.MaskWeights.functional_body_refines
