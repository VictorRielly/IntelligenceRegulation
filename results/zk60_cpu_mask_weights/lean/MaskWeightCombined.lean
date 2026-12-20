import MaskWeightFunctional

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord indexed_result_loop)
open ZK60.Exec (Fp2 cwStep combinedWeights mMsg)

/-- The shipped assertion is discharged by verifier-owned functional geometry. -/
theorem combined_refines (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (theta : field.Fp2) (shape : ∀ f ∈ fs.val, FunctionalShape (modelSpecs specs) f) :
    ∃ rows value, mask_weights.combined specs fs theta = ok (rows, value) ∧
      rows.val.length = specs.val.length ∧ (∀ row ∈ rows.val, row.val.length = 512) ∧
      modelRows rows.val = (combinedWeights specs.val.length (fs.val.map modelFunctional) (toWord theta)).1 ∧
      toWord value = (combinedWeights specs.val.length (fs.val.map modelFunctional) (toWord theta)).2 := by
  obtain ⟨zeroRows, makeRows, rowCount, rowValues⟩ := zero_rows_refines specs.len
  have count : zeroRows.val.length = specs.val.length := by simpa using rowCount
  have zeros : modelRows zeroRows.val = List.replicate specs.val.length (List.replicate 512 Fp2.zero) := by
    simpa only [Slice.len_val, Slice.length] using rowValues
  have width : ∀ row ∈ zeroRows.val, row.val.length = 512 := by
    apply (modelRows_width zeroRows.val 512).mp
    rw [zeros]
    intro row member
    rw [List.eq_of_mem_replicate member, List.length_replicate]
  let initial : NativeState := (zeroRows, field.Fp2.ZERO, theta, 0#usize)
  let initialM : List (List Fp2) × Fp2 × Fp2 :=
    (List.replicate specs.val.length (List.replicate 512 Fp2.zero), Fp2.zero, toWord theta)
  let finish := fun s : NativeState => (s.1, s.2.1)
  let inv := fun (_ : Nat) (s : NativeState) (a : List (List Fp2) × Fp2 × Fp2) =>
    stateOk specs s ∧ modelState s = a
  have atEnd (s : NativeState) (ending : stateIndex s = fs.val.length) :
      nativeBody specs fs theta s = ok (done (finish s)) := by
    rcases s with ⟨rows, value, scale, i⟩
    have stop : ¬ i < fs.len := by change ¬ i.val < fs.val.length; exact Nat.not_lt.mpr ending.ge
    simp only [nativeBody, mask_weights.combined_loop.body, stop, ↓reduceIte, finish]
  have advance (s : NativeState) (a : List (List Fp2) × Fp2 × Fp2)
      (within : stateIndex s < fs.val.length) (valid : inv (stateIndex s) s a) :
      ∃ next, nativeBody specs fs theta s = ok (cont next) ∧ stateIndex next = stateIndex s + 1 ∧
        inv (stateIndex next) next (cwStep (toWord theta) a (modelFunctional fs.val[stateIndex s])) := by
    obtain ⟨okState, view⟩ := valid
    obtain ⟨next, ran, moved, nextOk, nextView⟩ := functional_body_refines specs fs theta s within
      (shape _ (List.getElem_mem within)) okState
    refine ⟨next, ran, moved, nextOk, ?_⟩
    simpa only [view] using nextView
  have initialOk : inv (stateIndex initial) initial initialM := by
    refine ⟨⟨count, width⟩, ?_⟩
    simp only [modelState, initial, initialM, zeros, SlotIrEval.toWord_zero]
  obtain ⟨final, ran, finalOk, finalView⟩ := indexed_result_loop fs.val
    (fun a f => cwStep (toWord theta) a (modelFunctional f)) (nativeBody specs fs theta)
    stateIndex finish inv atEnd advance fs.val.length initial initialM (by simp [stateIndex, initial]) initialOk
  have modeled : modelState final = (fs.val.map modelFunctional).foldl (cwStep (toWord theta)) initialM := by
    simpa only [stateIndex, initial, show (0#usize).val = 0 by scalar_tac,
      List.drop_zero, List.foldl_map] using finalView
  refine ⟨final.1, final.2.1, ?_, finalOk.1, finalOk.2, ?_, ?_⟩
  · rw [mask_weights.combined, makeRows, bind_ok]
    unfold nativeBody at ran
    simpa only [mask_weights.combined_loop, initial, finish] using ran
  · simpa only [modelState, combinedWeights, initialM, mMsg] using congrArg Prod.fst modeled
  · simpa only [modelState, combinedWeights, initialM, mMsg] using congrArg (fun s => s.2.1) modeled

end SlotVerify.MaskWeights

#print axioms SlotVerify.MaskWeights.combined_refines
