import MaskFieldWeights

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open ZK60.Exec (HIn Dig OCol)

theorem accepted_native_prefix_weights {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (q prox : Slice field.Fp2) (columns : Slice NativeColumn)
    (specCount : specs.val.length = 23)
    (shape : ∀ f ∈ fs.val, MaskWeights.FunctionalShape (MaskWeights.modelSpecs specs) f)
    (room : t.counter.val + 113 ≤ U64.max)
    (p : mask_prefix.Prefix) (ending : Transcript)
    (ran : mask_prefix.verify step t hash specs fs q prox columns.len = ok (.Ok p, ending)) :
    p.weights.val.length = 23 := by
  have count : columns.len.val = (columns.val.map columnOf).length := by simp
  obtain ⟨result, resultRun, resultView⟩ := MaskPrefix.installed_prefix_refines step hash H agrees t
    specs fs q prox columns.len (columns.val.map columnOf) specCount shape count room
  rw [ran, Result.ok.injEq] at resultRun
  rw [← resultRun] at resultView
  have prefixView := congrArg MaskPrefix.eraseTrace resultView
  rw [MaskPrefix.trace_erases] at prefixView
  have counted := accepted_prefix_weight_count H (fs.val.map MaskWeights.modelFunctional)
    ⟨q.val.map toWord, prox.val.map toWord, columns.val.map columnOf⟩ (modelTr t)
    ⟨p.base_columns.val, MaskWeights.modelRows p.weights.val,
      p.proximity_draws.val.map toWord, p.indices.val.map UScalar.val, modelTr ending⟩ prefixView.symm
  simpa only [MaskWeights.modelRows, List.length_map] using counted

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.accepted_native_prefix_weights
