import MaskPrefixNative
import MaskPrefixCost

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp Fp2 MTag OCol)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec

/-- Replace the installed verifier's prefix by the exact native observation. -/
theorem installed_mask_continuation {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (tag : MTag) (omega512 omega4096 : Fp) (root : Dig)
    (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (q prox : Slice field.Fp2) (columnCount : Usize) (columns : List OCol)
    (specCount : specs.val.length = 23)
    (shape : ∀ f ∈ fs.val, MaskWeights.FunctionalShape (MaskWeights.modelSpecs specs) f)
    (columnCountEq : columnCount.val = columns.length)
    (room : t.counter.val + 113 ≤ U64.max) :
    ∃ result, mask_prefix.verify step t hash specs fs q prox columnCount = ok result ∧
      maskVerifyR lrV2 H tag omega512 omega4096 root 23 (fs.val.map MaskWeights.modelFunctional)
        ⟨q.val.map SlotIrEval.toWord, prox.val.map SlotIrEval.toWord, columns⟩ (modelTr t) =
        match eraseTrace (observed result) with
        | .error e => .error e
        | .ok p =>
          match mColsCheckR lrV2 H tag omega512 omega4096 root 23 p.weights
              (q.val.map SlotIrEval.toWord) (prox.val.map SlotIrEval.toWord)
              p.proximityDraws columns p.indices with
          | some e => .error e
          | none => .ok p.ending := by
  obtain ⟨result, ran, view⟩ := installed_prefix_refines step hash H agrees t specs fs q prox
    columnCount columns specCount shape columnCountEq room
  have prefixView : eraseTrace (observed result) = modelPrefix H 23
      (fs.val.map MaskWeights.modelFunctional)
      ⟨q.val.map SlotIrEval.toWord, prox.val.map SlotIrEval.toWord, columns⟩ (modelTr t) := by
    rw [view, trace_erases]
  refine ⟨result, ran, ?_⟩
  rw [installed_after_prefix, ← prefixView]
  rfl

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.installed_mask_continuation
